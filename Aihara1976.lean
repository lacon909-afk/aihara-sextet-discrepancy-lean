import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Count
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

/-! Signed discrepancies in Aihara's aromatic-sextet approximation. -/

namespace AiharaGeometry

inductive Row where
  | evenSpine
  | oddSpine
  | pendant
  deriving DecidableEq

/-- Axial coordinates for the three vertex classes of the benzenoid's inner dual. -/
def cell : Row → ℤ → ℤ × ℤ
  | .evenSpine, i => (i, i - 1)
  | .oddSpine, i => (i, i)
  | .pendant, i => (i - 1, i + 1)

/-- Adjacent cells in the hexagonal tiling differ by one of these six displacements. -/
def adjacent (a b : ℤ × ℤ) : Prop :=
  (b.1 = a.1 + 1 ∧ b.2 = a.2) ∨ (b.1 = a.1 ∧ b.2 = a.2 + 1) ∨
    (b.1 = a.1 - 1 ∧ b.2 = a.2 + 1) ∨ (b.1 = a.1 - 1 ∧ b.2 = a.2) ∨
      (b.1 = a.1 ∧ b.2 = a.2 - 1) ∨ (b.1 = a.1 + 1 ∧ b.2 = a.2 - 1)

def expectedEdge (r : Row) (i : ℤ) (s : Row) (j : ℤ) : Prop :=
  match r, s with
  | .evenSpine, .oddSpine => i = j ∨ i = j + 1
  | .oddSpine, .evenSpine => j = i ∨ j = i + 1
  | .oddSpine, .pendant => i = j
  | .pendant, .oddSpine => i = j
  | _, _ => False

theorem cell_injective {r s : Row} {i j : ℤ} (h : cell r i = cell s j) :
    r = s ∧ i = j := by
  cases r <;> cases s <;> simp only [cell, Prod.mk.injEq] at h <;>
    first | exact ⟨rfl, by omega⟩ | omega

theorem adjacency_iff (r s : Row) (i j : ℤ) :
    adjacent (cell r i) (cell s j) ↔ expectedEdge r i s j := by
  cases r <;> cases s <;> simp [cell, adjacent, expectedEdge] <;> omega

/-- The middle cell of a straight chain is the arithmetic midpoint of the outer cells. -/
def isMidpoint (a b c : ℤ × ℤ) : Prop := a.1 + c.1 = 2 * b.1 ∧ a.2 + c.2 = 2 * b.2

theorem no_straight_triple (ra rb rc : Row) (i j k : ℤ)
    (hab : adjacent (cell ra i) (cell rb j)) (hbc : adjacent (cell rb j) (cell rc k)) :
    ¬isMidpoint (cell ra i) (cell rb j) (cell rc k) := by
  rw [adjacency_iff] at hab hbc
  cases ra <;> cases rb <;> cases rc <;>
    simp only [expectedEdge] at hab hbc <;>
    simp only [isMidpoint, cell] <;> omega

end AiharaGeometry

namespace AiharaPositive

/-- Counts and total sizes for independent sets with the last spine vertex out or in. -/
structure State where
  countOut : ℤ
  countIn : ℤ
  sizeOut : ℤ
  sizeIn : ℤ

/-- Append an ordinary spine vertex, then a spine vertex adjacent to its own leaf. -/
def step (s : State) : State where
  countOut := 4 * s.countOut + 2 * s.countIn
  countIn := s.countOut + s.countIn
  sizeOut := 4 * s.sizeOut + 4 * s.countOut + 2 * s.sizeIn + s.countIn
  sizeIn := s.sizeOut + s.countOut + s.sizeIn + s.countIn

def state : ℕ → State
  | 0 => ⟨1, 0, 0, 0⟩
  | n + 1 => step (state n)

/-- Total count after appending the final ordinary spine vertex. -/
def count (n : ℕ) : ℤ :=
  2 * (state n).countOut + (state n).countIn

/-- Total size after appending the final ordinary spine vertex. -/
def totalSize (n : ℕ) : ℤ :=
  2 * (state n).sizeOut + (state n).countOut + (state n).sizeIn

theorem count_recurrence (n : ℕ) :
    count (n + 2) = 5 * count (n + 1) - 2 * count n := by
  simp only [count, state, step]
  ring

theorem totalSize_recurrence (n : ℕ) :
    totalSize (n + 2) = 5 * totalSize (n + 1) - 2 * totalSize n
      + 5 * count (n + 1) - 5 * count n := by
  simp only [totalSize, count, state, step]
  ring

/-- The count times the difference between maximal and twice the mean size. -/
def discrepancy (n : ℕ) : ℤ := (2 * (n : ℤ) + 1) * count n - 2 * totalSize n

theorem discrepancy_recurrence (n : ℕ) :
    discrepancy (n + 2) = 5 * discrepancy (n + 1) - 2 * discrepancy n + 2 * count n := by
  simp only [discrepancy, Nat.cast_add, Nat.cast_ofNat, count_recurrence,
    totalSize_recurrence]
  ring

def excess (n : ℕ) : ℤ := 11 * discrepancy n - (n : ℤ) * count n

theorem excess_recurrence (n : ℕ) :
    excess (n + 2) = 5 * excess (n + 1) - 2 * excess n
      + 26 * count n - 5 * count (n + 1) := by
  simp only [excess, Nat.cast_add, Nat.cast_ofNat, count_recurrence,
    discrepancy_recurrence]
  ring

private theorem count_bounds (n : ℕ) :
    0 < count n ∧ count n ≤ count (n + 1) ∧ count (n + 1) ≤ 5 * count n := by
  induction n with
  | zero => decide
  | succ n ih =>
      obtain ⟨hpos, hmono, hupper⟩ := ih
      change 0 < count (n + 1) ∧ count (n + 1) ≤ count (n + 2)
        ∧ count (n + 2) ≤ 5 * count (n + 1)
      rw [count_recurrence]
      omega

private theorem excess_bounds (n : ℕ) : 0 ≤ excess n ∧ excess n ≤ excess (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
      obtain ⟨hpos, hmono⟩ := ih
      obtain ⟨hcount, _, hupper⟩ := count_bounds n
      change 0 ≤ excess (n + 1) ∧ excess (n + 1) ≤ excess (n + 2)
      rw [excess_recurrence]
      omega

theorem positive_count (n : ℕ) : 0 < count n := (count_bounds n).1

theorem discrepancy_lower_bound (n : ℕ) :
    (n : ℤ) * count n ≤ 11 * discrepancy n := by
  have h := (excess_bounds n).1
  unfold excess at h
  omega

end AiharaPositive

namespace AiharaPositive

/-- Whether to include each of the three vertices in a newly attached block. -/
structure Choice where
  ordinary : Bool
  center : Bool
  leaf : Bool
  deriving DecidableEq, Repr

def compatible (previousCenter : Bool) (c : Choice) : Bool :=
  !(previousCenter && c.ordinary) && !(c.ordinary && c.center) && !(c.center && c.leaf)

def extensions (previousCenter center : Bool) : List Choice :=
  match previousCenter, center with
  | false, false => [⟨false, false, false⟩, ⟨true, false, false⟩,
      ⟨false, false, true⟩, ⟨true, false, true⟩]
  | true, false => [⟨false, false, false⟩, ⟨false, false, true⟩]
  | _, true => [⟨false, true, false⟩]

theorem mem_extensions_iff (p q : Bool) (c : Choice) :
    c ∈ extensions p q ↔ c.center = q ∧ compatible p c = true := by
  obtain ⟨a, b, d⟩ := c
  cases p <;> cases q <;> cases a <;> cases b <;> cases d <;> decide

def choiceSize (c : Choice) : ℤ :=
  (if c.ordinary then 1 else 0) + (if c.center then 1 else 0) + (if c.leaf then 1 else 0)

private def shift (amount : ℤ) (l : List ℤ) : List ℤ := l.map (fun x => x + amount)

/-- Each entry represents one independent set, with multiplicities retained. The two lists
record the sets that omit or include the last center. -/
def sizes : ℕ → List ℤ × List ℤ
  | 0 => ([0], [])
  | n + 1 =>
    let (out, inside) := sizes n
    let extend := fun previous center entries =>
      (extensions previous center).flatMap (fun c => shift (choiceSize c) entries)
    (extend false false out ++ extend true false inside,
      extend false true out ++ extend true true inside)

private theorem sizes_succ (n : ℕ) :
    let out := (sizes n).1
    let inside := (sizes n).2
    sizes (n + 1) =
      (shift 0 out ++ shift 1 out ++ shift 1 out ++ shift 2 out ++ shift 0 inside ++
         shift 1 inside, shift 1 out ++ shift 1 inside) := by
  rcases h : sizes n with ⟨out, inside⟩
  simp [sizes, h, extensions, choiceSize, List.append_assoc]

/-- Add the last ordinary vertex, which may be included exactly when the preceding
center has not been included. -/
def allSizes (n : ℕ) : List ℤ :=
  (sizes n).1 ++ shift 1 (sizes n).1 ++ (sizes n).2

private def listState (out inside : List ℤ) : State :=
  ⟨out.length, inside.length, out.sum, inside.sum⟩

@[simp] private theorem length_shift (a : ℤ) (l : List ℤ) :
    (shift a l).length = l.length := List.length_map _

@[simp] private theorem sum_shift (a : ℤ) (l : List ℤ) :
    (shift a l).sum = l.sum + a * (l.length : ℤ) := by
  induction l with
  | nil => simp [shift]
  | cons x xs ih =>
      simp only [shift, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one] at ih ⊢
      rw [ih]
      ring

private theorem listState_step (n : ℕ) :
    listState (sizes (n + 1)).1 (sizes (n + 1)).2 =
      step (listState (sizes n).1 (sizes n).2) := by
  rw [sizes_succ]
  simp only [listState, step, State.mk.injEq, sum_shift, List.sum_append, List.length_append,
    length_shift, Nat.cast_add, zero_mul, one_mul]
  repeat' apply And.intro
  all_goals ring_nf

private theorem state_eq_listState (n : ℕ) :
    state n = listState (sizes n).1 (sizes n).2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [state, ih, listState_step]

theorem count_eq_length (n : ℕ) : count n = (allSizes n).length := by
  simp [count, state_eq_listState, listState, allSizes, shift]
  ring

theorem totalSize_eq_sum (n : ℕ) : totalSize n = (allSizes n).sum := by
  simp [totalSize, state_eq_listState, listState, allSizes]
  ring

private theorem shift_bound {l : List ℤ} {b : ℤ} (h : ∀ x ∈ l, x ≤ b)
    {a x : ℤ} (hx : x ∈ shift a l) : x ≤ b + a := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact add_le_add_right (h y hy) a

private theorem shift_count_zero {l : List ℤ} {b : ℤ} (h : ∀ x ∈ l, x ≤ b)
    {a x : ℤ} (hx : b + a < x) : (shift a l).count x = 0 :=
  List.count_eq_zero_of_not_mem (fun hm => (not_le_of_gt hx) (shift_bound h hm))

private theorem count_shift (a : ℤ) (l : List ℤ) (b : ℤ) :
    (shift a l).count (b + a) = l.count b :=
  List.count_map_of_injective _ _ (fun _ _ h => add_right_cancel h) _

private theorem size_bounds (n : ℕ) :
    (∀ x ∈ (sizes n).1, x ≤ 2 * (n : ℤ)) ∧
    (∀ x ∈ (sizes n).2, x ≤ 2 * (n : ℤ) - 1) ∧
    (sizes n).1.count (2 * (n : ℤ)) = 1 := by
  induction n with
  | zero => simp [sizes]
  | succ n ih =>
      obtain ⟨outBound, inBound, outMax⟩ := ih
      rw [sizes_succ]
      simp only [Prod.fst, Prod.snd, Nat.cast_succ, List.mem_append, List.count_append]
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rcases hx with (((((h | h) | h) | h) | h) | h) <;>
          first | have := shift_bound outBound h; omega | have := shift_bound inBound h; omega
      · intro x hx
        rcases hx with h | h <;>
          first | have := shift_bound outBound h; omega | have := shift_bound inBound h; omega
      · have heq : 2 * ((n : ℤ) + 1) = 2 * (n : ℤ) + 2 := by omega
        rw [heq]
        have h0 := shift_count_zero outBound (a := 0) (x := 2 * (n : ℤ) + 2) (by omega)
        have h1 := shift_count_zero outBound (a := 1) (x := 2 * (n : ℤ) + 2) (by omega)
        have h2 := count_shift 2 (sizes n).1 (2 * (n : ℤ))
        have h3 := shift_count_zero inBound (a := 0) (x := 2 * (n : ℤ) + 2) (by omega)
        have h4 := shift_count_zero inBound (a := 1) (x := 2 * (n : ℤ) + 2) (by omega)
        simp [h0, h1, h2, h3, h4, outMax]

theorem unique_maximum_size (n : ℕ) :
    (∀ x ∈ allSizes n, x ≤ 2 * (n : ℤ) + 1) ∧ (allSizes n).count (2 * (n : ℤ) + 1) = 1 := by
  obtain ⟨outBound, inBound, outMax⟩ := size_bounds n
  constructor
  · intro x hx
    simp only [allSizes, List.mem_append] at hx
    rcases hx with (h | h) | h
    · have := outBound x h
      omega
    · exact shift_bound outBound h
    · have := inBound x h
      omega
  · have ho : 2 * (n : ℤ) + 1 ∉ (sizes n).1 := by
      intro h
      have := outBound _ h
      omega
    have hi : 2 * (n : ℤ) + 1 ∉ (sizes n).2 := by
      intro h
      have := inBound _ h
      omega
    simp [allSizes, List.count_eq_zero_of_not_mem ho, List.count_eq_zero_of_not_mem hi,
      count_shift, outMax]

theorem discrepancy_for_enumeration (n : ℕ) :
    let length : ℤ := (allSizes n).length
    let total := (allSizes n).sum
    (n : ℤ) * length ≤ 11 * ((2 * (n : ℤ) + 1) * length - 2 * total) := by
  simpa only [discrepancy, count_eq_length, totalSize_eq_sum] using discrepancy_lower_bound n

end AiharaPositive

/-! Exact negative deviations for an odd angular benzenoid chain.
The lists enumerate independent choices of the successive hexagons. -/

namespace AiharaNegative

def selections : ℕ → List (List Bool)
  | 0 => [[]]
  | 1 => [[false], [true]]
  | n + 2 => (selections (n + 1)).map (false :: ·) ++
      (selections n).map (true :: false :: ·)

def selected (word : List Bool) : ℕ := (word.filter id).length

def K (n : ℕ) : ℤ := (selections n).length

def Q (n : ℕ) : ℤ := ((selections n).map selected).sum

private theorem sum_succ (xs : List ℕ) :
    (xs.map (fun t => t + 1)).sum = xs.sum + xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

private theorem sum_join (xs ys : List ℕ) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem K_next (n : ℕ) : K (n + 2) = K (n + 1) + K n := by
  simp [K, selections]

theorem Q_next (n : ℕ) : Q (n + 2) = Q (n + 1) + Q n + K n := by
  have hzero (w : List Bool) : selected (false :: w) = selected w := by simp [selected]
  have hone (w : List Bool) : selected (true :: false :: w) = selected w + 1 := by simp [selected]
  have hshift (xs : List (List Bool)) :
      (xs.map (fun w => selected w + 1)).sum = (xs.map selected).sum + xs.length := by
    simpa only [List.map_map, Function.comp_apply, List.length_map] using
      sum_succ (xs.map selected)
  simp [Q, selections, List.map_map, Function.comp_def, sum_join, hzero, hone, hshift, K]
  ac_rfl

private def fib : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

private theorem fib_next (n : ℕ) : fib (n + 2) = fib n + fib (n + 1) := rfl

private theorem K_fib (n : ℕ) : K n = fib (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ h₁ =>
    rw [K_next, h₀, h₁, fib_next (n + 2)]
    have hindex : n + 2 + 1 = n + 1 + 2 := by omega
    rw [hindex, add_comm]

private theorem fib_nonneg (n : ℕ) : 0 ≤ fib n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ h₁ => rw [fib_next]; omega

private theorem fib_pos (n : ℕ) : 0 < fib (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih => rw [fib_next n]; have := fib_nonneg n; omega

theorem K_pos (n : ℕ) : 0 < K n := by rw [K_fib]; exact fib_pos (n + 1)

private theorem fib_mono_step (n : ℕ) : fib n ≤ fib (n + 1) := by
  cases n with
  | zero => decide
  | succ n => rw [fib_next n]; have := fib_nonneg n; omega

theorem derivative_identity (n : ℕ) :
    5 * Q n + ((n : ℤ) + 2) * fib (n + 1) =
      2 * ((n : ℤ) + 1) * K n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ h₁ =>
    have hq₀ : 5 * Q n =
        2 * ((n : ℤ) + 1) * fib (n + 2) - ((n : ℤ) + 2) * fib (n + 1) := by
      rw [K_fib] at h₀
      omega
    have hq₁ : 5 * Q (n + 1) =
        2 * ((n : ℤ) + 2) * fib (n + 3) - ((n : ℤ) + 3) * fib (n + 2) := by
      rw [K_fib] at h₁
      push_cast at h₁
      exact eq_sub_of_add_eq h₁
    push_cast
    rw [Q_next n, mul_add, mul_add, hq₀, hq₁, K_fib n, K_fib (n + 2)]
    rw [fib_next (n + 2), fib_next (n + 1)]
    ring

private theorem previous_fib_bound (n : ℕ) (hn : 1 ≤ n) :
    3 * fib (n + 1) ≤ 2 * K n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [K_fib, fib_next (j + 1), fib_next j]
  have := fib_mono_step j
  omega

def discrepancy (m : ℕ) : ℤ :=
  ((m : ℤ) + 1) * K (2*m + 1) - 2 * Q (2*m + 1)

theorem chain_discrepancy_bound (m : ℕ) :
    15 * discrepancy m ≤ (3 - (m : ℤ)) * K (2*m + 1) := by
  have hIdentity := derivative_identity (2*m + 1)
  have hWeighted := mul_le_mul_of_nonneg_left (previous_fib_bound (2*m + 1) (by omega))
    (show (0 : ℤ) ≤ 2 * ((2*m + 1 : ℕ) + 2) by positivity)
  unfold discrepancy
  push_cast at hIdentity hWeighted
  nlinarith only [hIdentity, hWeighted]

/-- A negative deviation beyond any prescribed integer multiple of the
number of Kekulé structures in the chain. -/
theorem negative_unbounded (c : ℕ) :
    ∃ m : ℕ, discrepancy m < -(c : ℤ) * K (2*m + 1) := by
  let m := 15*c + 4
  use m
  have h := chain_discrepancy_bound m
  have hpos := K_pos (2*m + 1)
  have hcoef : 3 - (m : ℤ) = -(15*(c : ℤ)) - 1 := by simp [m]; ring
  rw [hcoef] at h
  nlinarith only [h, hpos]

/-- The standard binomial formula for the angular-chain sextet
coefficients gives a unique highest-order sextet set. -/
def coefficient (h k : ℕ) : ℕ := (h + 1 - k).choose k

theorem unique_highest_coefficient (m : ℕ) :
    coefficient (2*m + 1) (m+1) = 1 ∧
      ∀ k, m + 1 < k → coefficient (2*m + 1) k = 0 := by
  constructor
  · unfold coefficient
    have hh : 2 * m + 1 + 1 - (m + 1) = m + 1 := by omega
    rw [hh, Nat.choose_self]
  · intro k hk
    exact Nat.choose_eq_zero_of_lt (by omega)

end AiharaNegative

namespace Aihara1976

/-- Integer multiples of the two positive denominators witness unbounded
signed normalized discrepancies in the two independent-set enumerations.
The paper identifies these enumerations with the two benzenoid families. -/
theorem two_sided_unbounded (c : ℕ) :
    (∃ n : ℕ, 0 < AiharaPositive.count n ∧
      (c : ℤ) * AiharaPositive.count n < AiharaPositive.discrepancy n) ∧
    (∃ m : ℕ, 0 < AiharaNegative.K (2 * m + 1) ∧
      AiharaNegative.discrepancy m < -(c : ℤ) * AiharaNegative.K (2 * m + 1)) := by
  constructor
  · let n := 11 * c + 1
    have hcount := AiharaPositive.positive_count n
    have h := AiharaPositive.discrepancy_lower_bound n
    have hindex : (n : ℤ) = 11 * (c : ℤ) + 1 := by simp [n]
    rw [hindex] at h
    exact ⟨n, hcount, by nlinarith only [h, hcount]⟩
  · obtain ⟨m, hm⟩ := AiharaNegative.negative_unbounded c
    exact ⟨m, AiharaNegative.K_pos (2 * m + 1), hm⟩

end Aihara1976

#print axioms Aihara1976.two_sided_unbounded
#print axioms AiharaGeometry.adjacency_iff
#print axioms AiharaGeometry.no_straight_triple
#print axioms AiharaPositive.mem_extensions_iff
#print axioms AiharaPositive.unique_maximum_size
#print axioms AiharaPositive.discrepancy_for_enumeration
#print axioms AiharaNegative.unique_highest_coefficient
