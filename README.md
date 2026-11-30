# Aihara 芳香六重体近似关系的双向无界偏差

Aihara 在 1976 年提出，具有唯一最大 Clar 六重体构型的苯系烃，其芳香六重体数很接近每个 Kekulé 结构的六重体型共振相互作用数。Gutman 在 1983 年把这一关系列为第 43 号猜想。设 $S(B)$ 是最大构型中的六重体数，$K(B)$ 是完美匹配数，$H_i$ 是各六元面。考察原猜想中的归一化偏差

$$
\frac{F(B)}{K(B)}=S(B)-2\frac{\sum_i K(B-H_i)}{K(B)}.
$$

两族具有唯一最大构型的苯系烃给出正、负两个方向的无界偏差。含 $3m+1$ 个六元面的有支链给出 $F/K\ge m/11$，含 $2m+1$ 个六元面的之字链给出 $F/K\le(3-m)/15$。这排除了与图大小无关的统一绝对误差界。原文把接近程度表述为定性判断。[Aihara 1976](https://academic.oup.com/bcsj/article-abstract/49/5/1429/7355575) · [Gutman 1983，第 43 号](https://hrcak.srce.hr/file/286450#page=9)

- [中文论文](Aihara1976.pdf) 包含两族的晶格坐标、唯一最大构型和递推证明。
- [XeLaTeX 源码](Aihara1976.tex) 使用 SimSun 与 Microsoft YaHei。
- [Lean 源码](Aihara1976.lean) 的主定理为 `Aihara1976.two_sided_unbounded`。源码核查两族的坐标邻接、独立集计数及交叉相乘后的整数不等式。论文给出坐标邻接与苯系烃结构的对应，并使用 Gutman 的定理 36–37 将六重体系数换算成完美匹配数。

Cyvin 等已研究正向例族的图形与 Kekulé 结构数，该数列也收录于 OEIS。Došlić 已给出负向例族的等价六元共轭回路公式及渐近率，足以推出负向无界。在核查的可取得文献、公开 GitHub 仓库和问题记录中，未找到正向无界的证明。Aihara 原刊公开页面提供摘要，El-Basil 1986 年关于若干周期族满足该近似的论文只核查到公开摘要。[Cyvin 等 1991](https://link.springer.com/article/10.1007/BF00815917) · [OEIS A020698](https://oeis.org/A020698) · [Došlić 2011](https://match.pmf.kg.ac.rs/electronic_versions/Match65/n3/match65n3_775-784.pdf) · [El-Basil 1986](https://doi.org/10.1039/F29868200299)

使用 Lean 4.21.0 和 Mathlib v4.21.0 验证。

```sh
lake env lean --trust=0 -DwarningAsError=true Aihara1976.lean
```
