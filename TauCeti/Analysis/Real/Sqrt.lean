/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Order.Monoid.WeightedTriangle

/-!
# Elementary square-root identities and inequalities

For `0 ≤ a`, multiplying by `(√a)⁻¹` and squaring divides the square by `a`:
`((√a)⁻¹ * x) ^ 2 = x ^ 2 / a`. This is the change of variables `x ↦ (√a)⁻¹ * x` that turns the
kernel `1 + x ^ 2 / a` into `1 + y ^ 2`. A square factor comes out of a square root as its
absolute value: `√(x ^ 2 * y) = |x| * √y`, so a nonnegative factor `y` comes out against the
quotient by it: `√(x * y) = y * √(x / y)`. Conjugating `t` by `√(u / t)` recovers `u`. For
`0 ≤ a` and `0 ≤ x`, the square roots of `x / a` and `x / b` multiply to `x / √(a b)`.
For `0 ≤ a` and `0 ≤ t`, a factor common to two square roots comes out:
`√(a t) √(t b) = t √(a b)`. For `0 ≤ a` and `0 < b`, `√(a b) √(a / b) = a`.
For `x > 0`, rescaling by `x` carries `(1 ± √(1 / x)) ^ 2` to `(1 ± √x) ^ 2`, which relates the
spectral edges of Marchenko–Pastur laws of reciprocal ratios.
Doubling the argument does not decrease the square root, with no sign hypothesis since `√x = 0`
for `x ≤ 0`. Taking square roots in a bound `Z ≤ (K² / r) (T + T')` gives
`√Z ≤ (K / √r) (√T + √T')`, with no sign condition on `T` or `T'`. For `0 ≤ a`, a power of `a`
is an even power of `√a`: `a ^ p = √a ^ (2p)`. Powers of `(√a)⁻¹` absorb integer powers of `a`:
`(√a)⁻¹ ^ n * a ^ p = (√a)⁻¹ ^ (n - 2p)` for `a > 0` and `2p ≤ n`, the normalisation that
leaves a factor `(√N)⁻¹ ^ (n - 2p)` in a central limit theorem. Scaling a centred average by
`√n` gives the normalised sum, `√n (n⁻¹ ∑ᵢ yᵢ - c) = (√n)⁻¹ ∑ᵢ (yᵢ - c)`, as in an empirical
process. For `0 ≤ x` the square root commutes with natural powers, `√(x ^ n) = √x ^ n`, which
turns a bound in `√(q ^ n)` over a degree-`n` field extension into one in `√q ^ n`. The fourth
power of the iterated square root is the identity, `√(√x) ^ 4 = x` for `0 ≤ x`.

The rational square-root map `k ↦ 2√k / (1 + k)` has complementary square
`((1 - k) / (1 + k))²` and inverts `k ↦ (1 - √(1 - k²)) / (1 + √(1 - k²))` up to sign.
These identities are used by both kinds of complete elliptic integral in Landen's transformation.
For `|t| ≤ 1`, the square of `√(1 - t²)` is `1 - t²`; for any nonzero `t`, this square
is strictly less than `1`. In particular, whenever `|b| ≤ |a|`, squaring `√(1 - (b / a)²)`
recovers its argument, as needed for AGM evaluations. For `t ∈ (-1, 1)` the square root
`√(1 - t²)` itself is positive.
For `b > 0`, the square root `√(a / b)` is positive when `a > 0`, and conversely `a > 0` once
`√(a / b)` exceeds a nonnegative number; for `b = π` this is the radius of the disc of area `a`.

A real number `x` of the same sign as `c` is rescaled to `c` by the positive square of
`√(c / x)`. For `p ≤ 0` and `p ≤ q`, the ratio satisfies `√(q / p) ≤ 1`, and rescaling `p` by
the square of any `a ≥ √(q / p)` gives at most `q`. For `-√2 - 1 < t < √2 - 1`, completing
`(t + 1)² < 2` bounds the quadratic majorant `2 t + t² < 1`.

Whenever `0 ≤ a + b`, the inequality `√(ab) ≤ (a + b) / 2` holds (reducing to the AM–GM
inequality for nonnegative `a` and `b`, extending `NNReal.sqrt_mul_le_half_add` to `ℝ`). For
`p, q ≥ 0`, `2 √(p q - (r / 2)²) = p + q` exactly when `p = q` and `r = 0`, provided `r` vanishes
with `p`: the equality case of area at most energy for a Gram determinant. For
nonnegative `a` and `b`, the square of `√a - √b` expands to `a + b - 2√(ab)`. For `a > 0` and
`b ≥ 0`, `(b + a) / (b - a)` is the mean of `(√(b / a) + 1) / (√(b / a) - 1)` and its inverse, which
relates Chebyshev polynomials outside `[-1, 1]` to rates in the condition number. An eventually
nonnegative function tends to `0` along a filter exactly when its square root does, and any real
function exactly when its square does (`Real.tendsto_sq_nhds_zero_iff`).

The square root is subadditive and `1/2`-Hölder, `|√t - √s| ≤ √|t - s|`, so `HolderWith 1 (1/2)`
holds for `Real.sqrt`; it is `(2 √ε)⁻¹`-Lipschitz on `[ε, ∞)` for `ε > 0`, and two displacement
estimates compare the square-root and inverse-square-root functions with the identity near `1`.
These bounds control scalar spectral factors of positive operators close to the identity. They
rest on the factorisation `|√x - √y| (√x + √y) = |x - y|` for nonnegative `x` and `y`.

The modular `√(1 + t²) - 1` is at most `|t|` and `t² / 2` and is locally Lipschitz,
`t ↦ √(c + t²)` is `1`-Lipschitz for every `c ≥ 0`, and
`|t / √(t² + p)| ≤ 1` for `p ≥ 0`. The map `y ↦ y / √(1 - y²)` inverts `t ↦ t / √(1 + t²)`, and
`y ↦ √(1 - y²) / y` recovers `|t|` from `1 / √(1 + t²)`, and `(√(1 + x²))⁻¹` is a strictly
decreasing function of `|x|`. For `d ≠ 0` and `0 ≤ c`, a square
factor cancels against its absolute value, `|d| (√(d² c p))⁻¹ = (√c)⁻¹ (√p)⁻¹`, as in changes of
variables. For `p > 0` the substitution `t ↦ t + √(t² + p)` is positive and maps `ℝ` onto
`(0, ∞)`, and for `c > 0` the map `y ↦ y (√(y² + c) − y)` is strictly increasing on `ℝ`. For
`a ≥ 0`, `{x | x² ≤ a}` is the interval `[-√a, √a]`, and for every `a`, `{x | a ≤ x²}` is a union
of two rays. Finally, `c √u` tends to `0` as `u → 0` (and through positive values as `u → 0⁺` when
`c > 0`), `α / (β y + √(y² + c)) → 0` as `y → +∞` for `β ≠ -1`, and the forward difference
`√x (√(x + 1) - √x)` tends to `1/2` as `x → ∞`. Along the natural numbers, `√(1 / n)` tends to zero.

The natural floor of a square root is the integer square root of the natural floor:
`⌊√x⌋₊ = Nat.sqrt ⌊x⌋₊`, which extends Mathlib's `Real.nat_floor_real_sqrt_eq_nat_sqrt` from
natural numbers to real arguments. In particular `√2` has integer part `1` and fractional part
`√2 - 1`.

The positive square root of a positive real is a unit, `Real.sqrtUnit`, whose square is the
original number; this builds unit parameters from positive reals.

## Main results

* `Real.image_sub_sq_Icc`, `Real.mapsTo_sub_sq_Icc`: for `0 ≤ b`, the map `s ↦ T - s²`
  sends `[0, b]` onto `[T - b², T]`.
* `Real.mapsTo_sub_sq_Icc_neg_self`: the image of the symmetric interval `[-b, b]` is
  contained in `[T - b², T]`.
* `Real.forall_Ioo_sub_sq_of_forall_Icc`: a predicate holding on `[T - τ, T]` holds at
  `T - s²` for `s ∈ (0, √τ)`.
* `Real.inv_sqrt_mul_sq`, `Real.div_sqrt_sq`: `((√a)⁻¹ * x) ^ 2 = x ^ 2 / a` and
  `(x / √a) ^ 2 = x ^ 2 / a` for `0 ≤ a`.
* `Real.abs_inv_sqrt_mul_le_sqrt_div`: `|t| / √s ≤ √(B / s)` for `t² ≤ B`.
* `Real.div_sqrt_abs`: `x / √|x| = sign(x) * √|x|`, including at zero.
* `Real.div_sqrt_abs_sq`, `Real.div_sqrt_abs_mul_inv_sqrt_abs`:
  `(x / √|x|)² = |x|` and `(x / √|x|) * (√|x|)⁻¹ = sign(x)`.
* `Real.sqrt_sq_mul`, `Real.sqrt_mul_sq`: `√(x ^ 2 * y) = |x| * √y` and
  `√(x * y ^ 2) = √x * |y|`.
* `Real.sqrt_mul_eq_mul_sqrt_div`: `√(x * y) = y * √(x / y)` for `0 ≤ y`.
* `Real.sqrt_div_mul_mul_sqrt_div`: `√(u / t) * t * √(u / t) = u` for `0 ≤ u / t` and `t ≠ 0`.
* `Real.mul_sq_mul_sqrt_div`: `t * (c * √(u / t)) ^ 2 = c ^ 2 * u` for `0 ≤ u / t` and `t ≠ 0`.
* `Real.sqrt_mul_mul_sqrt_div`: `√(a * b) * √(a / b) = a` for `0 ≤ a` and `0 < b`.
* `Real.sqrt_mul_sqrt_of_mul_eq_one`: `√a * √a' = 1` for `0 ≤ a` and `a' * a = 1`.
* `Real.mul_one_add_sqrt_inv_sq` and `Real.mul_one_sub_sqrt_inv_sq`:
  `x (1 ± √(1 / x)) ^ 2 = (1 ± √x) ^ 2` for `0 < x`.
* `Real.sqrt_le_sqrt_two_mul`: `√x ≤ √(2 * x)`.
* `Real.inv_sqrt_le_of_inv_sq_le`: `(√ρ)⁻¹ ≤ d` when `0 < d` and `(d ^ 2)⁻¹ ≤ ρ`.
* `Real.sqrt_div_le_sqrt_div_add_sqrt_div`: dividing by `p ≥ 0` preserves a square-root triangle
  inequality `√x ≤ √a + √b`.
* `Real.inv_sqrt_pow_mul_pow`: `(√a)⁻¹ ^ n * a ^ p = (√a)⁻¹ ^ (n - 2p)` for `0 < a` and `2p ≤ n`.
* `Real.map_inv_sqrt_sq_mul`: a ring homomorphism `f` out of `ℝ` satisfies `f (√a)⁻¹ ^ 2 * f a = 1`.
* `Real.sqrt_pow`: `√(x ^ n) = √x ^ n` for `0 ≤ x`.
* `Real.sqrt_sqrt_pow_four`: `√(√x) ^ 4 = x` for `0 ≤ x`.
* `Real.sqrt_natCast_pow_self_pos`: `0 < √n ^ n` for every natural number `n`.
* `Real.one_sub_sq_two_mul_sqrt_div_one_add`: the complementary square of `2√k / (1 + k)`.
* `Real.sq_two_mul_sqrt_div_one_add_lt_one`: this square is less than `1` for `k ≠ 1`.
* `Real.two_mul_sqrt_div_one_add_eq_abs`: the two rational square-root transformations
  compose to the absolute value on `[-1, 1]`.
* `Real.one_sub_sqrt_one_sub_eq_div`: `1 - √(1 - x) = x / (1 + √(1 - x))` for `x ≤ 1`.
* `Real.sq_sqrt_one_sub_sq`: `√(1 - t²)² = 1 - t²` for `|t| ≤ 1`.
* `Real.sq_div_one_add_sqrt_one_sub_sq`:
  `(t / (1 + √(1 - t²)))² = (1 - √(1 - t²)) / (1 + √(1 - t²))` for `|t| ≤ 1`.
* `Real.sq_sqrt_one_sub_sq_div`: `√(1 - (b / a)²)² = 1 - (b / a)²` whenever `|b| ≤ |a|`.
* `Real.sq_sqrt_one_sub_sq_lt_one`: `√(1 - t²)² < 1` for nonzero `t`.
* `Real.sqrt_one_sub_sq_pos`: `0 < √(1 - t²)` for `t ∈ (-1, 1)`.
* `Real.sqrt_div_pos`, `Real.pos_of_lt_sqrt_div`: for `0 < b`, `0 < √(a / b)` when `0 < a`, and
  `0 < a` when `x < √(a / b)` for some `x ≥ 0`.
* `Real.exists_pos_sq_mul_eq_of_mul_pos`: `μ ^ 2 * x = c` for some `μ > 0` when `0 < c * x`.
* `Real.sqrt_div_le_one_of_nonpos_of_le`, `Real.sq_mul_le_of_sqrt_div_le`: for `p ≤ 0` and
  `p ≤ q`, `√(q / p) ≤ 1`, and `a ^ 2 * p ≤ q` whenever `√(q / p) ≤ a`.
* `Real.two_mul_add_sq_lt_one`, `Real.two_mul_add_sq_lt_one_of_nonneg`: `2 * t + t ^ 2 < 1` for
  `-√2 - 1 < t < √2 - 1` (and in particular for `0 ≤ t < √2 - 1`).
* `Real.sqrt_mul_le_half_add`: `√(ab) ≤ (a + b) / 2` whenever `0 ≤ a + b`.
* `Real.abs_sqrt_sub_sqrt_mul_sqrt_add_sqrt`: `|√x - √y| (√x + √y) = |x - y|` for `0 ≤ x` and
  `0 ≤ y`.
* `Real.max_sqrt_mul_sq_lt_abs_sq_sub`: for `0 ≤ a`, `0 ≤ t`, and `t < |a - √r|`,
  `max (√r * t) (t ^ 2) < |a ^ 2 - r|`.
* `Real.abs_sqrt_sub_one_le_abs_sub_one`: for every real `μ`, `|√μ - 1| ≤ |μ - 1|`.
* `Real.abs_one_sub_inv_sqrt_le_abs_sub_one`: if `1 ≤ μ + √μ`, `|1 - (√μ)⁻¹| ≤ |μ - 1|`.
* `Real.sqrt_add_le_add_sqrt`: for all reals `a` and `b`, `√(a + b) ≤ √a + √b`.
* `Real.sqrt_le_sqrt_add_sqrt_abs_sub`: for all reals `t` and `s`, `√t ≤ √s + √|t - s|`.
* `Real.abs_sqrt_sub_sqrt_le`: for all reals `t` and `s`, `|√t - √s| ≤ √|t - s|`.
* `Real.holderWith_sqrt`: the square root is `1/2`-Hölder on `ℝ` with constant `1`.
* `Real.lipschitzOnWith_sqrt_Ici`: for `ε > 0`, `√` is `(2 √ε)⁻¹`-Lipschitz on `[ε, ∞)`.
* `Real.one_le_sqrt_one_add_sq`: for every real `t`, `1 ≤ √(1 + t²)`.
* `Real.abs_div_sqrt_sq_add_le_one`: for `p ≥ 0` and every real `t`, `|t / √(t² + p)| ≤ 1`.
* `Real.mul_inv_sqrt_one_add_sq_div_sqrt_one_sub_sq`: `y ↦ y / √(1 - y²)` inverts
  `t ↦ t / √(1 + t²)`.
* `Real.sqrt_one_sub_sq_div_inv_sqrt_one_add_sq`: `y ↦ √(1 - y²) / y` recovers `|t|` from
  `1 / √(1 + t²)`.
* `Real.sqrt_one_add_sq_sub_one_le_abs`: for every real `t`, `√(1 + t²) - 1 ≤ |t|`.
* `Real.sqrt_one_add_sq_sub_one_le_sq_div_two`: for every real `t`, `√(1 + t²) - 1 ≤ t² / 2`.
* `Real.two_mul_one_sub_inv_sqrt_one_add_sq_le_sq`: for every real `t`,
  `2 (1 - (√(1 + t²))⁻¹) ≤ t²`.
* `Real.sqrt_sq_add_sq_sub_mem_Icc`: for `t, ε ≥ 0`, `0 ≤ √(t² + ε²) - ε ≤ t`.
* `Real.abs_sqrt_one_add_sq_sub_sqrt_one_add_sq_le`: for all reals `a` and `b`,
  `|√(1 + a²) - √(1 + b²)| ≤ |a - b| (|a| + |b|) / 2`.
* `Real.abs_sqrt_add_sq_sub_sqrt_add_sq_le_abs_sub`: for `c ≥ 0`, `t ↦ √(c + t²)` is `1`-Lipschitz.
* `Real.one_add_div_two_le_sqrt_one_add_sq`: for every real `t`, `(1 + t) / 2 ≤ √(1 + t²)`.
* `Real.abs_mul_inv_sqrt_sq_mul_mul`: for `d ≠ 0` and `0 ≤ c`,
  `|d| (√(d² c p))⁻¹ = (√c)⁻¹ (√p)⁻¹`.
* `Real.inv_sqrt_two_sq_add_inv_sqrt_two_sq`: `((√2)⁻¹)² + ((√2)⁻¹)² = 1`.
* `Real.image_sqrt_sq_add_Ioi`: `r ↦ √(r² + q)` maps `(√(-q), ∞)` onto `(√q, ∞)`.
* `Real.image_sqrt_sq_add_sq_Ioi`: `s ↦ √(s² + x²)` maps `(0, ∞)` onto `(|x|, ∞)`.
* `Real.add_sqrt_sq_add_pos`, `Real.image_add_sqrt_sq_add_eq_Ioi`: for `p > 0`, the substitution
  `t ↦ t + √(t² + p)` is positive and maps `ℝ` onto `(0, ∞)`.
* `Real.strictMono_mul_sqrt_sq_add_sub`: for `c > 0`, `y ↦ y (√(y² + c) − y)` is strictly
  increasing on `ℝ`.
* `Real.setOf_sq_le_eq_Icc`: for `0 ≤ a`, `{x | x² ≤ a} = [-√a, √a]`.
* `Real.abs_le_two_mul_sqrt_iff`: for `0 ≤ q`, `|t| ≤ 2 √q ↔ t² ≤ 4 q`.
* `Real.setOf_le_sq_eq_union`: `{x | a ≤ x²} = (-∞, -√a] ∪ [√a, ∞)`.
* `Real.tendsto_mul_sqrt_nhds_zero`: `c √u → 0` as `u → 0`.
* `Real.tendsto_div_sqrt_atTop`: `c / √u → 0` as `u → ∞`.
* `Real.tendsto_mul_sqrt_nhdsGT_zero`, `Real.tendsto_sqrt_nhdsGT_zero`: for `c > 0`,
  `c √u → 0⁺` as `u → 0⁺`.
* `Real.tendsto_div_mul_add_sqrt_sq_add_atTop`: for `β ≠ -1`,
  `α / (β y + √(y² + c)) → 0` as `y → +∞`.
* `Real.tendsto_sqrt_mul_sqrt_add_one_sub_sqrt`, `Real.tendsto_sqrt_add_one_sub_sqrt`:
  `√x (√(x + 1) - √x) → 1/2` and `√(x + 1) - √x → 0` as `x → ∞`.
* `Real.sq_sqrt_sub_sqrt`: `(√a - √b)² = a + b - 2√(ab)` for `0 ≤ a` and `0 ≤ b`.
* `Real.one_lt_sqrt_add_one_div_sqrt_sub_one`: `1 < (√x + 1) / (√x - 1)` for `1 < x`.
* `Real.add_one_sub_two_mul_sqrt_pos`, `Real.one_lt_add_one_div_add_one_sub_two_mul_sqrt`:
  `0 < x + 1 - 2 √x` for `0 ≤ x`, `x ≠ 1`, and
  `1 < (x + 1) / (x + 1 - 2 √x)` for `0 < x`, `x ≠ 1`.
* `Real.add_div_sub_eq_add_inv_div_two`: `(b + a) / (b - a) = (ρ + ρ⁻¹) / 2` for
  `ρ = (√(b / a) + 1) / (√(b / a) - 1)`, `0 < a` and `0 ≤ b`.
* `Real.sqrt_bounds_of_abs_sub_le`: `√y / r ≤ √x ≤ r √y` when `|x - y| ≤ (1 - r⁻²) y`
  and `1 ≤ r`.
* `Real.sqrt_le_quadratic_add_cubic`, `Real.exists_forall_sqrt_le_quadratic_add_cubic`: explicit
  and uniform quadratic-plus-cubic upper bounds for `√y`.
* `Real.one_le_sqrt_natAbs`: `1 ≤ √d.natAbs` for any nonzero integer `d`.
* `Real.tendsto_sqrt_nhds_zero_iff`: an eventually nonnegative function tends to `0` exactly when
  its square root does.
* `Real.nat_sqrt_floor_le_real_sqrt`, `Real.real_sqrt_lt_nat_sqrt_floor_add_one`,
  `Real.nat_floor_real_sqrt_eq_nat_sqrt_floor`: for every real `x`, the natural square root of
  `⌊x⌋₊` satisfies `Nat.sqrt ⌊x⌋₊ ≤ √x < Nat.sqrt ⌊x⌋₊ + 1`, so `⌊√x⌋₊ = Nat.sqrt ⌊x⌋₊`.
* `Real.nat_sqrt_floor_add_div_le_two_mul_sqrt_add`: for every real `x` and `T = Nat.sqrt ⌊x⌋₊`,
  `T + x / (T + 1/2) ≤ 2√x + 5/3`.
* `Real.floor_sqrt_two`, `Real.fract_sqrt_two`: the integer part `1` and the fractional part
  `√2 - 1` of `√2`.
* `ENNReal.ofReal_sqrt_sq`: `ENNReal.ofReal (√t) ^ 2 = ENNReal.ofReal t` for every real `t`.
* `Real.sqrtUnit`, `Real.sq_sqrtUnit`, `Real.sqrtUnit_sq`: the positive square root of a positive
  real as a unit of `ℝ`, with `(sqrtUnit hQ) ^ 2 = Q` and `sqrtUnit _ = q` for a positive unit `q`.
* `TauCeti.le_sqrt_two_mul_iff_forall_mul_le`: for `0 ≤ D` and `0 ≤ v`, `d ≤ √(2 * v * D)` holds
  iff `t * d ≤ D + v * t ^ 2 / 2` for all `t ≥ 0`.
* `TauCeti.tendsto_sqrt_natCast_atTop`: `√n → ∞` along the natural numbers.
* `TauCeti.tendsto_sqrt_natCast_add_one_atTop`: `√(n + 1) → ∞` along the natural numbers, the
  divergence of the normalization of an `(n + 1) × (n + 1)` random matrix.
* `TauCeti.tendsto_sqrt_one_div_natCast` gives `√(1 / n) → 0` along the natural numbers.

## References

Sources for the reduced-action development:
[LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions) and the
[Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).

`Real.abs_sqrt_sub_one_le_abs_sub_one` and `Real.abs_one_sub_inv_sqrt_le_abs_sub_one` come from
the [AIQ DKPS formalization](https://github.com/AIQ-Kitware/aiq-dkps-formalization),
`ForTauCeti/Analysis/SpecialFunctions/Sqrt.lean`.

`Real.add_sqrt_sq_add_pos` and `Real.image_add_sqrt_sq_add_eq_Ioi` are extracted from, and their
proofs adapted from, Jeremy Tan's
[Mathlib PR #34397](https://github.com/leanprover-community/mathlib4/pull/34397), commit
`376352b6e080265bc0380074baaf9aafa0b70a80`.

`Real.strictMono_mul_sqrt_sq_add_sub` and `Real.tendsto_div_mul_add_sqrt_sq_add_atTop` are
adapted from the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/ErrorFunctions/BoundsAsymptotics/ContinuedFractions.lean`.
-/

public section

namespace Real

open Set in
/-- The map `s ↦ T - s ^ 2` sends `[0, b]` onto `[T - b², T]` for nonnegative `b`. -/
theorem image_sub_sq_Icc {T b : ℝ} (hb : 0 ≤ b) :
    (fun s : ℝ ↦ T - s ^ 2) '' Icc 0 b = Icc (T - b ^ 2) T := by
  apply Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨sub_le_sub_left (pow_le_pow_left₀ hs.1 hs.2 2) _, sub_le_self _ (sq_nonneg s)⟩
  · intro t ht
    have hle : T - t ≤ b ^ 2 := sub_le_comm.1 ht.1
    refine ⟨√(T - t), ⟨sqrt_nonneg _, (sqrt_le_sqrt hle).trans_eq (sqrt_sq hb)⟩, ?_⟩
    dsimp only
    rw [sq_sqrt (sub_nonneg.mpr ht.2), sub_sub_cancel]

open Set in
/-- The map `s ↦ T - s ^ 2` takes values in `[T - b², T]` on `[0, b]`. -/
theorem mapsTo_sub_sq_Icc {T b : ℝ} (hb : 0 ≤ b) :
    MapsTo (fun s : ℝ ↦ T - s ^ 2) (Icc 0 b) (Icc (T - b ^ 2) T) := by
  rw [mapsTo_iff_image_subset, image_sub_sq_Icc hb]

open Set in
/-- The map `s ↦ T - s ^ 2` sends the symmetric slab `[-b, b]` into `[T - b ^ 2, T]`. -/
theorem mapsTo_sub_sq_Icc_neg_self {T b : ℝ} :
    MapsTo (fun s : ℝ ↦ T - s ^ 2) (Icc (-b) b) (Icc (T - b ^ 2) T) := by
  intro s hs
  have h : |s| ∈ Icc 0 b := ⟨abs_nonneg _, abs_le.mpr hs⟩
  simpa only [sq_abs] using mapsTo_sub_sq_Icc (T := T) (h.1.trans h.2) h

open Set in
/-- The map `s ↦ T - s ^ 2` takes values in `(T - b², T)` on `(0, b)`. -/
theorem mapsTo_sub_sq_Ioo {T b : ℝ} :
    MapsTo (fun s : ℝ ↦ T - s ^ 2) (Ioo 0 b) (Ioo (T - b ^ 2) T) := by
  intro s hs
  exact ⟨sub_lt_sub_left (pow_lt_pow_left₀ hs.2 hs.1.le (by decide : 2 ≠ 0)) _,
    sub_lt_self _ (sq_pos_of_pos hs.1)⟩

open Set in
/-- A predicate on the backward interval `[T - τ, T]` holds at each interior square time. -/
theorem forall_Ioo_sub_sq_of_forall_Icc {T τ : ℝ} {P : ℝ → Prop}
    (h : ∀ t ∈ Icc (T - τ) T, P t) : ∀ s ∈ Ioo 0 (√τ), P (T - s ^ 2) := by
  intro s hs
  by_cases hτ : 0 ≤ τ
  · exact h _ (by simpa only [sq_sqrt hτ] using
      mapsTo_sub_sq_Icc (T := T) (sqrt_nonneg τ) (Ioo_subset_Icc_self hs))
  · rw [sqrt_eq_zero_of_nonpos (le_of_not_ge hτ)] at hs
    exact (lt_asymm hs.1 hs.2).elim

/-- For any nonzero integer `d`, `1 ≤ √d.natAbs`. -/
theorem one_le_sqrt_natAbs {d : ℤ} (hd : d ≠ 0) : (1 : ℝ) ≤ √d.natAbs :=
  one_le_sqrt.mpr (by exact_mod_cast Int.natAbs_pos.mpr hd)

/-- For nonnegative `x`, `y`, the difference of squares of `√x` and `√y` in absolute value:
`|√x - √y| (√x + √y) = |x - y|`. -/
@[simp]
theorem abs_sqrt_sub_sqrt_mul_sqrt_add_sqrt (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |√x - √y| * (√x + √y) = |x - y| :=
  calc |√x - √y| * (√x + √y) = |(√x + √y) * (√x - √y)| := by
        rw [abs_mul, abs_of_nonneg (add_nonneg (sqrt_nonneg x) (sqrt_nonneg y))]
        ring
    _ = |x - y| := by rw [← sq_sub_sq, sq_sqrt hx, sq_sqrt hy]

/-- For `0 ≤ a` and `0 ≤ t`, if `t < |a - √r|`, then both `√r * t` and `t ^ 2`
are strictly less than `|a ^ 2 - r|`. No sign hypothesis on `r` is required. -/
theorem max_sqrt_mul_sq_lt_abs_sq_sub {a r t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (h : t < |a - √r|) : max (√r * t) (t ^ 2) < |a ^ 2 - r| := by
  rcases le_or_gt r 0 with hr | hr
  · rw [sqrt_eq_zero_of_nonpos hr]
    simp only [sqrt_eq_zero_of_nonpos hr, sub_zero, abs_of_nonneg ha] at h
    rw [abs_of_nonneg (by nlinarith : 0 ≤ a ^ 2 - r), zero_mul, max_eq_right (sq_nonneg t)]
    nlinarith [mul_self_lt_mul_self ht h]
  have hab : |a - √r| ≤ a + √r :=
    abs_le.mpr ⟨by linarith, by nlinarith [sqrt_nonneg r]⟩
  have heq : |a ^ 2 - r| = |a - √r| * (a + √r) := by
    rw [← abs_sqrt_sub_sqrt_mul_sqrt_add_sqrt _ _ (sq_nonneg a) hr.le, sqrt_sq ha]
  rw [heq]
  refine max_lt_iff.mpr ⟨?_, ?_⟩
  · simpa only [mul_comm] using
      (mul_lt_mul_of_pos_right h (sqrt_pos.mpr hr)).trans_le
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha) (abs_nonneg (a - √r)))
  · nlinarith [mul_self_lt_mul_self ht h,
      mul_le_mul_of_nonneg_left hab (abs_nonneg (a - √r))]


/-- Multiplying by `(√a)⁻¹` and squaring divides the square by `a`. -/
@[simp]
theorem inv_sqrt_mul_sq {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : ((√a)⁻¹ * x) ^ 2 = x ^ 2 / a := by
  rw [mul_pow, inv_pow, sq_sqrt ha, inv_mul_eq_div]

/-- A real number whose square is at most `B` is at most `√(B / s)` in absolute value after
division by `√s`. For `s ≤ 0` the left side is `0`. -/
theorem abs_inv_sqrt_mul_le_sqrt_div {s t B : ℝ} (h : t ^ 2 ≤ B) :
    |(√s)⁻¹ * t| ≤ √(B / s) := by
  rcases le_or_gt s 0 with hs | hs
  · simp [Real.sqrt_eq_zero'.2 hs]
  replace hs := hs.le
  refine Real.abs_le_sqrt ?_
  rw [Real.inv_sqrt_mul_sq hs]
  exact div_le_div_of_nonneg_right h hs

/-- Dividing by `√a` and squaring divides the square by `a`. -/
theorem div_sqrt_sq {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : (x / √a) ^ 2 = x ^ 2 / a := by
  rw [div_pow, sq_sqrt ha]

/-- Dividing a real number by the square root of its absolute value gives its signed
square root, including at zero. -/
theorem div_sqrt_abs (x : ℝ) : x / √|x| = sign x * √|x| := by
  obtain hn | rfl | hp := lt_trichotomy x (0 : ℝ)
  · rw [abs_of_neg hn, sign_of_neg hn, neg_one_mul]
    simpa only [neg_div, neg_neg] using congrArg Neg.neg (div_sqrt (x := -x))
  · simp
  · rw [abs_of_pos hp, sign_of_pos hp, one_mul, div_sqrt]

/-- The square of a real number divided by the square root of its absolute value
is its absolute value. -/
theorem div_sqrt_abs_sq (x : ℝ) : (x / √|x|) ^ 2 = |x| := by
  rw [div_sqrt_abs]
  obtain hn | rfl | hp := lt_trichotomy x (0 : ℝ)
  · rw [sign_of_neg hn, neg_one_mul, neg_sq, sq_sqrt (abs_nonneg x)]
  · simp
  · rw [sign_of_pos hp, one_mul, sq_sqrt (abs_nonneg x)]

/-- Multiplying the signed square root by the inverse square root of the absolute
value recovers the sign, including at zero. -/
theorem div_sqrt_abs_mul_inv_sqrt_abs (x : ℝ) : x / √|x| * (√|x|)⁻¹ = sign x := by
  by_cases hx : x = 0
  · subst x; simp
  rw [div_sqrt_abs, mul_assoc, mul_inv_cancel₀ (sqrt_pos.2 (abs_pos.2 hx)).ne', mul_one]

/-- A lower bound `(d ^ 2)⁻¹ ≤ ρ` with `0 < d` bounds the inverse square root: `(√ρ)⁻¹ ≤ d`. -/
theorem inv_sqrt_le_of_inv_sq_le {ρ d : ℝ} (hd : 0 < d) (h : (d ^ 2)⁻¹ ≤ ρ) : (√ρ)⁻¹ ≤ d := by
  have h' := sqrt_le_sqrt h
  rw [sqrt_inv, sqrt_sq hd.le] at h'
  simpa using inv_anti₀ (inv_pos.2 hd) h'

/-- A square factor comes out of a square root as its absolute value. -/
theorem sqrt_sq_mul (x y : ℝ) : √(x ^ 2 * y) = |x| * √y := by
  rw [sqrt_mul (sq_nonneg _), sqrt_sq_eq_abs]

/-- Factor `|x|` out of `√(x² + y)` for nonzero `x`. -/
theorem sqrt_sq_add_eq_mul_sqrt {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    √(x ^ 2 + y) = |x| * √(1 + y / x ^ 2) := by
  have hfac : x ^ 2 + y = x ^ 2 * (1 + y / x ^ 2) := by field_simp
  rw [hfac, sqrt_sq_mul]

/-- A square factor comes out of a square root as its absolute value, on the right:
`√(x * y ^ 2) = √x * |y|`. -/
theorem sqrt_mul_sq (x y : ℝ) : √(x * y ^ 2) = √x * |y| := by
  rw [sqrt_mul' _ (sq_nonneg _), sqrt_sq_eq_abs]

/-- A nonnegative factor comes out of a square root against the quotient by it:
`√(x * y) = y * √(x / y)` for `0 ≤ y`. Both sides vanish at `y = 0`. -/
theorem sqrt_mul_eq_mul_sqrt_div (x : ℝ) {y : ℝ} (hy : 0 ≤ y) : √(x * y) = y * √(x / y) := by
  rw [sqrt_mul' x hy, sqrt_div' x hy, mul_div_left_comm, div_sqrt]

/-- Conjugating `t` by `√(u / t)` recovers `u`: `√(u / t) * t * √(u / t) = u` when `u / t` is
nonnegative and `t ≠ 0`. -/
theorem sqrt_div_mul_mul_sqrt_div {u t : ℝ} (h : 0 ≤ u / t) (ht : t ≠ 0) :
    √(u / t) * t * √(u / t) = u := by
  rw [mul_right_comm, mul_self_sqrt h, div_mul_cancel₀ _ ht]

/-- `t` times the square of `c √(u / t)` is `c ^ 2 * u`, when `0 ≤ u / t` and `t ≠ 0`. -/
theorem mul_sq_mul_sqrt_div {u t : ℝ} (h : 0 ≤ u / t) (ht : t ≠ 0) (c : ℝ) :
    t * (c * √(u / t)) ^ 2 = c ^ 2 * u := by
  linear_combination c ^ 2 * sqrt_div_mul_mul_sqrt_div h ht

/-- `√(x / a) √(x / b) = x / √(a b)` for `0 ≤ a` and `0 ≤ x`; for `a, b > 0` and `x = A` this is
the product of the semi-axes of the ellipse `a u² + b y² = A`. There is no sign hypothesis on `b`:
both sides vanish when `b < 0`. -/
theorem sqrt_div_mul_sqrt_div {a b x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    √(x / a) * √(x / b) = x / √(a * b) := by
  rcases le_or_gt 0 b with hb | hb
  · rw [← sqrt_mul (div_nonneg hx ha), div_mul_div_comm, sqrt_div' _ (mul_nonneg ha hb),
      sqrt_mul_self hx]
  · rw [sqrt_eq_zero'.2 (div_nonpos_of_nonneg_of_nonpos hx hb.le),
      sqrt_eq_zero'.2 (mul_nonpos_of_nonneg_of_nonpos ha hb.le), mul_zero, div_zero]

/-- A factor common to two square roots comes out: for `0 ≤ a` and `0 ≤ t`,
`√(a t) √(t b) = t √(a b)`. -/
theorem sqrt_mul_mul_sqrt_mul {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (b : ℝ) :
    √(a * t) * √(t * b) = t * √(a * b) := by
  rw [sqrt_mul ha, sqrt_mul ht, sqrt_mul ha]
  linear_combination √a * √b * mul_self_sqrt ht

/-- For `0 ≤ a` and `0 < b`, the square roots of the product and of the quotient of `a` and `b`
multiply to `a`: `√(a b) √(a / b) = a`. -/
theorem sqrt_mul_mul_sqrt_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    √(a * b) * √(a / b) = a := by
  rw [sqrt_mul_eq_mul_sqrt_div a hb.le, mul_comm b,
    sqrt_div_mul_mul_sqrt_div (div_nonneg ha hb.le) hb.ne']

/-- Square roots of reciprocals multiply to `1`: if `0 ≤ a` and `a' * a = 1`, then
`√a * √a' = 1`. -/
theorem sqrt_mul_sqrt_of_mul_eq_one {a a' : ℝ} (ha : 0 ≤ a) (h : a' * a = 1) :
    √a * √a' = 1 := by
  rw [← sqrt_mul ha, mul_comm a, h, sqrt_one]

/-- For `0 < x`, rescaling `(1 + √(1 / x)) ^ 2` by `x` gives `(1 + √x) ^ 2`. -/
theorem mul_one_add_sqrt_inv_sq {x : ℝ} (hx : 0 < x) : x * (1 + √x⁻¹) ^ 2 = (1 + √x) ^ 2 := by
  have hs : √x ≠ 0 := (sqrt_pos.2 hx).ne'
  rw [sqrt_inv]
  nth_rewrite 1 [← sq_sqrt hx.le]
  field_simp
  ring

/-- For `0 < x`, rescaling `(1 - √(1 / x)) ^ 2` by `x` gives `(1 - √x) ^ 2`. -/
theorem mul_one_sub_sqrt_inv_sq {x : ℝ} (hx : 0 < x) : x * (1 - √x⁻¹) ^ 2 = (1 - √x) ^ 2 := by
  have hs : √x ≠ 0 := (sqrt_pos.2 hx).ne'
  rw [sqrt_inv]
  nth_rewrite 1 [← sq_sqrt hx.le]
  field_simp
  ring

/-- Doubling the argument does not decrease the square root. There is no sign hypothesis: both
sides vanish when `x ≤ 0`. -/
theorem sqrt_le_sqrt_two_mul (x : ℝ) : √x ≤ √(2 * x) := by
  rcases le_total 0 x with h | h
  · exact sqrt_le_sqrt (by linarith)
  · rw [sqrt_eq_zero_of_nonpos h]
    positivity

/-- An upper bound by the square root of a product gives a bound for the scaled square. -/
theorem sq_div_le_of_le_sqrt_mul {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : a ≤ √(b * c)) : a ^ 2 / b ≤ c := by
  rcases le_or_gt b 0 with hb | hb
  · exact (div_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hb).trans hc
  apply (div_le_iff₀ hb).mpr
  simpa only [sq_sqrt (mul_nonneg hb.le hc), mul_comm c b] using
    (sq_le_sq₀ ha (sqrt_nonneg _)).mpr h

/-- Dividing by `p ≥ 0` preserves a square-root triangle inequality: if `√x ≤ √a + √b`, then
`√(x / p) ≤ √(a / p) + √(b / p)`. -/
theorem sqrt_div_le_sqrt_div_add_sqrt_div {x a b p : ℝ} (h : √x ≤ √a + √b) (hp : 0 ≤ p) :
    √(x / p) ≤ √(a / p) + √(b / p) := by
  rw [sqrt_div' _ hp, sqrt_div' _ hp, sqrt_div' _ hp, ← add_div]
  exact div_le_div_of_nonneg_right h (sqrt_nonneg p)

/-- Taking square roots in a bound with a small factor: if `Z ≤ (K² / r) (T + T')` with `0 ≤ r`
and `0 ≤ K`, then `√Z ≤ (K / √r) (√T + √T')`. No sign is needed on `T` or `T'`, since
`(√T) ^ 2 = max T 0` (`Real.sq_sqrt'`). -/
theorem sqrt_le_div_sqrt_mul_add_sqrt {Z T T' K r : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hZ : Z ≤ K ^ 2 / r * (T + T')) :
    √Z ≤ K / √r * (√T + √T') := by
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, div_pow, sq_sqrt hr]
  have hsum : T + T' ≤ (√T + √T') ^ 2 := by
    nlinarith [sqrt_nonneg T, sqrt_nonneg T', (le_max_left T 0).trans_eq (sq_sqrt' (x := T)).symm,
      (le_max_left T' 0).trans_eq (sq_sqrt' (x := T')).symm]
  calc Z ≤ K ^ 2 / r * (T + T') := hZ
    _ ≤ K ^ 2 / r * (√T + √T') ^ 2 := by gcongr

/-- A power of a nonnegative `a` is an even power of its square root: `a ^ m = √a ^ (2m)`. -/
theorem pow_eq_sqrt_pow_two_mul {a : ℝ} (ha : 0 ≤ a) (m : ℕ) : a ^ m = √a ^ (2 * m) := by
  rw [pow_mul, sq_sqrt ha]

/-- Powers of `(√a)⁻¹` absorb powers of `a`: `(√a)⁻¹ ^ n * a ^ p = (√a)⁻¹ ^ (n - 2p)` for
`0 < a` and `2p ≤ n`. -/
theorem inv_sqrt_pow_mul_pow {a : ℝ} (ha : 0 < a) {n p : ℕ} (h : 2 * p ≤ n) :
    (√a)⁻¹ ^ n * a ^ p = (√a)⁻¹ ^ (n - 2 * p) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_eq_sqrt_pow_two_mul ha.le, pow_add, mul_right_comm, ← mul_pow,
    inv_mul_cancel₀ (sqrt_pos.2 ha).ne', one_pow, one_mul]

/-- `(√a)⁻¹ ^ 2 * a = 1` for `0 < a`. -/
theorem inv_sqrt_sq_mul {a : ℝ} (ha : 0 < a) : (√a)⁻¹ ^ 2 * a = 1 := by
  simpa using inv_sqrt_pow_mul_pow ha (n := 2) (p := 1) le_rfl

/-- Scaling a centred average of `n` reals by `√n` gives their normalised centred sum:
`√n (n⁻¹ ∑ᵢ yᵢ - c) = (√n)⁻¹ ∑ᵢ (yᵢ - c)`. Both sides vanish for `n = 0`. -/
theorem sqrt_mul_inv_mul_sum_sub (n : ℕ) (y : Fin n → ℝ) (c : ℝ) :
    √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i, y i - c) = (√(n : ℝ))⁻¹ * ∑ i, (y i - c) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  rw [sq_sqrt hn'.le]

/-- Any ring homomorphism out of `ℝ` sends `(√a)⁻¹ ^ 2 * a = 1` (for `0 < a`) to its image. -/
theorem map_inv_sqrt_sq_mul {R : Type*} [Semiring R] (f : ℝ →+* R) {a : ℝ} (ha : 0 < a) :
    f (√a)⁻¹ ^ 2 * f a = 1 := by
  rw [← map_pow, ← map_mul, inv_sqrt_sq_mul ha, map_one]

/-- The square root of a power of a nonnegative number is the power of its square root:
`√(x ^ n) = √x ^ n`. -/
theorem sqrt_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : √(x ^ n) = √x ^ n := by
  rw [← sqrt_sq (pow_nonneg (sqrt_nonneg x) n), ← pow_mul, mul_comm, pow_mul, sq_sqrt hx]

/-- The fourth power of the iterated square root `√(√x)` is `x` for `0 ≤ x`. -/
theorem sqrt_sqrt_pow_four {x : ℝ} (hx : 0 ≤ x) : √(√x) ^ 4 = x := by
  rw [show √(√x) ^ 4 = (√(√x) ^ 2) ^ 2 by ring, sq_sqrt (sqrt_nonneg _), sq_sqrt hx]

/-- The power `√n ^ n` (the constant `n^{n/2}`) is positive; it is `1` for `n = 0`. -/
theorem sqrt_natCast_pow_self_pos (n : ℕ) : 0 < √(n : ℝ) ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · exact pow_pos (sqrt_pos.mpr (Nat.cast_pos.mpr hn)) n

/-- The complementary square of `2√k / (1 + k)` is `((1 - k) / (1 + k))²`. -/
theorem one_sub_sq_two_mul_sqrt_div_one_add {k : ℝ} (hk : 0 ≤ k) :
    1 - (2 * √k / (1 + k)) ^ 2 = ((1 - k) / (1 + k)) ^ 2 := by
  field_simp
  rw [sq_sqrt hk]
  ring

/-- For `k ≠ 1`, the square of `2√k / (1 + k)` is strictly less than `1`. For negative `k` it is
`0`, since `√k = 0`. -/
theorem sq_two_mul_sqrt_div_one_add_lt_one {k : ℝ} (hk₁ : k ≠ 1) :
    (2 * √k / (1 + k)) ^ 2 < 1 := by
  rcases lt_or_ge k 0 with hk | hk₀
  · rw [sqrt_eq_zero_of_nonpos hk.le]
    norm_num
  have hp : 0 < 1 + k := by linarith
  have hne : (1 - k) / (1 + k) ≠ 0 := div_ne_zero (sub_ne_zero.2 hk₁.symm) hp.ne'
  have hsq := one_sub_sq_two_mul_sqrt_div_one_add hk₀
  linarith [sq_pos_of_ne_zero hne]

/-- For `k² ≤ 1`, applying `x ↦ 2√x / (1 + x)` to
`(1 - √(1 - k²)) / (1 + √(1 - k²))` gives `|k|`. -/
theorem two_mul_sqrt_div_one_add_eq_abs {k : ℝ} (hk : k ^ 2 ≤ 1) :
    2 * √((1 - √(1 - k ^ 2)) / (1 + √(1 - k ^ 2))) /
      (1 + (1 - √(1 - k ^ 2)) / (1 + √(1 - k ^ 2))) = |k| := by
  set c := √(1 - k ^ 2)
  have hc : 0 ≤ c := sqrt_nonneg _
  have hc₁ : c ≤ 1 := sqrt_le_one.2 (by nlinarith)
  have hcsq : c ^ 2 = 1 - k ^ 2 := sq_sqrt (by linarith)
  have hp : 0 < 1 + c := by linarith
  have hq : 0 ≤ (1 - c) / (1 + c) := div_nonneg (by linarith) hp.le
  have hnn : 0 ≤ 2 * √((1 - c) / (1 + c)) / (1 + (1 - c) / (1 + c)) := by
    positivity
  rw [← sqrt_sq_eq_abs, ← sqrt_sq hnn]
  congr 1
  rw [div_pow, mul_pow, sq_sqrt hq]
  field_simp
  linear_combination -4 * hcsq

/-- Rationalizing `1 - √(1 - x)`: it equals `x / (1 + √(1 - x))` for `x ≤ 1`. With `x = 4 a c`
this turns the smaller root `(1 - √(1 - 4 a c)) / (2 a)` of `a r² - r + c` into
`2 c / (1 + √(1 - 4 a c))`, which also makes sense at `a = 0`. -/
theorem one_sub_sqrt_one_sub_eq_div {x : ℝ} (hx : x ≤ 1) :
    1 - √(1 - x) = x / (1 + √(1 - x)) := by
  rw [eq_div_iff (by positivity)]
  linear_combination -sq_sqrt (sub_nonneg.mpr hx)

/-- For `|t| ≤ 1`, squaring `√(1 - t²)` recovers its argument. -/
theorem sq_sqrt_one_sub_sq {t : ℝ} (ht : |t| ≤ 1) : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := by
  have : t ^ 2 ≤ 1 := by nlinarith [abs_nonneg t, sq_abs t]
  exact sq_sqrt (by linarith)

/-- The squared half-angle quotient can be rationalized when `|t| ≤ 1`. -/
theorem sq_div_one_add_sqrt_one_sub_sq {t : ℝ} (ht : |t| ≤ 1) :
    (t / (1 + √(1 - t ^ 2))) ^ 2 =
      (1 - √(1 - t ^ 2)) / (1 + √(1 - t ^ 2)) := by
  set s := √(1 - t ^ 2)
  have hs : s ^ 2 = 1 - t ^ 2 := sq_sqrt_one_sub_sq ht
  have ht₂ : t ^ 2 = 1 - s ^ 2 := by linarith
  have hs₀ : 0 ≤ s := sqrt_nonneg _
  rw [div_pow, ht₂]
  field_simp
  ring

/-- Whenever `|b| ≤ |a|`, squaring `√(1 - (b / a)²)` recovers its argument. -/
theorem sq_sqrt_one_sub_sq_div {a b : ℝ} (h : |b| ≤ |a|) :
    (√(1 - (b / a) ^ 2)) ^ 2 = 1 - (b / a) ^ 2 :=
  sq_sqrt_one_sub_sq (by rw [abs_div]; exact div_le_one_of_le₀ h (abs_nonneg a))

/-- For any nonzero real input, the square of `√(1 - t²)` is less than `1`. -/
theorem sq_sqrt_one_sub_sq_lt_one {t : ℝ} (ht : t ≠ 0) :
    (√(1 - t ^ 2)) ^ 2 < 1 := by
  rw [sq_sqrt']
  exact max_lt (by nlinarith [sq_pos_of_ne_zero ht]) zero_lt_one

/-- For `t ∈ (-1, 1)`, the square root `√(1 - t²)` is positive. -/
theorem sqrt_one_sub_sq_pos {t : ℝ} (ht : t ∈ Set.Ioo (-1) 1) : 0 < √(1 - t ^ 2) :=
  sqrt_pos.2 (by nlinarith [ht.1, ht.2])

/-- For `0 < a` and `0 < b`, the square root `√(a / b)` is positive. -/
theorem sqrt_div_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < √(a / b) :=
  sqrt_pos.2 (div_pos ha hb)

/-- For `0 < b`, the number `a` is positive when `√(a / b)` exceeds some `x ≥ 0`. -/
theorem pos_of_lt_sqrt_div {a b x : ℝ} (hb : 0 < b) (hx₀ : 0 ≤ x) (hx : x < √(a / b)) : 0 < a :=
  (div_pos_iff_of_pos_right hb).1 (sqrt_pos.1 (hx₀.trans_lt hx))

/-- A value `x` of the same sign as `c` can be rescaled to `c` by a positive square. -/
theorem exists_pos_sq_mul_eq_of_mul_pos {c x : ℝ} (h : 0 < c * x) :
    ∃ μ : ℝ, 0 < μ ∧ μ ^ 2 * x = c := by
  have hcx : 0 < c / x := div_pos_iff.2 (mul_pos_iff.1 h)
  have hx : x ≠ 0 := by rintro rfl; simp at h
  refine ⟨√(c / x), sqrt_pos.2 hcx, ?_⟩
  rw [sq_sqrt hcx.le]
  field_simp

/-- For `p ≤ 0` and `p ≤ q`, the ratio `q / p` is at most `1`, so `√(q / p) ≤ 1`. -/
theorem sqrt_div_le_one_of_nonpos_of_le {p q : ℝ} (hp : p ≤ 0) (hpq : p ≤ q) :
    √(q / p) ≤ 1 := by
  rcases hp.lt_or_eq with hp | rfl
  · exact sqrt_le_one.2 ((div_le_one_of_neg hp).2 hpq)
  · simp

/-- For `p ≤ 0` and `p ≤ q`, rescaling `p` by the square of any `a ≥ √(q / p)` gives at most `q`:
`a ^ 2 * p ≤ q`. -/
theorem sq_mul_le_of_sqrt_div_le {p q a : ℝ} (hp : p ≤ 0) (hpq : p ≤ q) (ha : √(q / p) ≤ a) :
    a ^ 2 * p ≤ q := by
  rcases hp.lt_or_eq with hp | rfl
  · calc a ^ 2 * p ≤ q / p * p := mul_le_mul_of_nonpos_right (sqrt_le_iff.1 ha).2 hp.le
      _ = q := div_mul_cancel₀ q hp.ne
  · simpa using hpq

/-- Whenever `-√2 - 1 < t < √2 - 1`, the quadratic majorant `2 * t + t ^ 2` is strictly less
than `1`. -/
theorem two_mul_add_sq_lt_one {t : ℝ} (ht₀ : -√2 - 1 < t) (ht : t < √2 - 1) :
    2 * t + t ^ 2 < 1 := by
  have hlt : |t + 1| < √2 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hsq : |t + 1| ^ 2 < √2 ^ 2 := (sq_lt_sq₀ (abs_nonneg _) (sqrt_nonneg 2)).2 hlt
  rw [sq_abs, sq_sqrt zero_le_two] at hsq
  linarith

/-- Nonnegative special case of `two_mul_add_sq_lt_one`: whenever `0 ≤ t < √2 - 1`,
`2 * t + t ^ 2 < 1`. -/
theorem two_mul_add_sq_lt_one_of_nonneg {t : ℝ} (ht₀ : 0 ≤ t) (ht : t < √2 - 1) :
    2 * t + t ^ 2 < 1 :=
  two_mul_add_sq_lt_one (by linarith [sqrt_nonneg 2]) ht

/-- Whenever `0 ≤ a + b`, `√(ab) ≤ (a + b) / 2`. For nonnegative `a` and `b` this is the AM–GM
inequality (extending `NNReal.sqrt_mul_le_half_add` to real numbers); if one of `a`, `b` is
negative while `0 ≤ a + b`, then `a * b ≤ 0` and the left-hand side vanishes. -/
theorem sqrt_mul_le_half_add {a b : ℝ} (h : 0 ≤ a + b) :
    √(a * b) ≤ (a + b) / 2 :=
  sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg (a - b)]⟩

/-- The equality case of `2 √(p q - (r / 2)²) ≤ p + q`: for `p, q ≥ 0`,
`2 √(p q - (r / 2)²) = p + q` exactly when `p = q` and `r = 0`, provided `r` vanishes with `p`.
This is the equality case of `2 |v ∧ w| ≤ |v|² + |w|²` for the Gram determinant of two vectors. -/
theorem two_mul_sqrt_mul_sub_sq_eq_add_iff {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : p = 0 → r = 0) :
    2 * √(p * q - (2⁻¹ * r) ^ 2) = p + q ↔ p = q ∧ r = 0 := by
  constructor
  · intro heq
    -- A negative Gram determinant would force `p + q = 0`, hence `r = 0` and a determinant `0`.
    have hG : 0 ≤ p * q - (2⁻¹ * r) ^ 2 := by
      by_contra hneg
      rw [Real.sqrt_eq_zero'.2 (le_of_not_ge hneg), mul_zero] at heq
      have hp0 : p = 0 := by linarith
      rw [hp0, hr hp0] at hneg
      norm_num at hneg
    have h4 : (2 * √(p * q - (2⁻¹ * r) ^ 2)) ^ 2 = 4 * (p * q - (2⁻¹ * r) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hG]
      norm_num
    rw [heq] at h4
    refine ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (p - q), sq_nonneg r]
  · rintro ⟨rfl, rfl⟩
    rw [show p * p - (2⁻¹ * 0 : ℝ) ^ 2 = p * p by ring, Real.sqrt_mul_self hp]
    ring

/-- For every real `μ`, the square root is no farther from `1` than `μ` is:
`|√μ - 1| ≤ |μ - 1|`. -/
theorem abs_sqrt_sub_one_le_abs_sub_one (μ : ℝ) :
    |√μ - 1| ≤ |μ - 1| := by
  rcases le_total 0 μ with hμ | hμ
  · have h := abs_sqrt_sub_sqrt_mul_sqrt_add_sqrt μ 1 hμ zero_le_one
    rw [sqrt_one] at h
    calc |√μ - 1| ≤ |√μ - 1| * (√μ + 1) :=
          le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_left (sqrt_nonneg μ))
      _ = |μ - 1| := h
  · rw [sqrt_eq_zero_of_nonpos hμ, abs_of_nonpos (by linarith : μ - 1 ≤ 0)]
    norm_num
    linarith

/-- If `1 ≤ μ + √μ`, then the inverse square root is no farther from `1` than `μ` is:
`|1 - (√μ)⁻¹| ≤ |μ - 1|`. The hypothesis forces `0 < μ` and holds for `1 / 2 ≤ μ`; for positive
`μ ≠ 1` it is equivalent to the bound. -/
theorem abs_one_sub_inv_sqrt_le_abs_sub_one (μ : ℝ) (hμ : 1 ≤ μ + √μ) :
    |1 - (√μ)⁻¹| ≤ |μ - 1| := by
  have hμ₀ : 0 < μ := by
    by_contra! h
    rw [sqrt_eq_zero_of_nonpos h] at hμ
    linarith
  have hs : 0 < √μ := sqrt_pos.2 hμ₀
  have h := abs_sqrt_sub_sqrt_mul_sqrt_add_sqrt μ 1 hμ₀.le zero_le_one
  rw [sqrt_one] at h
  -- `|1 - (√μ)⁻¹| = |√μ - 1| / √μ`, and `1 ≤ (√μ + 1) √μ = μ + √μ`.
  have h1 : 1 ≤ (√μ + 1) * √μ := by rwa [add_one_mul, mul_self_sqrt hμ₀.le]
  calc |1 - (√μ)⁻¹| = |√μ - 1| / √μ := by
        rw [inv_eq_one_div, one_sub_div hs.ne', abs_div, abs_of_pos hs]
    _ ≤ |√μ - 1| * (√μ + 1) := by
        rw [div_le_iff₀ hs, mul_assoc]
        exact le_mul_of_one_le_right (abs_nonneg _) h1
    _ = |μ - 1| := h

/-- Subadditivity of the square root: `√(a + b) ≤ √a + √b`. -/
theorem sqrt_add_le_add_sqrt (a b : ℝ) : √(a + b) ≤ √a + √b := by
  rw [sqrt_le_left (by positivity), add_sq, sq_sqrt', sq_sqrt']
  nlinarith [le_max_left a 0, le_max_left b 0, mul_nonneg (sqrt_nonneg a) (sqrt_nonneg b)]

/-- For all reals `t` and `s`, `√t ≤ √s + √|t - s|`. -/
theorem sqrt_le_sqrt_add_sqrt_abs_sub (t s : ℝ) : √t ≤ √s + √|t - s| :=
  (sqrt_le_sqrt (by linarith [le_abs_self (t - s)])).trans (sqrt_add_le_add_sqrt s |t - s|)

/-- **The square root is `1/2`-Hölder.** For all reals `t` and `s`, `|√t - √s| ≤ √|t - s|`. -/
theorem abs_sqrt_sub_sqrt_le (t s : ℝ) : |√t - √s| ≤ √|t - s| := by
  have h₁ := sqrt_le_sqrt_add_sqrt_abs_sub t s
  have h₂ := sqrt_le_sqrt_add_sqrt_abs_sub s t
  rw [abs_sub_comm s t] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

open scoped NNReal in
/-- The square root is `1/2`-Hölder on `ℝ` with constant `1`. -/
theorem holderWith_sqrt : HolderWith 1 (1 / 2 : ℝ≥0) Real.sqrt := by
  intro s t
  rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa [Real.dist_eq, Real.sqrt_eq_rpow] using abs_sqrt_sub_sqrt_le s t

/-- **Away from `0` the square root is Lipschitz.** For `ε > 0` it is `(2 √ε)⁻¹`-Lipschitz on
`[ε, ∞)`. -/
theorem lipschitzOnWith_sqrt_Ici {ε : ℝ} (hε : 0 < ε) :
    LipschitzOnWith (toNNReal (2 * √ε)⁻¹) sqrt (Set.Ici ε) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hx' : ε ≤ x := Set.mem_Ici.1 hx
  have hy' : ε ≤ y := Set.mem_Ici.1 hy
  have hpos : 0 < 2 * √ε := by positivity
  have hsum : 2 * √ε ≤ √x + √y := by linarith [sqrt_le_sqrt hx', sqrt_le_sqrt hy']
  rw [dist_eq, dist_eq, coe_toNNReal _ (by positivity), inv_mul_eq_div, le_div_iff₀ hpos,
    ← abs_sqrt_sub_sqrt_mul_sqrt_add_sqrt x y (hε.le.trans hx') (hε.le.trans hy')]
  exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)

/-- For every real `t`, `1 ≤ √(1 + t²)`. -/
theorem one_le_sqrt_one_add_sq (t : ℝ) : 1 ≤ √(1 + t ^ 2) :=
  one_le_sqrt.mpr (by nlinarith [sq_nonneg t])

/-- The reciprocal `(√(1 + x²))⁻¹` decreases with `|x|`. -/
theorem inv_sqrt_one_add_sq_le_iff {x y : ℝ} :
    (√(1 + x ^ 2))⁻¹ ≤ (√(1 + y ^ 2))⁻¹ ↔ |y| ≤ |x| := by
  rw [inv_le_inv₀ (by positivity) (by positivity), sqrt_le_sqrt_iff (by positivity),
    add_le_add_iff_left, sq_le_sq]

/-- The reciprocal `(√(1 + x²))⁻¹` strictly decreases with `|x|`. -/
theorem inv_sqrt_one_add_sq_lt_iff {x y : ℝ} :
    (√(1 + x ^ 2))⁻¹ < (√(1 + y ^ 2))⁻¹ ↔ |y| < |x| := by
  rw [inv_lt_inv₀ (by positivity) (by positivity), sqrt_lt_sqrt_iff (by positivity),
    add_lt_add_iff_left, sq_lt_sq]

/-- Scaling both legs of a right triangle by the positive leg rescales its hypotenuse. -/
theorem sqrt_one_add_div_sq {b : ℝ} (hb : 0 < b) (a : ℝ) :
    √(1 + (a / b) ^ 2) = √(b ^ 2 + a ^ 2) / b := by
  apply (sq_eq_sq₀ (sqrt_nonneg _) (div_nonneg (sqrt_nonneg _) hb.le)).mp
  rw [sq_sqrt (by positivity), div_pow, div_pow, sq_sqrt (by positivity)]
  field_simp

/-- For `p ≥ 0` and every real `t`, `|t / √(t² + p)| ≤ 1`, including when the
square root vanishes. -/
theorem abs_div_sqrt_sq_add_le_one {p : ℝ} (hp : 0 ≤ p) (t : ℝ) :
    |t / √(t ^ 2 + p)| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (sqrt_nonneg _)]
  exact div_le_one_of_le₀ (abs_le_sqrt (le_add_of_nonneg_right hp)) (sqrt_nonneg _)

/-- The map `y ↦ y / √(1 - y²)` inverts `t ↦ t / √(1 + t²)` on every real `t`. -/
theorem mul_inv_sqrt_one_add_sq_div_sqrt_one_sub_sq (t : ℝ) :
    t * (√(1 + t ^ 2))⁻¹ / √(1 - (t * (√(1 + t ^ 2))⁻¹) ^ 2) = t := by
  have hs : 0 < (√(1 + t ^ 2))⁻¹ := inv_pos.2 (sqrt_pos.2 (by positivity))
  have h : 1 - (t * (√(1 + t ^ 2))⁻¹) ^ 2 = (√(1 + t ^ 2))⁻¹ ^ 2 := by
    rw [mul_pow, inv_pow, sq_sqrt (by positivity)]
    field_simp
    ring
  rw [h, sqrt_sq hs.le, mul_div_assoc, div_self hs.ne', mul_one]

/-- The map `y ↦ √(1 - y²) / y` recovers `|t|` from `1 / √(1 + t²)`, for every real `t`. -/
theorem sqrt_one_sub_sq_div_inv_sqrt_one_add_sq (t : ℝ) :
    √(1 - ((√(1 + t ^ 2))⁻¹) ^ 2) / (√(1 + t ^ 2))⁻¹ = |t| := by
  have hs : 0 < (√(1 + t ^ 2))⁻¹ := inv_pos.2 (sqrt_pos.2 (by positivity))
  have h : 1 - ((√(1 + t ^ 2))⁻¹) ^ 2 = (|t| * (√(1 + t ^ 2))⁻¹) ^ 2 := by
    rw [mul_pow, inv_pow, sq_sqrt (by positivity), sq_abs]
    field_simp
    ring
  rw [h, sqrt_sq (by positivity), mul_div_assoc, div_self hs.ne', mul_one]

/-- The modular `√(1 + t²) - 1` grows at most linearly: `√(1 + t²) - 1 ≤ |t|`. -/
theorem sqrt_one_add_sq_sub_one_le_abs (t : ℝ) : √(1 + t ^ 2) - 1 ≤ |t| := by
  rw [sub_le_iff_le_add']
  have h := sqrt_add_le_add_sqrt 1 (t ^ 2)
  rwa [sqrt_one, sqrt_sq_eq_abs] at h

/-- For `t, ε ≥ 0`, the regularized modulus `√(t² + ε²) - ε` lies between `0` and `t`. -/
theorem sqrt_sq_add_sq_sub_mem_Icc {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε) :
    √(t ^ 2 + ε ^ 2) - ε ∈ Set.Icc 0 t :=
  ⟨sub_nonneg.2 (le_sqrt_of_sq_le (by nlinarith [sq_nonneg t])),
    sub_le_iff_le_add.2 (sqrt_le_iff.2 ⟨by positivity, by nlinarith [mul_nonneg ht hε]⟩)⟩

/-- The modular `√(1 + t²) - 1` is at most quadratic: `√(1 + t²) - 1 ≤ t² / 2`. -/
theorem sqrt_one_add_sq_sub_one_le_sq_div_two (t : ℝ) : √(1 + t ^ 2) - 1 ≤ t ^ 2 / 2 := by
  rw [sub_le_iff_le_add']
  exact sqrt_one_add_le (by linarith [sq_nonneg t])

/-- The defect `1 - 1 / √(1 + t²)` is at most quadratic: `2 (1 - (√(1 + t²))⁻¹) ≤ t²`. -/
theorem two_mul_one_sub_inv_sqrt_one_add_sq_le_sq (t : ℝ) :
    2 * (1 - (√(1 + t ^ 2))⁻¹) ≤ t ^ 2 := by
  have hu := one_le_sqrt_one_add_sq t
  have ht : t ^ 2 = √(1 + t ^ 2) ^ 2 - 1 := by rw [sq_sqrt (by positivity)]; ring
  generalize √(1 + t ^ 2) = u at hu ht ⊢
  -- With `u = √(1 + t²) ≥ 1`, the difference is `(u - 1)² (u + 2) / u ≥ 0`.
  have key : t ^ 2 - 2 * (1 - u⁻¹) = (u - 1) ^ 2 * (u + 2) / u := by
    rw [ht]
    field_simp
    ring
  have : 0 ≤ (u - 1) ^ 2 * (u + 2) / u := by positivity
  linarith

/-- The modular `√(1 + t²) - 1` is locally Lipschitz with a sharp linear modulus:
`|√(1 + a²) - √(1 + b²)| ≤ |a - b| (|a| + |b|) / 2`. -/
theorem abs_sqrt_one_add_sq_sub_sqrt_one_add_sq_le (a b : ℝ) :
    |√(1 + a ^ 2) - √(1 + b ^ 2)| ≤ |a - b| * (|a| + |b|) / 2 := by
  have ha := one_le_sqrt_one_add_sq a
  have hb := one_le_sqrt_one_add_sq b
  rw [le_div_iff₀ zero_lt_two]
  calc |√(1 + a ^ 2) - √(1 + b ^ 2)| * 2
      ≤ |√(1 + a ^ 2) - √(1 + b ^ 2)| * (√(1 + a ^ 2) + √(1 + b ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = |a + b| * |a - b| := by
        rw [abs_sqrt_sub_sqrt_mul_sqrt_add_sqrt _ _ (by positivity) (by positivity),
          add_sub_add_left_eq_sub, sq_sub_sq, abs_mul]
    _ ≤ (|a| + |b|) * |a - b| := mul_le_mul_of_nonneg_right (abs_add_le a b) (abs_nonneg _)
    _ = |a - b| * (|a| + |b|) := mul_comm _ _

/-- For `c ≥ 0`, the function `t ↦ √(c + t²)` is `1`-Lipschitz on the real line:
`|√(c + a²) - √(c + b²)| ≤ |a - b|`. -/
theorem abs_sqrt_add_sq_sub_sqrt_add_sq_le_abs_sub {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    |√(c + a ^ 2) - √(c + b ^ 2)| ≤ |a - b| := by
  rcases hc.eq_or_lt with rfl | hc
  · simpa [sqrt_sq_eq_abs] using abs_abs_sub_abs_le a b
  have hpos : 0 < √(c + a ^ 2) + √(c + b ^ 2) := by positivity
  -- `|a| ≤ √(c + a²)` and `|b| ≤ √(c + b²)`, so the sum of the roots dominates `|a + b|`.
  have hab : |a + b| ≤ √(c + a ^ 2) + √(c + b ^ 2) :=
    (abs_add_le a b).trans (add_le_add (abs_le_sqrt (by linarith)) (abs_le_sqrt (by linarith)))
  refine le_of_mul_le_mul_right ?_ hpos
  -- `|√(c + a²) - √(c + b²)| (√(c + a²) + √(c + b²)) = |a + b| |a - b|`.
  rw [abs_sqrt_sub_sqrt_mul_sqrt_add_sqrt _ _ (by positivity) (by positivity),
    add_sub_add_left_eq_sub, sq_sub_sq, abs_mul]
  exact (mul_le_mul_of_nonneg_right hab (abs_nonneg _)).trans_eq (mul_comm _ _)

/-- For every real `t`, `(1 + t) / 2 ≤ √(1 + t²)`. -/
theorem one_add_div_two_le_sqrt_one_add_sq (t : ℝ) : (1 + t) / 2 ≤ √(1 + t ^ 2) :=
  le_sqrt_of_sq_le (by nlinarith [sq_nonneg (t - 1)])

/-- **A square factor cancels against its absolute value.** For `d ≠ 0` and `0 ≤ c`,
`|d| (√(d² c p))⁻¹ = (√c)⁻¹ (√p)⁻¹`. This is the cancellation of the Jacobian `|d|` of a change
of variables against the square root of an integrand that has acquired the factor `d²`. -/
theorem abs_mul_inv_sqrt_sq_mul_mul {d c : ℝ} (hd : d ≠ 0) (hc : 0 ≤ c) (p : ℝ) :
    |d| * (√(d ^ 2 * c * p))⁻¹ = (√c)⁻¹ * (√p)⁻¹ := by
  rw [sqrt_mul (mul_nonneg (sq_nonneg d) hc), sqrt_sq_mul d c, mul_inv,
    mul_inv, mul_assoc, mul_inv_cancel_left₀ (abs_ne_zero.2 hd)]

/-- The vector `((√2)⁻¹, (√2)⁻¹)` has unit length: `((√2)⁻¹)² + ((√2)⁻¹)² = 1`. -/
theorem inv_sqrt_two_sq_add_inv_sqrt_two_sq : (√2)⁻¹ ^ 2 + (√2)⁻¹ ^ 2 = (1 : ℝ) := by
  rw [inv_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- For every real `q`, the map `r ↦ √(r² + q)` sends `(√(-q), ∞)` onto `(√q, ∞)`. -/
theorem image_sqrt_sq_add_Ioi (q : ℝ) :
    (fun r : ℝ ↦ √(r ^ 2 + q)) '' Set.Ioi √(-q) = Set.Ioi √q := by
  have hpos {r : ℝ} (hr : r ∈ Set.Ioi √(-q)) : 0 < r ^ 2 + q := by
    linarith [(Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt hr)).1 hr]
  ext t
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr0 : 0 < r := (Real.sqrt_nonneg _).trans_lt hr
    exact Real.sqrt_lt_sqrt_iff_of_pos (hpos hr) |>.2 (by linarith [pow_pos hr0 2])
  · intro ht
    have ht0 : 0 < t := (Real.sqrt_nonneg _).trans_lt ht
    have hq : q < t ^ 2 := (Real.sqrt_lt' ht0).1 ht
    refine ⟨√(t ^ 2 - q), Real.sqrt_lt_sqrt_iff_of_pos (sub_pos.2 hq) |>.2
      (by linarith [pow_pos ht0 2]), ?_⟩
    simp only [Real.sq_sqrt (sub_pos.2 hq).le, sub_add_cancel, Real.sqrt_sq ht0.le]

/-- `s ↦ √(s² + x²)` maps `(0, ∞)` onto `(|x|, ∞)`. -/
theorem image_sqrt_sq_add_sq_Ioi (x : ℝ) :
    (fun s : ℝ ↦ √(s ^ 2 + x ^ 2)) '' Set.Ioi 0 = Set.Ioi |x| := by
  have h := image_sqrt_sq_add_Ioi (x ^ 2)
  rwa [sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (sq_nonneg x)), sqrt_sq_eq_abs] at h

/-- For `0 < p`, `t + √(t² + p)` is positive. -/
theorem add_sqrt_sq_add_pos {p : ℝ} (hp : 0 < p) (t : ℝ) : 0 < t + √(t ^ 2 + p) := by
  rcases le_or_gt 0 t with ht | ht; · positivity
  rw [← neg_lt_iff_pos_add']
  nth_rw 1 [← abs_of_nonpos ht.le, ← sqrt_sq_eq_abs, ← add_zero (t ^ 2)]
  gcongr

/-- For `0 < p`, the map `t ↦ t + √(t² + p)` sends `ℝ` onto `(0, ∞)`. -/
theorem image_add_sqrt_sq_add_eq_Ioi {p : ℝ} (hp : 0 < p) :
    (fun t : ℝ ↦ t + √(t ^ 2 + p)) '' Set.univ = Set.Ioi 0 := by
  ext x
  rw [Set.image_univ, Set.mem_range, Set.mem_Ioi]
  refine ⟨fun ⟨t, ht⟩ ↦ ht.symm ▸ add_sqrt_sq_add_pos hp t, fun hx ↦ ?_⟩
  use (x ^ 2 - p) / (2 * x)
  have hradicand : ((x ^ 2 - p) / (2 * x)) ^ 2 + p = ((x ^ 2 + p) / (2 * x)) ^ 2 := by
    field_simp
    ring
  have hsqrt : √(((x ^ 2 - p) / (2 * x)) ^ 2 + p) = (x ^ 2 + p) / (2 * x) := by
    rw [hradicand, sqrt_sq (by positivity)]
  rw [hsqrt]
  field_simp
  ring

/-- For `c > 0`, `y ↦ y (√(y² + c) − y)` is strictly increasing on `ℝ`. -/
theorem strictMono_mul_sqrt_sq_add_sub {c : ℝ} (hc : 0 < c) :
    StrictMono (fun y : ℝ => y * (√(y ^ 2 + c) - y)) := by
  intro y₁ y₂ h12
  have hdiff : ∀ y : ℝ, 0 < √(y ^ 2 + c) - y := fun y => by
    simpa [sub_eq_add_neg, add_comm] using add_sqrt_sq_add_pos hc (-y)
  rcases lt_or_ge y₁ 0 with hy₁ | h0
  · rcases lt_or_ge y₂ 0 with hy₂ | h2
    · -- Both negative: `-y₂ < -y₁` and `√(y₂² + c) - y₂ < √(y₁² + c) - y₁`.
      have hsq : √(y₂ ^ 2 + c) < √(y₁ ^ 2 + c) :=
        sqrt_lt_sqrt (by positivity) (by nlinarith)
      have h1 : -y₂ < -y₁ := by linarith
      have h2 : √(y₂ ^ 2 + c) - y₂ < √(y₁ ^ 2 + c) - y₁ := by linarith
      have hmul := mul_lt_mul'' h1 h2 (by linarith) (hdiff y₂).le
      linarith
    · exact (mul_neg_of_neg_of_pos hy₁ (hdiff y₁)).trans_le (mul_nonneg h2 (hdiff y₂).le)
  have h2 : 0 ≤ y₂ := h0.trans h12.le
  have hs : ∀ y : ℝ, √(y ^ 2 + c) ^ 2 = y ^ 2 + c := fun y => sq_sqrt (by positivity)
  have hp : ∀ y : ℝ, 0 < √(y ^ 2 + c) := fun y => sqrt_pos.mpr (by positivity)
  -- `√(y² + c) − y = c / (√(y² + c) + y)`
  have hrw : ∀ y : ℝ, 0 ≤ y → √(y ^ 2 + c) - y = c / (√(y ^ 2 + c) + y) := by
    intro y hy
    rw [eq_div_iff (by linarith [hp y])]; nlinarith [hs y]
  dsimp only
  rw [hrw y₁ h0, hrw y₂ h2, mul_div_assoc', mul_div_assoc',
    div_lt_div_iff₀ (by linarith [hp y₁]) (by linarith [hp y₂])]
  have hkey : y₁ * √(y₂ ^ 2 + c) < y₂ * √(y₁ ^ 2 + c) := by
    refine lt_of_not_ge fun hcon => ?_
    have hnn : 0 ≤ y₂ * √(y₁ ^ 2 + c) := mul_nonneg h2 (hp _).le
    have := mul_self_le_mul_self hnn hcon
    nlinarith [hs y₁, hs y₂, mul_lt_mul_of_pos_left (mul_self_lt_mul_self h0 h12) hc]
  nlinarith [mul_lt_mul_of_pos_left hkey hc]

/-- The closed sublevel `{x² ≤ a}` of the square, for `0 ≤ a`, is the interval `[-√a, √a]`. -/
theorem setOf_sq_le_eq_Icc {a : ℝ} (ha : 0 ≤ a) : {x : ℝ | x ^ 2 ≤ a} = Set.Icc (-√a) √a := by
  ext x
  simp [sq_le ha]

/-- For `0 ≤ q`, a real number `t` lies in `[-2 √q, 2 √q]` if and only if `t² ≤ 4 q`. -/
theorem abs_le_two_mul_sqrt_iff {t q : ℝ} (hq : 0 ≤ q) : |t| ≤ 2 * √q ↔ t ^ 2 ≤ 4 * q := by
  rw [← sq_le_sq₀ (abs_nonneg t) (by positivity), sq_abs, mul_pow, sq_sqrt hq]
  norm_num

/-- The closed superlevel `{a ≤ x²}` of the square is the union of the two rays
`(-∞, -√a]` and `[√a, ∞)`; for `a ≤ 0` they cover the line, since then `√a = 0`. -/
theorem setOf_le_sq_eq_union (a : ℝ) :
    {x : ℝ | a ≤ x ^ 2} = Set.Iic (-√a) ∪ Set.Ici √a := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici]
  rw [← sqrt_le_sqrt_iff (sq_nonneg x), sqrt_sq_eq_abs, le_abs']

section Limits

open Filter
open scoped Topology

/-- For every `c`, `c √u` tends to `0` as `u → 0`. -/
theorem tendsto_mul_sqrt_nhds_zero (c : ℝ) : Tendsto (fun u => c * √u) (𝓝 0) (𝓝 0) := by
  have h : Continuous fun u => c * √u := by fun_prop
  simpa using h.tendsto 0

/-- For every `c`, `c / √u` tends to `0` as `u → ∞`. -/
theorem tendsto_div_sqrt_atTop (c : ℝ) : Tendsto (fun u => c / √u) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_sqrt_atTop

/-- For `c > 0`, `c √u` tends to `0` through positive values as `u → 0⁺`. -/
theorem tendsto_mul_sqrt_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u => c * √u) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(tendsto_mul_sqrt_nhds_zero c).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact mul_pos hc (sqrt_pos.2 hu)

/-- The square root tends to `0` through positive values as `u → 0⁺`. -/
theorem tendsto_sqrt_nhdsGT_zero : Tendsto (√·) (𝓝[>] 0) (𝓝[>] (0 : ℝ)) := by
  simpa using tendsto_mul_sqrt_nhdsGT_zero one_pos

/-- For `β ≠ −1`, `α / (β y + √(y² + c))` tends to `0` as `y → +∞`. -/
theorem tendsto_div_mul_add_sqrt_sq_add_atTop (α : ℝ) {β : ℝ} (hβ : β ≠ -1) (c : ℝ) :
    Tendsto (fun y => α / (β * y + √(y ^ 2 + c))) atTop (𝓝 0) := by
  -- For `y > 0` the function is `(α / y) / (β + √(1 + c / y²))`.
  have hden : Tendsto (fun y : ℝ => β + √(1 + c / y ^ 2)) atTop (𝓝 (β + 1)) := by
    have : Tendsto (fun y : ℝ => 1 + c / y ^ 2) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
    simpa using tendsto_const_nhds.add this.sqrt
  have h := (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun y : ℝ => α / y) atTop (𝓝 0)).div
    hden fun h => hβ (by linarith)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  simp only [Pi.div_apply, sqrt_sq_add_eq_mul_sqrt hy.ne', abs_of_pos hy, div_div]
  ring

/-- The forward difference of the square root is asymptotic to its derivative:
`√x (√(x + 1) - √x) → 1/2` as `x → ∞`. -/
theorem tendsto_sqrt_mul_sqrt_add_one_sub_sqrt :
    Tendsto (fun x : ℝ => √x * (√(x + 1) - √x)) atTop (𝓝 (1 / 2)) := by
  have hlim : Tendsto (fun x : ℝ => (√(1 + x⁻¹) + 1)⁻¹) atTop (𝓝 (1 / 2)) := by
    have h := ((tendsto_inv_atTop_zero.const_add 1).sqrt.add_const 1).inv₀ (by norm_num)
    norm_num at h
    simpa [one_div] using h
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have ha : 0 < √x := sqrt_pos.2 hx
  have hq : √(1 + x⁻¹) = √(x + 1) / √x := by
    rw [← sqrt_div (by linarith) x]
    congr 1
    field_simp
  rw [hq, div_add_one ha.ne', inv_div, eq_comm, eq_div_iff (by positivity)]
  linear_combination √x * (sq_sqrt (by positivity : 0 ≤ x + 1) - sq_sqrt hx.le)

/-- The forward difference of the square root tends to zero: `√(x + 1) - √x → 0` as `x → ∞`. -/
theorem tendsto_sqrt_add_one_sub_sqrt :
    Tendsto (fun x : ℝ => √(x + 1) - √x) atTop (𝓝 0) := by
  have h := tendsto_sqrt_mul_sqrt_add_one_sub_sqrt.mul
    (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have := (sqrt_pos.2 hx).ne'
  rw [Function.comp_apply]
  field_simp

/-- An eventually nonnegative real function tends to `0` exactly when its square root does. -/
theorem tendsto_sqrt_nhds_zero_iff {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : ∀ᶠ x in l, 0 ≤ f x) :
    Tendsto (fun x ↦ √(f x)) l (𝓝 0) ↔ Tendsto f l (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa using h.sqrt⟩
  refine (by simpa using h.pow 2 : Tendsto (fun x ↦ √(f x) ^ 2) l (𝓝 0)).congr' ?_
  filter_upwards [hf] with x hx using sq_sqrt hx

/-- A real function tends to `0` exactly when its square does. -/
theorem tendsto_sq_nhds_zero_iff {α : Type*} {l : Filter α} {f : α → ℝ} :
    Tendsto (fun x ↦ f x ^ 2) l (𝓝 0) ↔ Tendsto f l (𝓝 0) := by
  rw [← tendsto_sqrt_nhds_zero_iff (.of_forall fun x ↦ sq_nonneg (f x))]
  simp only [sqrt_sq_eq_abs]
  exact (tendsto_zero_iff_abs_tendsto_zero f).symm

end Limits

/-- For nonnegative `a`, `b`, `(√a - √b)² = a + b - 2 √(ab)`. -/
theorem sq_sqrt_sub_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (√a - √b) ^ 2 = a + b - 2 * √(a * b) := by
  rw [sub_sq, sq_sqrt ha, sq_sqrt hb, sqrt_mul ha]
  ring

/-- For `1 < x`, the ratio `(√x + 1) / (√x - 1)` is greater than `1`. For the condition number `x`
of a positive definite matrix, the inverse of this ratio is the factor per step in the Chebyshev
convergence bound for conjugate gradients (`Matrix.IsCGIterate.energyNorm_sub_le`). -/
theorem one_lt_sqrt_add_one_div_sqrt_sub_one {x : ℝ} (hx : 1 < x) :
    1 < (√x + 1) / (√x - 1) := by
  have h : 1 < √x := lt_sqrt_of_sq_lt (by simpa using hx)
  exact (one_lt_div (by linarith)).2 (by linarith)

/-- For `0 ≤ x` with `x ≠ 1`, the expression `x + 1 - 2 √x = (√x - 1)²` is positive. -/
theorem add_one_sub_two_mul_sqrt_pos {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≠ 1) :
    0 < x + 1 - 2 * √x := by
  have hne : √x ≠ 1 := by rwa [ne_eq, sqrt_eq_one]
  have hsq := sq_sqrt_sub_sqrt hx zero_le_one
  rw [mul_one, sqrt_one] at hsq
  rw [← hsq]
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr hne)

/-- For `0 < x` with `x ≠ 1`, the ratio `(x + 1) / (x + 1 - 2 √x)` is greater than `1`. -/
theorem one_lt_add_one_div_add_one_sub_two_mul_sqrt {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    1 < (x + 1) / (x + 1 - 2 * √x) := by
  rw [one_lt_div (add_one_sub_two_mul_sqrt_pos hx.le hx1)]
  have : 0 < √x := sqrt_pos.mpr hx
  linarith

/-- For `0 < a`, `0 ≤ b` and `ρ = (√(b / a) + 1) / (√(b / a) - 1)`, the ratio `(b + a) / (b - a)` is
`(ρ + ρ⁻¹) / 2`. For `a = b` both sides are `0`, by the convention `x / 0 = 0`. -/
theorem add_div_sub_eq_add_inv_div_two {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (b + a) / (b - a) = ((√(b / a) + 1) / (√(b / a) - 1) +
      ((√(b / a) + 1) / (√(b / a) - 1))⁻¹) / 2 := by
  set r := √(b / a) with hr
  have hr₀ : 0 ≤ r := sqrt_nonneg _
  have hb' : b = a * r ^ 2 := by
    rw [hr, sq_sqrt (div_nonneg hb ha.le), mul_div_cancel₀ _ ha.ne']
  rcases eq_or_ne r 1 with h | h
  · simp [hb', h]
  have h₁ : r - 1 ≠ 0 := sub_ne_zero.2 h
  have h₂ : r + 1 ≠ 0 := (add_pos_of_nonneg_of_pos hr₀ one_pos).ne'
  have h₃ : r ^ 2 - 1 ≠ 0 := by
    rw [show r ^ 2 - 1 = (r + 1) * (r - 1) by ring]
    exact mul_ne_zero h₂ h₁
  rw [hb']
  field_simp
  ring

/-- A relative error at most `1 - r⁻²` bounds square roots within the factor `r ≥ 1`.
The reference value need not be assumed nonnegative. -/
theorem sqrt_bounds_of_abs_sub_le {x y r : ℝ} (hr : 1 ≤ r)
    (herror : |x - y| ≤ (1 - r⁻¹ ^ 2) * y) :
    sqrt y / r ≤ sqrt x ∧ sqrt x ≤ r * sqrt y := by
  rcases hr.eq_or_lt with h | hr
  · subst r
    have hxy : x = y := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using herror))
    simp [hxy]
  have hrpos : 0 < r := zero_lt_one.trans hr
  have hri : 0 < r⁻¹ := inv_pos.mpr hrpos
  have hri1 : r⁻¹ < 1 := (inv_lt_one₀ hrpos).mpr hr
  have hd : 0 < 1 - r⁻¹ ^ 2 := by
    nlinarith [(sq_lt_sq₀ hri.le zero_le_one).mpr hri1]
  have hy : 0 ≤ y := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans herror) hd
  have hrinv : r * r⁻¹ = 1 := mul_inv_cancel₀ hrpos.ne'
  have hmargin : 1 - r⁻¹ ^ 2 ≤ r ^ 2 - 1 := by nlinarith [sq_nonneg (r - r⁻¹)]
  have hupper : x ≤ (r * sqrt y) ^ 2 := by
    rw [mul_pow, sq_sqrt hy]
    nlinarith [(abs_le.mp herror).2, mul_le_mul_of_nonneg_right hmargin hy]
  have hlower : (sqrt y / r) ^ 2 ≤ x := by
    rw [div_pow, sq_sqrt hy, div_eq_mul_inv, ← inv_pow]
    nlinarith [(abs_le.mp herror).1]
  exact ⟨le_sqrt_of_sq_le hlower,
    sqrt_le_iff.mpr ⟨mul_nonneg hrpos.le (sqrt_nonneg _), hupper⟩⟩

private theorem sqrt_cubic_remainder_le {c h : ℝ} (hc : 0 ≤ c) :
    h ^ 3 * (4 * c + h) / (8 * c ^ 3) ≤ |h * (2 * c + h)| ^ 3 / c ^ 5 := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  rcases le_total h 0 with hh0 | hh0
  · by_cases hlow : -4 * c ≤ h
    · have hn : h ^ 3 * (4 * c + h) ≤ 0 := by
        exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg h]) (by linarith)
      exact (div_nonpos_of_nonpos_of_nonneg hn (by positivity)).trans (by positivity)
    · let t := -h - 4 * c
      have ht : 0 ≤ t := by dsimp [t]; linarith
      have heq : h = -(4 * c + t) := by dsimp [t]; ring
      have hprod : 0 ≤ h * (2 * c + h) :=
        mul_nonneg_of_nonpos_of_nonpos hh0 (by linarith)
      rw [abs_of_nonneg hprod, div_le_div_iff₀ (by positivity) (by positivity), heq]
      apply sub_nonneg.mp
      ring_nf
      positivity
  · rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    apply sub_nonneg.mp
    ring_nf
    positivity

/-- For any positive `c`, the square root is bounded above by its quadratic expansion at
`c ^ 2` plus the explicit cubic error `|y - c ^ 2| ^ 3 / c ^ 5`. -/
theorem sqrt_le_quadratic_add_cubic {y c : ℝ} (hc : 0 < c) :
    Real.sqrt y ≤ c + (y - c ^ 2) / (2 * c) -
      (y - c ^ 2) ^ 2 / (8 * c ^ 3) + |y - c ^ 2| ^ 3 / c ^ 5 := by
  by_cases hy : 0 ≤ y
  · set δ : ℝ := y - c ^ 2
    set h : ℝ := Real.sqrt y - c with hh
    have hs2 := Real.sq_sqrt hy
    have hδeq : δ = h * (2 * c + h) := by
      dsimp [δ, h]
      nlinarith only [hs2]
    have hid : h - δ / (2 * c) + δ ^ 2 / (8 * c ^ 3) =
        h ^ 3 * (4 * c + h) / (8 * c ^ 3) := by
      rw [hδeq]
      field_simp [hc.ne']
      ring
    have hrem := sqrt_cubic_remainder_le (h := h) hc.le
    rw [← hδeq, ← hid, hh] at hrem
    linarith only [hrem]
  · set u : ℝ := -y
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hyu : y = -u := by dsimp [u]; ring
    rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hy), hyu,
      abs_of_nonpos (by nlinarith [sq_nonneg c])]
    have heq : c + (-u - c ^ 2) / (2 * c) - (-u - c ^ 2) ^ 2 / (8 * c ^ 3) +
        (-(-u - c ^ 2)) ^ 3 / c ^ 5 =
        (11 * c ^ 6 + 18 * c ^ 4 * u + 23 * c ^ 2 * u ^ 2 + 8 * u ^ 3) /
          (8 * c ^ 5) := by field_simp [hc.ne']; ring
    rw [heq]
    positivity

private theorem sqrt_linear_error {d c C r δ a q : ℝ} (hd : 0 < d) (hdc : d ≤ c)
    (he : |δ - a - q / 2| ≤ C * r ^ 3) :
    δ / (2 * c) ≤ a / (2 * c) + q / (4 * c) + (C / d) * r ^ 3 := by
  have hc : 0 < c := hd.trans_le hdc
  have h := div_le_div_of_nonneg_right ((le_abs_self _).trans he)
    (by positivity : 0 ≤ 2 * c)
  have hb : C * r ^ 3 / (2 * c) ≤ (C / d) * r ^ 3 := by
    calc
      C * r ^ 3 / (2 * c) ≤ C * r ^ 3 / d :=
        div_le_div_of_nonneg_left ((abs_nonneg _).trans he) hd (by linarith)
      _ = (C / d) * r ^ 3 := by ring
  have heq : (δ - a - q / 2) / (2 * c) =
      δ / (2 * c) - a / (2 * c) - q / (4 * c) := by field_simp [hc.ne']; ring
  rw [heq] at h
  linarith

private theorem sqrt_square_error {d c D L Q C r δ a q : ℝ}
    (hd : 0 < d) (hdc : d ≤ c) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (ha : |a| ≤ L * r) (hq : |q| ≤ Q * r ^ 2)
    (hδ : |δ| ≤ D * r) (he : |δ - a - q / 2| ≤ C * r ^ 3) :
    -(δ ^ 2 / (8 * c ^ 3)) ≤ -(a ^ 2 / (8 * c ^ 3)) +
      ((Q + C) * (D + L) / d ^ 3) * r ^ 3 := by
  by_cases hr0 : r = 0
  · have ha0 : a = 0 := abs_nonpos_iff.mp (by simpa only [hr0, mul_zero] using ha)
    have hδ0 : δ = 0 := abs_nonpos_iff.mp (by simpa only [hr0, mul_zero] using hδ)
    simp [hr0, ha0, hδ0]
  have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans he) (pow_pos hrpos 3)
  have hc : 0 < c := hd.trans_le hdc
  have hr32 : r ^ 3 ≤ r ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hr1 (sq_nonneg r)]
  have hminus : |δ - a| ≤ (Q + C) * r ^ 2 := by
    calc
      |δ - a| = |(δ - a - q / 2) + q / 2| := by congr 1; ring
      _ ≤ |δ - a - q / 2| + |q / 2| := abs_add_le _ _
      _ ≤ C * r ^ 3 + Q * r ^ 2 / 2 := by
        simpa only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
          add_le_add he (by gcongr)
      _ ≤ (Q + C) * r ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hr32 hC, (abs_nonneg q).trans hq]
  have hplus : |δ + a| ≤ (D + L) * r := by
    calc
      |δ + a| ≤ |δ| + |a| := abs_add_le _ _
      _ ≤ D * r + L * r := add_le_add hδ ha
      _ = (D + L) * r := by ring
  have hsquare : |δ ^ 2 - a ^ 2| ≤ (Q + C) * (D + L) * r ^ 3 := by
    calc
      |δ ^ 2 - a ^ 2| = |δ - a| * |δ + a| := by rw [← abs_mul]; congr 1; ring
      _ ≤ ((Q + C) * r ^ 2) * ((D + L) * r) :=
        mul_le_mul hminus hplus (abs_nonneg _) ((abs_nonneg _).trans hminus)
      _ = (Q + C) * (D + L) * r ^ 3 := by ring
  have hnum : a ^ 2 - δ ^ 2 ≤ (Q + C) * (D + L) * r ^ 3 :=
    (le_abs_self _).trans (by simpa only [abs_sub_comm] using hsquare)
  have hden : d ^ 3 ≤ 8 * c ^ 3 := by
    nlinarith [pow_le_pow_left₀ hd.le hdc 3, pow_nonneg hc.le 3]
  have hfrac := div_le_div₀ ((abs_nonneg _).trans hsquare) hnum
    (by positivity : 0 < d ^ 3) hden
  rw [sub_div] at hfrac
  have heq : (Q + C) * (D + L) * r ^ 3 / d ^ 3 =
      ((Q + C) * (D + L) / d ^ 3) * r ^ 3 := by ring
  rw [heq] at hfrac
  linarith only [hfrac]

private theorem sqrt_expansion_bound {d c D L Q C r y a q : ℝ}
    (hd : 0 < d) (hdc : d ≤ c) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (ha : |a| ≤ L * r) (hq : |q| ≤ Q * r ^ 2)
    (hδ : |y - c ^ 2| ≤ D * r) (he : |y - c ^ 2 - a - q / 2| ≤ C * r ^ 3) :
    Real.sqrt y ≤ c + a / (2 * c) + q / (4 * c) - a ^ 2 / (8 * c ^ 3) +
      (D ^ 3 / d ^ 5 + C / d + (Q + C) * (D + L) / d ^ 3) * r ^ 3 := by
  have hc : 0 < c := hd.trans_le hdc
  by_cases hr0 : r = 0
  · have ha0 : a = 0 := abs_nonpos_iff.mp (by simpa only [hr0, mul_zero] using ha)
    have hq0 : q = 0 := abs_nonpos_iff.mp (by simpa [hr0] using hq)
    have hy : y = c ^ 2 := sub_eq_zero.mp
      (abs_nonpos_iff.mp (by simpa only [hr0, mul_zero] using hδ))
    simp [hr0, ha0, hq0, hy, Real.sqrt_sq hc.le]
  have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hδ) hrpos
  have hsqrt := Real.sqrt_le_quadratic_add_cubic (y := y) hc
  have hcubic : |y - c ^ 2| ^ 3 / c ^ 5 ≤ (D ^ 3 / d ^ 5) * r ^ 3 := by
    calc
      |y - c ^ 2| ^ 3 / c ^ 5 ≤ (D * r) ^ 3 / d ^ 5 := by gcongr
      _ = (D ^ 3 / d ^ 5) * r ^ 3 := by ring
  have hlinear := sqrt_linear_error hd hdc he
  have hnegative := sqrt_square_error hd hdc hr hr1 ha hq hδ he
  linarith

/-- Uniform bounds for the linear and quadratic coefficients give a common cubic error for a
one-sided square-root expansion. The expansion scale is at least the positive number `d`, and
the displacement size `r` is at most one. -/
theorem exists_forall_sqrt_le_quadratic_add_cubic (d L₀ Q₀ C₀ : ℝ) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c y a q r : ℝ, d ≤ c → 0 ≤ r → r ≤ 1 →
      |a| ≤ L₀ * r → |q| ≤ Q₀ * r ^ 2 →
      y ≤ c ^ 2 + a + q / 2 + C₀ * r ^ 3 →
      Real.sqrt y ≤ c + a / (2 * c) + q / (4 * c) - a ^ 2 / (8 * c ^ 3) + C * r ^ 3 := by
  let L := max L₀ 0
  let Q := max Q₀ 0
  let B := max C₀ 0
  let D := L + Q + B + 1
  have hL : 0 ≤ L := le_max_right _ _
  have hQ : 0 ≤ Q := le_max_right _ _
  have hB : 0 ≤ B := le_max_right _ _
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D ^ 3 / d ^ 5 + B / d + (Q + B) * (D + L) / d ^ 3,
    add_nonneg (add_nonneg (div_nonneg (pow_nonneg hD.le 3) (pow_nonneg hd.le 5))
      (div_nonneg hB hd.le))
      (div_nonneg (mul_nonneg (add_nonneg hQ hB) (add_nonneg hD.le hL))
        (pow_nonneg hd.le 3)), ?_⟩
  intro c y a q r hdc hr hr1 ha hq hy
  have ha' : |a| ≤ L * r := ha.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr)
  have hq' : |q| ≤ Q * r ^ 2 :=
    hq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  let z := c ^ 2 + a + q / 2 + B * r ^ 3
  have hyz : y ≤ z := hy.trans (by dsimp [z]; gcongr; exact le_max_left _ _)
  have he : |z - c ^ 2 - a - q / 2| ≤ B * r ^ 3 := by
    -- Expand the local majorant to identify its remainder before removing the absolute value.
    rw [show z - c ^ 2 - a - q / 2 = B * r ^ 3 by dsimp [z]; ring,
      abs_of_nonneg (by positivity)]
  have hr2 : r ^ 2 ≤ r := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr1)]
  have hr3 : r ^ 3 ≤ r := by nlinarith [mul_le_mul_of_nonneg_left hr1 (sq_nonneg r)]
  have hδ : |z - c ^ 2| ≤ D * r := by
    calc
      |z - c ^ 2| = |(z - c ^ 2 - a - q / 2) + a + q / 2| := by congr 1; ring
      _ ≤ |z - c ^ 2 - a - q / 2| + |a| + |q / 2| :=
        (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ B * r ^ 3 + L * r + Q * r ^ 2 / 2 := by
        simpa only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
          add_le_add (add_le_add he ha') (by gcongr)
      _ ≤ D * r := by
        dsimp [D]
        nlinarith [mul_le_mul_of_nonneg_left hr2 hQ, mul_le_mul_of_nonneg_left hr3 hB]
  exact (Real.sqrt_le_sqrt hyz).trans
    (sqrt_expansion_bound hd hdc hr hr1 ha' hq' hδ he)

/-- For every real `x`, the natural square root of `⌊x⌋₊` is at most `√x`. For `x < 0` both
sides are zero. This extends Mathlib's `Real.nat_sqrt_le_real_sqrt` from natural to real `x`. -/
theorem nat_sqrt_floor_le_real_sqrt (x : ℝ) : ((⌊x⌋₊.sqrt : ℕ) : ℝ) ≤ √x := by
  rcases le_or_gt 0 x with hx | hx
  · exact nat_sqrt_le_real_sqrt.trans (sqrt_le_sqrt (Nat.floor_le hx))
  · simp [Nat.floor_of_nonpos hx.le, sqrt_eq_zero_of_nonpos hx.le]

/-- For every real `x`, `√x` is less than the natural square root of `⌊x⌋₊` plus one. This
extends Mathlib's `Real.real_sqrt_lt_nat_sqrt_succ` from natural to real `x`. -/
theorem real_sqrt_lt_nat_sqrt_floor_add_one (x : ℝ) : √x < (⌊x⌋₊.sqrt : ℕ) + 1 := by
  rw [sqrt_lt' (by positivity)]
  have h : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ ((⌊x⌋₊.sqrt + 1) ^ 2 : ℕ) :=
    Nat.cast_le.2 (Nat.add_one_le_iff.2 (Nat.sqrt_lt'.1 (Nat.lt_add_one _)))
  push_cast at h
  linarith [Nat.lt_floor_add_one x]

/-- For every real `x`, the floor of `√x` is the natural square root of `⌊x⌋₊`. This extends
Mathlib's `Real.nat_floor_real_sqrt_eq_nat_sqrt` from natural to real `x`. -/
@[simp]
theorem nat_floor_real_sqrt_eq_nat_sqrt_floor (x : ℝ) : ⌊√x⌋₊ = ⌊x⌋₊.sqrt :=
  (Nat.floor_eq_iff (sqrt_nonneg x)).2
    ⟨nat_sqrt_floor_le_real_sqrt x, real_sqrt_lt_nat_sqrt_floor_add_one x⟩

/-- For every real `x` and `T = Nat.sqrt ⌊x⌋₊`, `T + x / (T + 1/2) ≤ 2√x + 5/3`. This is the
final numeric step of square-root error bounds that pay `T` for `T` rounding errors and
`x / (T + 1/2)` for the tail of `∑ 1 / n²` beyond `T`. For `x < 0` the left side is `2x < 0`. -/
theorem nat_sqrt_floor_add_div_le_two_mul_sqrt_add (x : ℝ) :
    (⌊x⌋₊.sqrt : ℝ) + x / ((⌊x⌋₊.sqrt : ℝ) + 1 / 2) ≤ 2 * √x + 5 / 3 := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [Nat.floor_of_nonpos hx.le, Nat.sqrt_zero, Nat.cast_zero, zero_add, zero_add]
    have : x / (1 / 2) = 2 * x := by ring
    linarith [sqrt_nonneg x]
  set T := ⌊x⌋₊.sqrt
  have hTle : (T : ℝ) ≤ √x := nat_sqrt_floor_le_real_sqrt x
  have hTlt : √x < T + 1 := real_sqrt_lt_nat_sqrt_floor_add_one x
  have hxlt : x < ((T : ℝ) + 1) ^ 2 := by
    rw [← sq_sqrt hx]
    gcongr
  have hsx := sq_sqrt hx
  rcases Nat.eq_zero_or_pos T with hT | hT
  · -- For `x < 1` the bound is `2x ≤ 2√x`.
    rw [hT, Nat.cast_zero, zero_add, zero_add]
    rw [hT, Nat.cast_zero, zero_add] at hTlt
    nlinarith [sqrt_nonneg x]
  · have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have hxT : x / ((T : ℝ) + 1 / 2) ≤ T + 5 / 3 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith

/-- The integer part of `√2` is `1`. -/
@[simp]
theorem floor_sqrt_two : ⌊√2⌋ = 1 := by
  simpa using floor_real_sqrt_eq_nat_sqrt (a := 2)

/-- The fractional part of `√2` is `√2 - 1`. -/
@[simp]
theorem fract_sqrt_two : Int.fract √2 = √2 - 1 := by
  rw [← Int.self_sub_floor, floor_sqrt_two, Int.cast_one]

/-- The positive square root of a positive real number, as a unit. -/
noncomputable def sqrtUnit {Q : ℝ} (hQ : 0 < Q) : ℝˣ :=
  Units.mk0 (Real.sqrt Q) (Real.sqrt_pos.mpr hQ).ne'

/-- The underlying real number of the square-root unit. -/
@[simp]
theorem val_sqrtUnit {Q : ℝ} (hQ : 0 < Q) : (sqrtUnit hQ : ℝ) = Real.sqrt Q := by simp [sqrtUnit]

/-- The square-root unit has positive underlying real value. -/
theorem sqrtUnit_pos {Q : ℝ} (hQ : 0 < Q) : 0 < (sqrtUnit hQ : ℝ) :=
  Real.sqrt_pos.mpr hQ

/-- Squaring the square-root unit recovers the original real number. -/
theorem sq_sqrtUnit {Q : ℝ} (hQ : 0 < Q) : (sqrtUnit hQ : ℝ) ^ 2 = Q :=
  Real.sq_sqrt hQ.le

/-- The positive square root of the square of a positive real unit is that unit. -/
@[simp]
theorem sqrtUnit_sq {q : ℝˣ} (hq : 0 < (q : ℝ)) :
    sqrtUnit (sq_pos_of_pos hq) = q :=
  Units.ext ((val_sqrtUnit _).trans (Real.sqrt_sq hq.le))

/-- For a nonzero weight, the weighted modulus of two numbers is positive if their unweighted
modulus is. -/
theorem sqrt_weighted_pos {a p q : ℝ} (ha : a ≠ 0) (h : 0 < √(p ^ 2 + q ^ 2)) :
    0 < √(a ^ 2 * p ^ 2 + q ^ 2 / a ^ 2) := by
  refine Real.sqrt_pos.mpr ?_
  rcases eq_or_ne p 0 with rfl | hp
  · have hq : 0 < q ^ 2 := by simpa using h
    positivity
  · positivity

/-- Each of two numbers is at most their weighted modulus, up to the weight. -/
theorem abs_le_sqrt_weighted {a : ℝ} (ha : 0 < a) (p q : ℝ) :
    |p| ≤ √(a ^ 2 * p ^ 2 + q ^ 2 / a ^ 2) / a ∧ |q| ≤ a * √(a ^ 2 * p ^ 2 + q ^ 2 / a ^ 2) := by
  constructor
  · rw [le_div_iff₀' ha]
    have h : (a * p) ^ 2 ≤ a ^ 2 * p ^ 2 + q ^ 2 / a ^ 2 := by
      rw [mul_pow]
      exact le_add_of_nonneg_right (by positivity)
    simpa only [abs_mul, abs_of_pos ha] using Real.abs_le_sqrt h
  · rw [← div_le_iff₀' ha]
    have h : (q / a) ^ 2 ≤ a ^ 2 * p ^ 2 + q ^ 2 / a ^ 2 := by
      rw [div_pow]
      exact le_add_of_nonneg_left (by positivity)
    simpa only [abs_div, abs_of_pos ha] using Real.abs_le_sqrt h

end Real

namespace ENNReal

/-- `ENNReal.ofReal (√t) ^ 2 = ENNReal.ofReal t` for every real `t`: for `t < 0` both sides
vanish. -/
theorem ofReal_sqrt_sq (t : ℝ) : ENNReal.ofReal √t ^ 2 = ENNReal.ofReal t := by
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg t), Real.sq_sqrt']
  rcases le_total 0 t with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]

end ENNReal

namespace TauCeti

open Real in
/-- A square-root bound is equivalent to all its quadratic upper bounds, including when
the nonnegative coefficient `v` vanishes. -/
theorem le_sqrt_two_mul_iff_forall_mul_le {d v D : ℝ} (hD : 0 ≤ D) (hv : 0 ≤ v) :
    d ≤ √(2 * v * D) ↔ ∀ t : ℝ, 0 ≤ t → t * d ≤ D + v * t ^ 2 / 2 := by
  constructor
  · intro hd t ht
    have hs : √(2 * v * D) ^ 2 = 2 * v * D := sq_sqrt (by positivity)
    refine (mul_le_mul_of_nonneg_left hd ht).trans ?_
    rcases hv.eq_or_lt with rfl | hv0
    · simp [hD]
    · nlinarith [sq_nonneg (v * t - √(2 * v * D))]
  · intro ht
    rcases le_or_gt d 0 with hd | hd
    · exact hd.trans (sqrt_nonneg _)
    rcases hv.eq_or_lt with rfl | hv0
    · have h := ht ((D + 1) / d) (by positivity)
      rw [div_mul_cancel₀ _ hd.ne'] at h
      linarith
    · have h := ht (d / v) (by positivity)
      have hsq : d ^ 2 ≤ 2 * v * D := by
        have h' : d ^ 2 / (2 * v) ≤ D := by
          have hmul : d / v * d - v * (d / v) ^ 2 / 2 = d ^ 2 / (2 * v) := by
            field_simp
            ring
          linarith
        linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 2 * v)).1 h']
      exact le_sqrt_of_sq_le hsq

open Filter in
/-- The square roots of the natural numbers tend to infinity. -/
theorem tendsto_sqrt_natCast_atTop : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

open Filter in
/-- The square roots of the successive natural numbers `n + 1` tend to infinity. -/
theorem tendsto_sqrt_natCast_add_one_atTop :
    Tendsto (fun n : ℕ ↦ √((n + 1 : ℕ) : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

open Filter Topology in
/-- The square root of the reciprocal of a natural number tends to zero as `n → ∞`. -/
theorem tendsto_sqrt_one_div_natCast :
    Tendsto (fun n : ℕ ↦ √(1 / (n : ℝ))) atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt

end TauCeti

/-- The strict action cutoff at three for weights one and the square root of two. -/
theorem Nat.cast_add_mul_sqrt_two_lt_three_iff (m n : ℕ) :
    (m : ℝ) + n * √2 < 3 ↔ m + n ≤ 2 := by
  have h := Real.one_lt_sqrt_two.le
  have ht : ∀ i j : ℕ, i • (1 : ℝ) + j • √2 < 3 ↔ i + j ≤ 2 := by
    apply (TauCeti.nsmul_add_nsmul_lt_iff_triangle _ _ _ _).mpr
    rw [max_eq_right h, min_eq_left h]
    norm_num [nsmul_eq_mul]
    exact (lt_div_iff₀' (by norm_num)).mp Real.sqrt_two_lt_three_halves
  simpa [nsmul_eq_mul] using ht m n
