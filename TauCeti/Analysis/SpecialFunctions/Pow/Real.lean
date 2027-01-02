/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Order.Monotone.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Basic.Real.ConjExponents

/-!
# Real powers

A finite weighted sum of real powers is positive when the weights are nonnegative with
positive total mass and the entries at positive weights are positive. Entries at zero weights
are unrestricted.

The inverse square root is the real power with exponent `-1/2`: `(√x)⁻¹ = x ^ (-1 / 2)`. Like
Mathlib's `Real.sqrt_eq_rpow`, this holds for every real `x`. For `x < 0` both sides vanish: the
square root is `0`, and `x ^ y = exp (log x * y) * cos (y * π)` has the factor `cos (-π / 2) = 0`.
This is the form in which a kernel `1 / √d` is compared with the singular powers `|x - c| ^ (-1/2)`.
For `0 ≤ t`, its natural powers are `(√t)⁻¹ ^ n = t ^ (-n/2)`, the factor of a parabolic scaling,
and likewise its real powers are `(√t)⁻¹ ^ x = t ^ (-x/2)`.
Splitting `1 - x² = (1 - x) (1 + x)` gives `(1 - x) (1 - x²)^(-1/2) = √(1 - x) / √(1 + x)`,
again for every real `x`.

Eventually along a filter on which `x` is positive, the power `x ^ q` is `exp (q * log x)`. This is
the form in which power weights `x ^ q` are compared with exponential tilting weights.
In particular the two-ended power weight is a hyperbolic cosine of the logarithm:
`x ^ p + x ^ (-p) = 2 cosh (p log x)` for `0 < x`, that is, `e^{py} + e^{-py} = 2 cosh (p y)` at
`x = e^y`.

The square root of a natural power of a nonnegative real is the real power with half the exponent:
`√(x ^ n) = x ^ (n / 2)`. This is the form in which a determinant `det (c • G) = c ^ n det G` of
an `n × n` matrix contributes to a volume density `√(det G)`.

In particular `x ^ (3 / 2) = x * √x`.

A real power of a nonnegative base can also be written as a power of its square:
`(x ^ 2) ^ (s / 2) = x ^ s`, and as the square of a power: `(x ^ (s / 2)) ^ 2 = x ^ s`.

For `i < d`, comparing the `(d - i)`-th root `x ^ (1 / (d - i))` with `y` is comparing `x` with
the natural power `y ^ (d - i)`, the form in which spectral values of polynomials are bounded.
For `0 ≤ X`, a lower bound `X ^ (1 / J) ≤ x` by a root gives `X ^ (s / J) ≤ x ^ s` for every
`s ≥ 0`.

For every natural `n` and nonnegative `x`, the `n`-th power of `x ^ (1 - 1/n)` is `x ^ (n - 1)`,
the form in which the volume factor `V ^ (1 - 1/n)` of an isoperimetric inequality is raised to
the `n`-th power.
For `n ≠ 0` and any real `x`, a bound `n * x ^ (1 / n) ≤ t` on an `n`-th root gives
`x ≤ (t / n) ^ n`, the power form of an arithmetic-geometric mean inequality.
Conversely, for `0 < b`, `0 ≤ a` and `n ≠ 0`, a bound
`b ^ (n choose 2) m ^ n ≤ a ^ (n choose 2) D` gives `m ≤ (a / b) ^ ((n - 1) / 2) D ^ (1 / n)`, the
root form of Hermite's inequality for the minimum of a form.

Rescaling a power law: if `X ≤ N` and `C = C₀ N / R ^ α / 2`, then `C₀ (r / R) ^ α X ≤ 2 (C r ^ α)`
for `r ≥ 0`, `R ≥ 0` and `C₀ ≥ 0`.

A natural power `b ^ n` with `1 ≤ b` and `n ≤ δ r` is at most `(b ^ δ) ^ r`, which turns a degree
bound with a real factor `δ` into a bound by an `r`-th power.

For a nonnegative base `a`, the real powers `(a ^ (n + 1)) ^ B` and `(a ^ n) ^ C` multiply to
`a ^ B * (a ^ (B + C)) ^ n`, a geometric term in `n`. This is how dyadic annuli are summed against
a geometric series.
For `1 ≤ b`, moving the exponent of `b ^ (s y)` to `s x` with `|x - y| ≤ L` costs at most the
factor `b ^ (|s| L)`. This compares dyadic weights `2 ^ (s j)` and `2 ^ (s k)` at nearby indices.
Weights are also compared across a decay `b ^ (-(N |j - k|))` away from the diagonal `j = k`, which
is how matrices of norms indexed by dyadic scales are estimated.
For `1 ≤ b`, `s ≤ 0` and `y ≤ x`, `b ^ (s x) b ^ (-s y) = b ^ (s (x - y)) ≤ 1`: a weight of
nonpositive regularity at a larger index absorbs the inverse weight at a smaller one.
For `0 < b` the weights cancel exactly: `b ^ (-s x) b ^ (s x) = 1`.

For every real `t`, `s (t ^ (s - 2) t ^ 2) = s t ^ s`, the identity that collects the powers of
the norm in the second derivative of `‖x‖ ^ s`.
For `0 < x`, exponents add along a chain, `x ^ (b - a) x ^ (c - b) = x ^ (c - a)`, and a natural
power `x ^ (n - j)` with `j ≤ n` enters such a chain as the real power `x ^ ((n : ℝ) - j)`. This
is the bookkeeping of the diameter powers `h ^ (j - n/p)` in scaled Sobolev estimates.
For `x ≠ 0` and natural numbers `a ≤ b`, `(x ^ a / x ^ b) ^ M = x ^ (-(M |b - a|))`, the form of the
off-diagonal decay `2 ^ (-M |j - k|)` between dyadic indices `j` and `k`.

The geometric weight `(b ^ (-s)) ^ d` cancels the excess of the dyadic weight `b ^ (s (d + k))`
over `b ^ (s k)`, which is how the pieces of higher index are summed against a geometric series.
For `0 ≤ x`, the real powers `((x ^ n)⁻¹) ^ r = (x ^ (-r)) ^ n` of the dyadic weights `2^{-n}`
are likewise geometric in `n`.

If `0 ≤ x`, `x ≤ R` and `x⁻¹ ≤ R`, then `x ^ a ≤ R ^ |a|` for every real `a`. This bounds
powers of a level confined to an interval bounded away from zero. At `x = 0`, where `0⁻¹ = 0`,
the hypotheses reduce to `0 ≤ R`.

A power `x ^ y` of a nonnegative real with exponent `0 ≤ y ≤ 1` is at most `1 + x`, which bounds
the fractional powers `T ^ (α / 2)` and `√T` of a time horizon uniformly by `1 + T`.

A positive power `x ↦ x ^ a` maps the open unit interval onto itself, with inverse `y ↦ y ^ a⁻¹`.
This is the image needed when a change of variables `y = x ^ a` is performed on `(0, 1)`.

A real number whose natural powers grow at most polynomially, `r ^ n ≤ C * (1 + n) ^ s` for all
`n`, is at most `1`. This is how a spectral radius bound is read off from polynomially growing
norms, as for the monomials of a weighted Sobolev algebra.
Likewise, if `n ^ b ≤ C * n ^ a` for every natural number `n`, then `b ≤ a`; this is how a
power-law exponent is read off from testing an inequality on `n` copies of one vector.
If `c ^ e` is bounded for all `c > 0`, then `e = 0`; this is how a scaling argument pins an
exponent.

On `(0, ∞)` every real power `u ↦ u ^ t` is quasiconvex, being monotone for `t ≥ 0` and antitone
for `t ≤ 0`.
On the whole real line, the positive part raised to a power, `t ↦ (max t 0) ^ q`, is monotone for
`0 ≤ q` and convex for `1 ≤ q`.

A two-sided real exponential with positive decay rate is little-o of every real power of
`|x|` outside compact subsets of the real line.

On a seminormed group, the truncated cusp `x ↦ min (‖x‖ ^ a) 1` is bounded by `1`.
On a normed group and for `x ≠ 0`, the truncated power `y ↦ max ‖x‖ ‖y‖ ^ p` is positive and
continuous.

A positive real raised to a `finsum` of exponents is the `finprod` of the powers:
`a ^ (∑ᶠ i, f i) = ∏ᶠ i, a ^ f i`, the `finsum` form of `Real.rpow_sum_of_pos` (with both sides
equal to `1` when `f` has infinite support).
Likewise a real power of a `finprod` of nonnegative reals is the `finprod` of the powers:
`(∏ᶠ i, f i) ^ r = ∏ᶠ i, f i ^ r`.

An exponential upper bound on a nonnegative base passes to its nonnegative real powers: if
`0 ≤ A ≤ e^{-t}` and `0 ≤ c`, then `A ^ c ≤ e^{-c t}`. This is how a bound `|q| ≤ e^{-t}` on a
nome is turned into bounds on the fractional powers `|q| ^ c` in a product estimate.

For every real `p`, `(1 - 1/p) ^ (-p) = (p / (p - 1)) ^ p`, the two forms of the constant in Hardy's
inequality.

A nonnegative factor splits off a real power of any real number, including a negative one:
`(a t) ^ z = a ^ z t ^ z` for `0 ≤ a`. For `t < 0` both sides carry the factor `cos (z π)`. This is
the form in which a positive rescaling is pulled out of a power without a sign hypothesis.

A common nonnegative factor comes out of a product of two real powers whose exponents sum to `1`:
`(t x) ^ a (t y) ^ b = t x ^ a y ^ b` for `0 ≤ t` and `a + b = 1`, with no condition on the signs
of `x`, `y`, `a` and `b`. For nonnegative bases and weights this is the homogeneity of the
two-point weighted geometric mean, and it is how a common factor is pulled out of the bound
`A ^ (1 - θ) B ^ θ` produced by an interpolation argument.
The powers `N ^ β₀` and `N ^ β₁` of a nonnegative base in such a bound recombine as
`(N ^ β₀) ^ a (N ^ β₁) ^ b = N ^ (β₀ a + β₁ b)` when that exponent is nonzero, typically `N` itself
when the boundary exponents interpolate to `1`.

A bound `s ^ p u ≤ M` with `s, u ≥ 0` splits as `s ^ (p θ) u ≤ M ^ θ u ^ (1 - θ)` for every
`θ ≥ 0`. This trades part of a power of a cutoff for a power of its maximum.

For nonnegative `a`, `C`, `I` and `q > 0`, a bound `a ≤ C * I ^ (1 / q)` is equivalent to its
`q`-th power `a ^ q ≤ C ^ q * I`. This is how a domination estimate by an `L^q` norm is compared
with the corresponding integral of `q`-th powers.

## Main results

* `ENNReal.toReal_rpow_inv_toReal_pos`: positivity of `r ^ (1 / r)` for every `r : ℝ≥0∞`,
  including the conventions `0 ^ (1 / 0) = 1` and `∞ ^ (1 / ∞) = 1`.

* `Real.sum_mul_rpow_nonneg` and `Real.sum_mul_rpow_pos`: nonnegativity and positivity of
  finite weighted real-power sums on positive-weight support.
* `Real.prod_rpow_le_rpow_sum`: for `0 ≤ p` and exponents of either sign,
  `∏ j ∈ s, p ^ r j ≤ p ^ ∑ j ∈ s, r j`, the finite form of `Real.le_rpow_add`; for `0 < p` it is
  the equality `Real.rpow_sum_of_pos`. Adapted from Tau Ceti PR #49183 by sqrt-of-2.

* `Real.rpow_neg_mul_inv_pow`: `t ^ (-s) * (t ^ d)⁻¹ = t ^ (-(d + s))` for `t ≠ 0` and natural `d`.
* `Real.inv_sqrt_eq_rpow`: `(√x)⁻¹ = x ^ (-1 / 2)` for every real `x`.
* `Real.inv_sqrt_pow_eq_rpow`: `(√t)⁻¹ ^ n = t ^ (-n/2)` for `0 ≤ t`.
* `Real.inv_sqrt_rpow_eq_rpow`: `(√t)⁻¹ ^ x = t ^ (-x/2)` for `0 ≤ t` and real `x`.
* `Real.one_sub_mul_one_sub_sq_rpow_neg_one_div_two`:
  `(1 - x) (1 - x²)^(-1/2) = √(1 - x) / √(1 + x)` for every real `x`.
* `Real.rpow_eventuallyEq_exp_mul_log`: `x ^ q = exp (q * log x)` eventually along a filter on
  which `x` is eventually positive.
* `Real.rpow_add_rpow_neg_eq_two_mul_cosh` and `Real.exp_rpow_add_exp_rpow_neg`:
  `x ^ p + x ^ (-p) = 2 cosh (p log x)` for `0 < x`, and `exp y ^ p + exp y ^ (-p) = 2 cosh (p y)`.
* `Real.sqrt_pow_eq_rpow`: `√(x ^ n) = x ^ (n / 2)` for `0 ≤ x`.
* `Real.pow_sqrt_eq_rpow`: `√x ^ n = x ^ (n / 2)` for `0 ≤ x`.
* `Real.sq_rpow_div_two`: `(x ^ 2) ^ (s / 2) = x ^ s` for `0 ≤ x`.
* `Real.abs_pow_rpow_div_natCast`: `|x ^ n| ^ (s / n) = |x| ^ s` for every real `x` and `n ≠ 0`.
* `Real.rpow_div_two_sq`: `(x ^ (s / 2)) ^ 2 = x ^ s` for `0 ≤ x`.
* `Real.sqrt_rpow_sq`: `(√x ^ y) ^ 2 = x ^ y` for `0 ≤ x`.
* `Real.rpow_one_div_natCast_sub_le_iff`: `x ^ (1 / (d - i)) ≤ y ↔ x ≤ y ^ (d - i)` for `i < d`
  and nonnegative `x`, `y`.
* `Real.rpow_div_le_rpow_of_rpow_one_div_le`: `X ^ (1 / J) ≤ x → X ^ (s / J) ≤ x ^ s` for
  `0 ≤ X` and `0 ≤ s`.
* `Real.rpow_one_sub_inv_natCast_pow`: `(x ^ (1 - 1/n)) ^ n = x ^ (n - 1)` for `0 ≤ x` and
  every natural `n`.
* `Real.rpow_nonneg_of_abs_le_half`: `0 ≤ x ^ y` for every real `x` when `|y| ≤ 1 / 2`.
* `Real.rpow_inv_natCast_nonneg`: `0 ≤ x ^ (1 / n)` for every real `x` and natural `n ≠ 1`.
* `Real.le_div_pow_of_mul_rpow_inv_le`: `n * x ^ (1 / n) ≤ t → x ≤ (t / n) ^ n` for every real `x`
  and `n ≠ 0`.
* `Real.le_div_rpow_mul_rpow_of_pow_choose_two_mul_pow_le`:
  `b ^ (n choose 2) m ^ n ≤ a ^ (n choose 2) D → m ≤ (a / b) ^ ((n - 1) / 2) D ^ (1 / n)` for
  `0 < b`, `0 ≤ a` and `n ≠ 0`.
* `Real.pow_le_rpow_pow_of_le_mul`: `b ^ n ≤ (b ^ δ) ^ r` when `1 ≤ b` and `n ≤ δ r`.
* `Real.pow_succ_rpow_mul_pow_rpow`: `(a ^ (n + 1)) ^ B * (a ^ n) ^ C = a ^ B * (a ^ (B + C)) ^ n`
  for `0 ≤ a`.
* `Real.rpow_mul_le_rpow_abs_mul_mul_rpow_mul`: `b ^ (s x) ≤ b ^ (|s| L) b ^ (s y)` when `1 ≤ b`
  and `|x - y| ≤ L`.
* `Real.rpow_mul_rpow_mul_le`: a bound `b ^ (s k) x ≤ K b ^ (-(N |j - k|)) y` gives
  `b ^ (t j) b ^ ((s - t) k) x ≤ K b ^ ((|t| - N) |j - k|) |y|` when `1 ≤ b`.
* `Real.rpow_mul_le_of_add_le_imp_eq_zero`: a number `x ≤ K y` attached to indices `j`, `k` and
  vanishing for `|j - k| ≥ L` decays like `b ^ (-(N |j - k|))` for every `N ≥ 0` when `1 ≤ b`.
* `Real.le_mul_max_pow_mul_rpow_neg_mul_abs_sub`: decay like `b ^ (-(M |k - j|))` from a bound
  improving like `(D b ^ (k - j)) ^ M` for `k < j` and vanishing for `k ≥ j + L`.
* `Real.rpow_mul_mul_rpow_neg_mul_le_one`: `b ^ (s x) b ^ (-s y) ≤ 1` when `1 ≤ b`, `s ≤ 0` and
  `y ≤ x`.
* `Real.pow_div_pow_pow_eq_rpow_of_le`: `(x ^ a / x ^ b) ^ M = x ^ (-(M |b - a|))` for `x ≠ 0`
  and `a ≤ b`.
* `Real.rpow_mul_natCast_le_of_mem_Ico`, `Real.rpow_mul_natCast_le_of_mem_Ico'`:
  `b ^ (s k) ≤ b ^ (|s| L) b ^ (s j)` and `b ^ (s j) ≤ b ^ (|s| L) b ^ (s k)` when `1 ≤ b` and
  the natural number `k` lies in the window `j - L ≤ k < j + L`.
* `Real.rpow_neg_pow_mul_rpow_mul_natCast_add`: `(b ^ (-s)) ^ d b ^ (s (d + k)) = b ^ (s k)` for
  `0 < b` and natural numbers `d`, `k`.
* `Real.inv_pow_rpow`: `((x ^ n)⁻¹) ^ r = (x ^ (-r)) ^ n` for `0 ≤ x`.
* `Real.le_mul_rpow_neg_pow_of_rpow_mul_le`: `x ≤ K (b ^ (-s)) ^ j` when `b ^ (s j) x ≤ K` and
  `0 < b`.
* `Real.rpow_le_rpow_abs`: `x ^ a ≤ R ^ |a|` for `0 ≤ x`, `x ≤ R` and `x⁻¹ ≤ R`.
* `Real.rpow_le_rpow_abs_mul_rpow`: `a ^ p ≤ L ^ |p| b ^ p` for nonnegative `a`, `b` with
  `a ≤ L b` and `b ≤ L a`, and every real `p`.
* `Real.rpow_le_one_add`: `x ^ y ≤ 1 + x` for `0 ≤ x` and `0 ≤ y ≤ 1`.
* `Real.image_rpow_Ioo_zero_one`: a positive power maps the open unit interval onto itself.
* `Real.tendsto_pow_div_mul_sub_pow_atTop`: `D ^ n / (n ω (D ^ n - ρ ^ n)) → (n ω)⁻¹` as `D → ∞`.
* `Real.le_one_of_forall_pow_le_mul_rpow`: `r ≤ 1` when `r ^ n ≤ C * (1 + n) ^ s` for all `n`.
* `Real.le_of_forall_natCast_rpow_le_mul_rpow`: `b ≤ a` when `n ^ b ≤ C * n ^ a` for all `n`.
* `Real.eq_zero_of_forall_rpow_le`: `e = 0` when `c ^ e ≤ K` for all `c > 0`.
* `Real.eq_zero_of_forall_zpow_rpow_le`: `e = 0` when `(b ^ k) ^ e ≤ K` for all `k ∈ ℤ` and some
  `b > 1`.
* `Real.rpow_sub_le_div_of_ofReal_rpow_mul_le`: `x ^ (a - b) ≤ C B / Φ` in `ℝ` from
  `x ^ a Φ ≤ C (x ^ b B)` in `ℝ≥0∞`, for `x > 0`, `Φ ≠ 0` and `B < ∞`.
* `TauCeti.exp_neg_mul_abs_isLittleO_abs_rpow_cocompact`: a positive-rate exponential beats every
  real power at both ends of the real line.
* `Real.rpow_le_exp_neg_mul`: `A ^ c ≤ e^{-c t}` when `0 ≤ A ≤ e^{-t}` and `0 ≤ c`.
* `Real.one_add_rpow_le_exp`: `(1 + r) ^ k ≤ e^{max k 0 · r}` for `0 ≤ r`.
* `Real.rpow_eq_rpow_sub_one_mul`: `t ^ s = t ^ (s - 1) t` for every real `t` and `s ≠ 0`.
* `Real.rpow_one_sub_eq_inv_rpow_sub_one`: `t ^ (1 - s) = (t ^ (s - 1))⁻¹` for `0 ≤ t`.
* `Real.mul_rpow_of_nonneg_left`: `(a t) ^ z = a ^ z t ^ z` for `0 ≤ a` and every real `t`.
* `Real.div_rpow_of_nonneg_right`: `(r / c) ^ a = r ^ a / c ^ a` for `0 ≤ c` and every real `r`.
* `Real.mul_rpow_mul_mul_rpow_of_add_eq_one`: `(t x) ^ a (t y) ^ b = t x ^ a y ^ b` for `0 ≤ t`
  and `a + b = 1`, for all real `x`, `y`, `a` and `b`.
* `Real.rpow_rpow_mul_rpow_rpow_of_add_eq`: `(x ^ y) ^ a (x ^ z) ^ b = x ^ w` for `0 ≤ x` and
  `y a + z b = w ≠ 0`.
* `Real.le_rpow_mul_rpow_of_le_of_le`: `P ≤ A` and `P ≤ B` give `P ≤ A ^ δ B ^ (1 - δ)` for
  `0 ≤ P` and `0 ≤ δ ≤ 1`.
* `Real.le_mul_rpow_mul_rpow_of_le_of_le`: `P ≤ K a ^ e` and `P ≤ K a ^ (e - c) r` give
  `P ≤ K a ^ (e - c θ) r ^ θ` for `0 ≤ P`, `0 < a` and `0 ≤ θ ≤ 1`.
* `Real.exists_rpow_mul_eq_geomMean_rpow`: for `a, b > 0` and `(1 - θ) r₀ + θ r₁ = 1`, a
  dilation factor `c > 0` turns `a`, `b` into `c ^ θ a = m ^ r₀` and `c ^ (θ - 1) b = m ^ r₁`,
  where `m = a ^ (1 - θ) b ^ θ`.
* `Real.rpow_mul_mul_le_rpow_mul_rpow`: `s ^ p u ≤ M` gives `s ^ (p θ) u ≤ M ^ θ u ^ (1 - θ)` for
  `0 ≤ s`, `0 ≤ u` and `0 ≤ θ`.
* `Real.rpow_le_mul_of_mul_le_of_inv_le`: from `a * b ≤ K` and `t⁻¹ ≤ c * b ^ q`, deduce
  `a ^ q ≤ K ^ q * c * t`.
* `Real.le_mul_rpow_one_div_iff`: `a ≤ C * I ^ (1 / q) ↔ a ^ q ≤ C ^ q * I` for nonnegative
  `a`, `C`, `I` and `0 < q`.
* `Real.exists_le_mul_rpow_lt_of_neg`: for `0 < ε` and `p < 0`, arbitrarily large `R'` satisfy
  `M * R' ^ p < ε`.
* `Real.exists_pos_mul_rpow_lt`: for `0 < ε` and a nonzero exponent `δ`, some `r > 0` satisfies
  `K * r ^ δ < ε`.
* `ENNReal.eq_zero_of_forall_le_ofReal_mul_rpow`: `x = 0` in `ℝ≥0∞` when `x ≤ K * r ^ s` for all
  `r > 0`, for a nonzero exponent `s`.
* `Real.rpow_sub_mul_mul_rpow_mul`: `x ^ ((s - a) t) x ^ (a t) = x ^ (s t)` for `0 < x`.
* `Real.rpow_sub_pow_mul_rpow_mul_natCast`: `(x ^ (s - a)) ^ n x ^ (a n) = x ^ (s n)` for
  `0 < x`.
* `Real.rpow_sub_mul_rpow_sub`: `x ^ (b - a) x ^ (c - b) = x ^ (c - a)` for `0 < x`.
* `Real.pow_sub_eq_rpow_sub`: `x ^ (n - j) = x ^ ((n : ℝ) - j)` for natural numbers `j ≤ n`.
* `Real.rpow_neg_natCast_eq_inv_pow`: `x ^ (-(n : ℝ)) = (x ^ n)⁻¹` for all `x : ℝ`, `n : ℕ`.
* `Real.rpow_neg_natCast_add`: `x ^ (-(n + a)) = x⁻¹ ^ n x ^ (-a)` for `x ≠ 0`.
* `Real.pow_mul_rpow_neg_add`: `x ^ k x ^ (-(a + k)) = x ^ (-a)` for `x ≠ 0` and natural `k`.
* `Real.rpow_mul_le_rpow_add_one`: `T ^ S * x ≤ R' ^ (S + 1)` for `0 < R' ≤ T`, `x ≤ T` and
  `S + 1 ≤ 0`.
* `Function.HasFiniteSupport.hasFiniteMulSupport_fun_rpow`: real powers with finitely supported
  exponents have finite multiplicative support.
* `Real.rpow_finsum_of_pos`: `a ^ (∑ᶠ i, f i) = ∏ᶠ i, a ^ f i` for `0 < a` and any `f`.
* `Real.finprod_rpow`: `(∏ᶠ i, f i) ^ r = ∏ᶠ i, f i ^ r` for any nonnegative `f`.
* `Real.finsetProd_pow_rpow`: `(∏ i ∈ s, a i ^ n) ^ z = ∏ i ∈ s, a i ^ (n * z)` for `a i ≥ 0`.
* `Real.le_sqrt_mul_rpow_sub_one_of_sq_le`: `x ≤ √B * d ^ (β - 1)` when
  `d ^ 2 * x ^ 2 ≤ B * d ^ (2 * β)` with `d > 0`, the step turning a mean-value bound on `d ^ 2 *
  x ^ 2` into a pointwise power bound on `x`.
* `Real.exists_pos_le_sqrt_mul_rpow_sub_one_of_le_mul_rpow`: power decay `E r ≤ A * r ^ (2 * β)`
  of an energy, with a small-energy bound `d ^ 2 * x ^ 2 ≤ K * E (2 * d)`, gives
  `x ≤ √B * d ^ (β - 1)` for small `d`.
* `Real.le_rpow_inv_mul_of_rpow_le`: `x ≤ r ^ r⁻¹ n` when `x ^ r ≤ (r - 1) y ^ r + z ^ r` with
  `1 ≤ r` and `0 ≤ y, z ≤ n`, the step turning an `Lʳ` trace inequality into a linear bound.
* `Real.quasiconvexOn_rpow_Ioi`: `u ↦ u ^ t` is quasiconvex on `(0, ∞)`.
* `Real.monotone_max_zero_rpow`, `Real.convexOn_max_zero_rpow`: `t ↦ (max t 0) ^ q` is monotone
  for `0 ≤ q` and convex for `1 ≤ q`.
* `Real.natCast_mul_rpow_sub_one_div_two_le_sum_pow`:
  `q * x ^ ((q - 1) / 2) ≤ ∑ j : Fin q, x ^ (j : ℕ)` for `0 ≤ x`.
* `Finsupp.prod_pow_rpow`: `(μ.prod (c · ^ ·)) ^ a = μ.prod fun i k ↦ (c i ^ a) ^ k` for `c`
  nonnegative on `μ.support`.
* `TauCeti.continuousOn_rpow_mul_comp_add`: continuity on `(0, ∞)` of
  `t ↦ t ^ q * g (c * t ^ p + φ)` for any continuous `g : ℝ → ℝ`.
* `TauCeti.abs_min_norm_rpow_one_le_one`: the truncated cusp `x ↦ min (‖x‖ ^ a) 1` is bounded
  by `1`.
* `TauCeti.max_norm_rpow_pos`: for `x ≠ 0` the truncated power `max ‖x‖ ‖y‖ ^ p` is positive.
* `TauCeti.continuous_max_norm_rpow`: for `x ≠ 0` the map `y ↦ max ‖x‖ ‖y‖ ^ p` is continuous.
* `TauCeti.isGLB_mul_rpow_of_ne_zero`: a single nonzero power `P c ^ a` with `P ≥ 0` has
  infimum `0` on `(0, ∞)`.
* `TauCeti.isGLB_mul_rpow_of_mul_le`: for `u ≤ 0`, the infimum of `a c ^ u` over the scales
  `c > 0` with `B c ≤ e` is `a (B / e) ^ (-u)`, also when `B = 0`.
-/

public section

open Filter Topology Asymptotics

open scoped ENNReal Real in
/-- The base `r ^ (1 / r)` of the Gaussian constants is positive for every exponent `r : ℝ≥0∞`;
for `r = 0` and `r = ∞`, `ENNReal.toReal` reads it as `0 ^ 0 = 1`. -/
theorem ENNReal.toReal_rpow_inv_toReal_pos (r : ℝ≥0∞) :
    0 < r.toReal ^ (r⁻¹).toReal := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  rcases eq_or_ne r ∞ with rfl | hr'
  · simp
  exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hr hr') _

namespace Real

/-- A finite weighted sum of real powers is nonnegative when the weights are nonnegative
and the entries at positive weights are nonnegative. -/
theorem sum_mul_rpow_nonneg {ι : Type*} (s : Finset ι) {w x : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 < w i → 0 ≤ x i) (r : ℝ) :
    0 ≤ ∑ i ∈ s, w i * x i ^ r := by
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg_iff_pos_imp_nonneg.mpr
    ⟨fun hwi ↦ rpow_nonneg (hx i hi hwi) r, fun _ ↦ hw i hi⟩

/-- A finite weighted sum of real powers is positive when the weights are nonnegative with
positive total mass and the entries at positive weights are positive. -/
theorem sum_mul_rpow_pos {ι : Type*} (s : Finset ι) {w x : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hwpos : 0 < ∑ i ∈ s, w i)
    (hx : ∀ i ∈ s, 0 < w i → 0 < x i) (r : ℝ) : 0 < ∑ i ∈ s, w i * x i ^ r := by
  obtain ⟨i, hi, hwi⟩ := (Finset.sum_pos_iff_of_nonneg hw).mp hwpos
  refine Finset.sum_pos' (fun j hj ↦ ?_) ⟨i, hi, mul_pos hwi (rpow_pos_of_pos (hx i hi hwi) r)⟩
  by_cases hwj : w j = 0
  · simp [hwj]
  · exact mul_nonneg (hw j hj)
      (rpow_pos_of_pos (hx j hj (lt_of_le_of_ne (hw j hj) (Ne.symm hwj))) r).le

/-- For `0 ≤ p`, a finite product of real powers of `p` is at most the power of the sum of the
exponents. The exponents may have either sign; equality can fail only when `p = 0`. -/
theorem prod_rpow_le_rpow_sum {ι : Type*} {p : ℝ} (hp : 0 ≤ p) (r : ι → ℝ) (s : Finset ι) :
    ∏ j ∈ s, p ^ r j ≤ p ^ ∑ j ∈ s, r j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, rpow_zero, le_refl]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (mul_le_mul_of_nonneg_left ih (rpow_nonneg hp _)).trans (le_rpow_add hp _ _)

/-- A real power with a negated natural exponent is the reciprocal natural power, even when
the base is negative or zero. -/
theorem rpow_neg_natCast_eq_inv_pow (x : ℝ) (n : ℕ) : x ^ (-(n : ℝ)) = (x ^ n)⁻¹ := by
  rw [rpow_neg_natCast, zpow_neg, zpow_natCast]

/-- For `t ≠ 0`, `t ^ (-s) * (t ^ d)⁻¹ = t ^ (-(d + s))` for real `s` and natural `d`. This combines
the amplitude `t ^ (-s)` and the Jacobian `(t ^ d)⁻¹` of a dilation in dimension `d`. -/
theorem rpow_neg_mul_inv_pow {t : ℝ} (ht : t ≠ 0) (s : ℝ) (d : ℕ) :
    t ^ (-s) * (t ^ d)⁻¹ = t ^ (-(d + s)) := by
  rw [← div_eq_mul_inv, ← rpow_sub_natCast ht, neg_add_rev, sub_eq_add_neg]

/-- The inverse square root is the real power with exponent `-1 / 2`: `(√x)⁻¹ = x ^ (-1 / 2)`,
for every real `x`. -/
theorem inv_sqrt_eq_rpow (x : ℝ) : (√x)⁻¹ = x ^ (-1 / 2 : ℝ) := by
  rw [show (-1 / 2 : ℝ) = -2⁻¹ by norm_num]
  rcases le_or_gt 0 x with hx | hx
  · rw [sqrt_eq_rpow, rpow_neg hx, one_div]
  · rw [sqrt_eq_zero'.mpr hx.le, inv_zero, rpow_def_of_neg hx, neg_mul, cos_neg, inv_mul_eq_div,
      cos_pi_div_two, mul_zero]

/-- A natural power of the inverse square root is a real power: `(√t)⁻¹ ^ n = t ^ (-n/2)` for
`0 ≤ t`. This is the factor of a parabolic scaling `x ↦ (√t)⁻¹ • x` in dimension `n`. -/
theorem inv_sqrt_pow_eq_rpow {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : (√t)⁻¹ ^ n = t ^ (-(n : ℝ) / 2) := by
  rw [rpow_div_two_eq_sqrt _ ht, rpow_neg_natCast_eq_inv_pow, inv_pow]

/-- A real power of the inverse square root: `(√t)⁻¹ ^ x = t ^ (-x/2)` for `0 ≤ t`. This is the
factor of a parabolic scaling `x ↦ (√t)⁻¹ • x` on an `Lᵖ` norm. -/
theorem inv_sqrt_rpow_eq_rpow {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : (√t)⁻¹ ^ x = t ^ (-x / 2) := by
  rw [sqrt_eq_rpow, ← rpow_neg ht, ← rpow_mul ht]
  congr 1
  ring

/-- For every real `x`, `(1 - x) (1 - x²)^(-1/2) = √(1 - x) / √(1 + x)`. For `|x| > 1` both
sides vanish, and at `x = -1` both are `0` by the conventions `0 ^ y = 0` for `y ≠ 0` and
`a / 0 = 0`. This is the form in which the integrand `(1 - k sin θ) (1 - k² sin² θ)^(-1/2)` of a
complete elliptic integral is bounded. -/
theorem one_sub_mul_one_sub_sq_rpow_neg_one_div_two (x : ℝ) :
    (1 - x) * (1 - x ^ 2) ^ (-1 / 2 : ℝ) = √(1 - x) / √(1 + x) := by
  rw [← inv_sqrt_eq_rpow,
    show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
  rcases le_or_gt 0 (1 - x) with h | h
  · have hs := mul_self_mul_inv √(1 - x)
    rw [mul_self_sqrt h] at hs
    rw [sqrt_mul h, mul_inv, ← mul_assoc, hs, div_eq_mul_inv]
  · rw [sqrt_eq_zero'.2 h.le, zero_div, sqrt_eq_zero'.2 (by nlinarith), inv_zero, mul_zero]

/-- Along a filter on which `x` is eventually positive, `x ^ q` is eventually `exp (q * log x)`. -/
theorem rpow_eventuallyEq_exp_mul_log {l : Filter ℝ} (hpos : ∀ᶠ x in l, 0 < x) (q : ℝ) :
    (fun x => x ^ q) =ᶠ[l] fun x => exp (q * log x) :=
  hpos.mono fun _ hx => (rpow_def_of_pos hx q).trans (congrArg exp (mul_comm _ _))

/-- For `0 < x`, the two-ended power weight `x ^ p + x ^ (-p)` is `2 * cosh (p * log x)`. -/
theorem rpow_add_rpow_neg_eq_two_mul_cosh {x : ℝ} (hx : 0 < x) (p : ℝ) :
    x ^ p + x ^ (-p) = 2 * cosh (p * log x) := by
  rw [rpow_def_of_pos hx, rpow_def_of_pos hx, cosh_eq]
  ring_nf

/-- The two-ended power weight at `exp y`: `exp y ^ p + exp y ^ (-p) = 2 * cosh (p * y)`. -/
theorem exp_rpow_add_exp_rpow_neg (p y : ℝ) :
    exp y ^ p + exp y ^ (-p) = 2 * cosh (p * y) := by
  rw [rpow_add_rpow_neg_eq_two_mul_cosh (exp_pos y), log_exp]

/-- The square root of a natural power of a nonnegative real is the real power with half the
exponent: `√(x ^ n) = x ^ (n / 2)`. -/
theorem sqrt_pow_eq_rpow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : √(x ^ n) = x ^ ((n : ℝ) / 2) := by
  rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hx, mul_one_div]

/-- A natural power of the square root of a nonnegative real is the real power with half the
exponent: `√x ^ n = x ^ (n / 2)`. -/
theorem pow_sqrt_eq_rpow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : √x ^ n = x ^ ((n : ℝ) / 2) := by
  rw [← rpow_natCast, ← rpow_div_two_eq_sqrt _ hx]

/-- The power `x ^ (3 / 2)` is `x * √x` for every real `x`. For `x < 0` both sides vanish: the
square root is `0`, and `x ^ (3 / 2)` has the factor `cos (3 π / 2) = 0`. -/
theorem rpow_three_div_two_eq_mul_sqrt (x : ℝ) : x ^ (3 / 2 : ℝ) = x * √x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add' hx (by norm_num), rpow_one,
      ← sqrt_eq_rpow]
  · rw [sqrt_eq_zero'.mpr hx.le, mul_zero, rpow_def_of_neg hx,
      show 3 / 2 * π = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero, mul_zero]

/-- For a nonnegative real number `a`, taking the real power `s / 2` of `a ^ 2` gives `a ^ s`. -/
@[simp]
theorem sq_rpow_div_two {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : (a ^ 2) ^ (s / 2) = a ^ s := by
  rw [rpow_div_two_eq_sqrt s (sq_nonneg a), sqrt_sq ha]

/-- For `n ≠ 0` and every real `x`, taking the real power `s / n` of `|x ^ n|` gives `|x| ^ s`. -/
theorem abs_pow_rpow_div_natCast (x : ℝ) {n : ℕ} (hn : n ≠ 0) (s : ℝ) :
    |x ^ n| ^ (s / n) = |x| ^ s := by
  rw [abs_pow, ← rpow_natCast_mul (abs_nonneg x), mul_div_cancel₀ s (Nat.cast_ne_zero.mpr hn)]

/-- For a nonnegative real number `a`, squaring the real power `a ^ (s / 2)` gives `a ^ s`. -/
@[simp]
theorem rpow_div_two_sq {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : (a ^ (s / 2)) ^ 2 = a ^ s := by
  rw [← rpow_mul_natCast ha, Nat.cast_ofNat, div_mul_cancel₀ s two_ne_zero]

/-- For a nonnegative real number `x`, squaring the real power `√x ^ y` gives `x ^ y`. -/
theorem sqrt_rpow_sq {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : (√x ^ y) ^ 2 = x ^ y := by
  rw [← rpow_div_two_eq_sqrt _ hx, rpow_div_two_sq hx]

/-- For `i < d`, the `(d - i)`-th root of a nonnegative `x` is at most a nonnegative `y` exactly
when `x ≤ y ^ (d - i)`. -/
theorem rpow_one_div_natCast_sub_le_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {d i : ℕ}
    (h : i < d) : x ^ (1 / (d - i : ℝ)) ≤ y ↔ x ≤ y ^ (d - i) := by
  rw [← Nat.cast_sub h.le, one_div,
    rpow_inv_le_iff_of_pos hx hy (by exact_mod_cast Nat.sub_pos_of_lt h), rpow_natCast]

/-- A lower bound by a root transfers to nonnegative powers: if `0 ≤ X` and
`X ^ (1 / J) ≤ x`, then `X ^ (s / J) ≤ x ^ s` for every `s ≥ 0`. -/
theorem rpow_div_le_rpow_of_rpow_one_div_le {X x J s : ℝ} (hX : 0 ≤ X)
    (hx : X ^ (1 / J) ≤ x) (hs : 0 ≤ s) : X ^ (s / J) ≤ x ^ s :=
  calc
    X ^ (s / J) = (X ^ (1 / J)) ^ s := by rw [← rpow_mul hX, one_div_mul_eq_div]
    _ ≤ x ^ s := rpow_le_rpow (rpow_nonneg hX _) hx hs

/-- For nonnegative `x` and every natural `n`, the `n`-th power of `x ^ (1 - 1/n)` is
`x ^ (n - 1)`; at `n = 0` both sides are `1`. -/
theorem rpow_one_sub_inv_natCast_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x ^ (1 - (n : ℝ)⁻¹)) ^ n = x ^ (n - 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [← rpow_mul_natCast hx, sub_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), one_mul,
    ← Nat.cast_pred (Nat.pos_of_ne_zero hn), rpow_natCast]

/-- A real power with an exponent of absolute value at most `1 / 2` is nonnegative for every real
base: for a negative base, `x ^ y` is `|x| ^ y` times the nonnegative number `cos (y π)`. -/
theorem rpow_nonneg_of_abs_le_half {y : ℝ} (hy : |y| ≤ 1 / 2) (x : ℝ) : 0 ≤ x ^ y := by
  rcases le_or_gt 0 x with hx | hx
  · exact rpow_nonneg hx y
  obtain ⟨hy₁, hy₂⟩ := abs_le.1 hy
  rw [rpow_def_of_neg hx]
  exact mul_nonneg (exp_pos _).le
    (cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩)

/-- An `n`-th root `x ^ (1 / n)` is nonnegative for every real `x` and natural `n ≠ 1`. -/
theorem rpow_inv_natCast_nonneg {n : ℕ} (hn : n ≠ 1) (x : ℝ) : 0 ≤ x ^ (n : ℝ)⁻¹ := by
  refine rpow_nonneg_of_abs_le_half ?_ x
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rw [abs_of_nonneg (by positivity), one_div]
  exact inv_anti₀ two_pos (by exact_mod_cast (by omega : 2 ≤ n))

/-- If `k * x ^ (1 / k) ≤ t` for a real `x` and `k ≠ 0`, then `x ≤ (t / k) ^ k`. This turns an
arithmetic-geometric mean bound on a `k`-th root, such as `n * (det A) ^ (1 / n) ≤ tr A`, into the
power form `det A ≤ (tr A / n) ^ n`. -/
theorem le_div_pow_of_mul_rpow_inv_le {x t : ℝ} {k : ℕ} (hk : k ≠ 0)
    (h : k * x ^ (k : ℝ)⁻¹ ≤ t) : x ≤ (t / k) ^ k := by
  rcases le_or_gt 0 x with hx | hx
  · rw [← rpow_inv_natCast_pow hx hk]
    exact pow_le_pow_left₀ (rpow_nonneg hx _) ((le_div_iff₀' (by positivity)).2 h) _
  · rcases eq_or_ne k 1 with rfl | hk1
    · simpa using h
    have ht : 0 ≤ t := le_trans (mul_nonneg k.cast_nonneg (rpow_inv_natCast_nonneg hk1 x)) h
    exact hx.le.trans (by positivity)

/-- Taking `n`-th roots in an inequality of Hermite's shape: if `0 < b`, `0 ≤ a`, `n ≠ 0` and
`b ^ (n choose 2) * m ^ n ≤ a ^ (n choose 2) * D`, then
`m ≤ (a / b) ^ ((n - 1) / 2) * D ^ (1 / n)`. With `a = 4` and `b = 3` this turns
`3 ^ (n choose 2) (min A) ^ n ≤ 4 ^ (n choose 2) det A` into Hermite's bound on the minimum. -/
theorem le_div_rpow_mul_rpow_of_pow_choose_two_mul_pow_le {a b m D : ℝ} {n : ℕ} (hb : 0 < b)
    (ha : 0 ≤ a) (hn : n ≠ 0) (h : b ^ n.choose 2 * m ^ n ≤ a ^ n.choose 2 * D) :
    m ≤ (a / b) ^ (((n : ℝ) - 1) / 2) * D ^ (1 / (n : ℝ)) := by
  rcases le_or_gt 0 D with hD | hD
  · refine le_of_pow_le_pow_left₀ hn (by positivity) ?_
    have hexp : ((n : ℝ) - 1) / 2 * n = (n.choose 2 : ℕ) := by
      rw [Nat.cast_choose_two]
      ring
    rw [mul_pow, ← rpow_mul_natCast (div_nonneg ha hb.le), ← rpow_mul_natCast hD, hexp,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hn), rpow_one, rpow_natCast, div_pow,
      div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    exact h
  · rcases eq_or_ne n 1 with rfl | hn1
    · simpa using h
    have hm : m ≤ 0 := by
      by_contra! hm
      have h1 : 0 < b ^ n.choose 2 * m ^ n := by positivity
      have h2 : a ^ n.choose 2 * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hD.le
      linarith
    have hDpow : 0 ≤ D ^ (1 / (n : ℝ)) := by
      simpa only [one_div] using rpow_inv_natCast_nonneg hn1 D
    exact hm.trans (mul_nonneg (rpow_nonneg (div_nonneg ha hb.le) _) hDpow)

/-- A natural power `b ^ n` with `1 ≤ b` and `n ≤ δ r` is at most `(b ^ δ) ^ r`. This converts a
degree bound `n ≤ δ r` with a real factor `δ` into a bound by an `r`-th power. -/
theorem pow_le_rpow_pow_of_le_mul {b δ : ℝ} (hb : 1 ≤ b) {n r : ℕ} (hn : (n : ℝ) ≤ δ * r) :
    b ^ n ≤ (b ^ δ) ^ r := by
  rw [← rpow_mul_natCast (by linarith), ← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le hb hn

/-- Real powers of consecutive natural powers of a nonnegative base combine into a geometric term:
`(a ^ (n + 1)) ^ B * (a ^ n) ^ C = a ^ B * (a ^ (B + C)) ^ n`. This is the form in which the
contributions of the annuli `a ^ n ≤ r < a ^ (n + 1)` are compared with a geometric series. -/
theorem pow_succ_rpow_mul_pow_rpow {a : ℝ} (ha : 0 ≤ a) (B C : ℝ) (n : ℕ) :
    (a ^ (n + 1)) ^ B * (a ^ n) ^ C = a ^ B * (a ^ (B + C)) ^ n := by
  rcases ha.eq_or_lt with rfl | ha
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    rcases eq_or_ne B 0 with rfl | hB
    · rcases eq_or_ne C 0 with rfl | hC
      · simp
      · simp [zero_pow hn, zero_rpow hC]
    · simp [zero_pow (Nat.succ_ne_zero n), zero_rpow hB]
  rw [← rpow_natCast_mul ha.le, ← rpow_natCast_mul ha.le, ← rpow_add ha,
    ← rpow_mul_natCast ha.le, ← rpow_add ha]
  congr 1
  push_cast
  ring

/-- For `1 ≤ b`, moving the exponent of `b ^ (s y)` to `s x` with `|x - y| ≤ L` costs at most the
factor `b ^ (|s| L)`. -/
theorem rpow_mul_le_rpow_abs_mul_mul_rpow_mul {b : ℝ} (hb : 1 ≤ b) (s : ℝ) {x y L : ℝ}
    (h : |x - y| ≤ L) : b ^ (s * x) ≤ b ^ (|s| * L) * b ^ (s * y) := by
  rw [← rpow_add (by linarith)]
  refine rpow_le_rpow_of_exponent_le hb ?_
  have : s * (x - y) ≤ |s| * L := (le_abs_self _).trans <| by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg s)
  linarith

/-- **Moving a weight across an off-diagonal decay.** Let `1 ≤ b`. If a number `x` attached to the
indices `j` and `k` satisfies `b ^ (s k) x ≤ K b ^ (-(N |j - k|)) y`, then changing the part
`b ^ (t k)` of the weight into `b ^ (t j)` costs at most a factor `b ^ (|t| |j - k|)`. -/
theorem rpow_mul_rpow_mul_le {b : ℝ} (hb : 1 ≤ b) {s N K x y j k : ℝ} (hK : 0 ≤ K)
    (h : b ^ (s * k) * x ≤ K * b ^ (-(N * |j - k|)) * y) (t : ℝ) :
    b ^ (t * j) * (b ^ ((s - t) * k) * x) ≤ K * b ^ ((|t| - N) * |j - k|) * |y| := by
  have hb0 : 0 < b := by linarith
  have ht : t * (j - k) ≤ |t| * |j - k| := (le_abs_self _).trans_eq (abs_mul _ _)
  calc b ^ (t * j) * (b ^ ((s - t) * k) * x)
      = b ^ (t * (j - k)) * (b ^ (s * k) * x) := by
        rw [← mul_assoc, ← mul_assoc, ← rpow_add hb0, ← rpow_add hb0]
        ring_nf
    _ ≤ b ^ (t * (j - k)) * (K * b ^ (-(N * |j - k|)) * |y|) := by
        refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
        gcongr
        exact le_abs_self _
    _ ≤ b ^ (|t| * |j - k|) * (K * b ^ (-(N * |j - k|)) * |y|) := by gcongr
    _ = K * b ^ ((|t| - N) * |j - k|) * |y| := by
        rw [show (|t| - N) * |j - k| = |t| * |j - k| + -(N * |j - k|) by ring, rpow_add hb0]
        ring

/-- **Off-diagonal decay from a window.** Let `1 ≤ b`, and let `x` be a number attached to the
indices `j` and `k` which vanishes for `|j - k| ≥ L`. Since `b ^ (-(N |j - k|))` is at least
`b ^ (-(N L))` in the remaining window, the bounds `x ≤ K y` and `b ^ (s k) y ≤ w` give the decay
`b ^ (s k) x ≤ K b ^ (N L) b ^ (-(N |j - k|)) w`. -/
theorem rpow_mul_le_of_add_le_imp_eq_zero {b : ℝ} (hb : 1 ≤ b) {s N K L x y w j k : ℝ}
    (hN : 0 ≤ N) (hK : 0 ≤ K) (hy : 0 ≤ y) (hx : j + L ≤ k ∨ k + L ≤ j → x = 0)
    (hxy : x ≤ K * y) (hyw : b ^ (s * k) * y ≤ w) :
    b ^ (s * k) * x ≤ K * b ^ (N * L) * b ^ (-(N * |j - k|)) * w := by
  have hb0 : 0 < b := by linarith
  have hw : 0 ≤ w := (by positivity : 0 ≤ b ^ (s * k) * y).trans hyw
  by_cases hjk : j + L ≤ k ∨ k + L ≤ j
  · rw [hx hjk, mul_zero]
    positivity
  rw [not_or, not_le, not_le] at hjk
  have hd : |j - k| ≤ L := abs_le.2 ⟨by linarith, by linarith⟩
  calc b ^ (s * k) * x ≤ b ^ (s * k) * (K * y) := by gcongr
    _ = K * 1 * (b ^ (s * k) * y) := by ring
    _ ≤ K * b ^ (N * L + -(N * |j - k|)) * w := by
        gcongr
        exact one_le_rpow hb (by nlinarith [mul_le_mul_of_nonneg_left hd hN])
    _ = _ := by rw [rpow_add hb0, ← mul_assoc]

/-- **Decay from a splitting below and vanishing above.** Let `1 ≤ b`, and let `x ≤ K P` be a number
attached to the indices `j` and `k`. Suppose that, for `k < j`, the bound improves to
`x ≤ K (D b ^ (k - j)) ^ M P` as soon as `D b ^ (k - j) ≤ 1`, and that `x ≤ 0` for `k ≥ j + L`. Then
`x` decays like `b ^ (-(M |k - j|))`, with constant `K (max D (b ^ L)) ^ M`. -/
theorem le_mul_max_pow_mul_rpow_neg_mul_abs_sub {b : ℝ} (hb : 1 ≤ b) {K P D L x j k : ℝ} {M : ℕ}
    (hK : 0 ≤ K) (hP : 0 ≤ P) (hD : 0 ≤ D) (hx : x ≤ K * P)
    (hlt : k < j → D * b ^ (k - j) ≤ 1 → x ≤ K * ((D * b ^ (k - j)) ^ M * P))
    (hge : j + L ≤ k → x ≤ 0) :
    x ≤ K * max D (b ^ L) ^ M * b ^ (-(M * |k - j|)) * P := by
  have hb0 : 0 < b := by linarith
  have he : b ^ (-(M * |k - j|)) = (b ^ (-|k - j|)) ^ M := by
    rw [← rpow_mul_natCast hb0.le, neg_mul, mul_comm]
  rw [he, mul_assoc K, ← mul_pow, mul_assoc]
  rcases le_or_gt 1 (max D (b ^ L) * b ^ (-|k - j|)) with h1 | h1
  · refine hx.trans ?_
    gcongr
    exact le_mul_of_one_le_left hP (one_le_pow₀ h1)
  rcases lt_or_ge k j with hkj | hjk
  · rw [abs_of_neg (sub_neg.2 hkj), neg_neg] at h1 ⊢
    have hle : D * b ^ (k - j) ≤ max D (b ^ L) * b ^ (k - j) := by
      gcongr
      exact le_max_left _ _
    exact (hlt hkj (hle.trans h1.le)).trans (by gcongr)
  · refine (hge ?_).trans (by positivity)
    by_contra! hk
    refine h1.not_ge ?_
    rw [abs_of_nonneg (sub_nonneg.2 hjk)]
    calc 1 ≤ b ^ (L + -(k - j)) := one_le_rpow hb (by linarith)
      _ = b ^ L * b ^ (-(k - j)) := rpow_add hb0 _ _
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- For `1 ≤ b` and a natural number `k` in the window `j - L ≤ k < j + L`, moving the exponent
of `b ^ (s j)` to `s k` costs at most the factor `b ^ (|s| L)`. -/
theorem rpow_mul_natCast_le_of_mem_Ico {b : ℝ} (hb : 1 ≤ b) (s : ℝ) {j k L : ℕ}
    (hk : k ∈ Finset.Ico (j - L) (j + L)) : b ^ (s * k) ≤ b ^ (|s| * L) * b ^ (s * j) := by
  rw [Finset.mem_Ico] at hk
  refine rpow_mul_le_rpow_abs_mul_mul_rpow_mul hb s (abs_sub_le_iff.2 ⟨?_, ?_⟩)
  all_goals rw [sub_le_iff_le_add']; exact_mod_cast (by omega)

/-- For `1 ≤ b` and a natural number `k` in the window `j - L ≤ k < j + L`, moving the exponent
of `b ^ (s k)` to `s j` costs at most the factor `b ^ (|s| L)`. -/
theorem rpow_mul_natCast_le_of_mem_Ico' {b : ℝ} (hb : 1 ≤ b) (s : ℝ) {j k L : ℕ}
    (hk : k ∈ Finset.Ico (j - L) (j + L)) : b ^ (s * j) ≤ b ^ (|s| * L) * b ^ (s * k) := by
  rw [Finset.mem_Ico] at hk
  refine rpow_mul_le_rpow_abs_mul_mul_rpow_mul hb s (abs_sub_le_iff.2 ⟨?_, ?_⟩)
  all_goals rw [sub_le_iff_le_add']; exact_mod_cast (by omega)

/-- For `1 ≤ b`, `s ≤ 0` and `y ≤ x`, `b ^ (s x) b ^ (-s y) = b ^ (s (x - y)) ≤ 1`. -/
theorem rpow_mul_mul_rpow_neg_mul_le_one {b : ℝ} (hb : 1 ≤ b) {s : ℝ} (hs : s ≤ 0) {x y : ℝ}
    (hxy : y ≤ x) : b ^ (s * x) * b ^ (-s * y) ≤ 1 := by
  rw [← rpow_add (by linarith)]
  refine rpow_le_one_of_one_le_of_nonpos hb ?_
  nlinarith

/-- Real powers of an absolute value are multiplicative: `|x * y| ^ z = |x| ^ z * |y| ^ z`. -/
theorem abs_mul_rpow (x y z : ℝ) : |x * y| ^ z = |x| ^ z * |y| ^ z := by
  rw [abs_mul, mul_rpow (abs_nonneg x) (abs_nonneg y)]

/-- Scaling by `c ^ (1 / α)` multiplies `|t| ^ α` by `c`: for `c > 0` and `α ≠ 0`,
`c * |t / c ^ (1 / α)| ^ α = |t| ^ α`. -/
theorem mul_abs_div_rpow_inv_rpow {c α : ℝ} (hc : 0 < c) (hα : α ≠ 0) (t : ℝ) :
    c * |t / c ^ α⁻¹| ^ α = |t| ^ α := by
  rw [abs_div, abs_of_pos (rpow_pos_of_pos hc _), div_rpow (abs_nonneg t) (by positivity),
    rpow_inv_rpow hc.le hα, mul_div_cancel₀ _ hc.ne']

/-- For `0 < b`, the dyadic weights `b ^ (-s x)` and `b ^ (s x)` cancel. -/
theorem rpow_neg_mul_mul_rpow_mul {b : ℝ} (hb : 0 < b) (s x : ℝ) :
    b ^ (-s * x) * b ^ (s * x) = 1 := by
  rw [← rpow_add hb, neg_mul, neg_add_cancel, rpow_zero]

/-- For `0 < b`, the dyadic weights `b ^ (s x)` and `b ^ (-s x)` cancel. -/
theorem rpow_mul_mul_rpow_neg_mul {b : ℝ} (hb : 0 < b) (s x : ℝ) :
    b ^ (s * x) * b ^ (-s * x) = 1 := by
  rw [mul_comm, rpow_neg_mul_mul_rpow_mul hb]

/-- For `0 < b`, the geometric weight `(b ^ (-s)) ^ d` turns the dyadic weight `b ^ (s (d + k))`
back into `b ^ (s k)`. -/
theorem rpow_neg_pow_mul_rpow_mul_natCast_add {b : ℝ} (hb : 0 < b) (s : ℝ) (d k : ℕ) :
    (b ^ (-s)) ^ d * b ^ (s * (d + k : ℕ)) = b ^ (s * k) := by
  rw [← rpow_mul_natCast hb.le, ← rpow_add hb]
  push_cast
  ring_nf

/-- For `0 ≤ x`, the `r`-th power of `(x ^ n)⁻¹` is the geometric term `(x ^ (-r)) ^ n`. -/
theorem inv_pow_rpow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (r : ℝ) :
    (x ^ n)⁻¹ ^ r = (x ^ (-r)) ^ n := by
  rw [inv_rpow (by positivity), rpow_neg hx, inv_pow, rpow_pow_comm hx]

/-- For `0 < b`, a weighted bound `b ^ (s j) x ≤ K` gives the geometric bound
`x ≤ K (b ^ (-s)) ^ j`. -/
theorem le_mul_rpow_neg_pow_of_rpow_mul_le {b : ℝ} (hb : 0 < b) {s x K : ℝ} {j : ℕ}
    (h : b ^ (s * j) * x ≤ K) : x ≤ K * (b ^ (-s)) ^ j := by
  have hj : (b ^ (-s)) ^ j * b ^ (s * j) = 1 := by
    simpa using rpow_neg_pow_mul_rpow_mul_natCast_add hb s j 0
  calc x = (b ^ (-s)) ^ j * (b ^ (s * j) * x) := by rw [← mul_assoc, hj, one_mul]
    _ ≤ (b ^ (-s)) ^ j * K := by gcongr
    _ = K * (b ^ (-s)) ^ j := mul_comm _ _

/-- If both a nonnegative base and its reciprocal are at most `R`, every real power of that
base is bounded by `R` raised to the absolute value of the exponent. -/
theorem rpow_le_rpow_abs {x R : ℝ} (hx : 0 ≤ x) (hxR : x ≤ R) (hinvR : x⁻¹ ≤ R)
    (a : ℝ) : x ^ a ≤ R ^ |a| := by
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    exact rpow_le_rpow hx hxR ha
  · calc x ^ a = x⁻¹ ^ (-a) := by rw [← rpow_neg_eq_inv_rpow, neg_neg]
         _ ≤ R ^ (-a) := rpow_le_rpow (inv_nonneg.mpr hx) hinvR (neg_nonneg.mpr ha.le)
         _ = R ^ |a| := by rw [abs_of_neg ha]

/-- Comparable nonnegative numbers have comparable real powers: if `a ≤ L b` and `b ≤ L a` for
nonnegative `a` and `b`, then `a ^ p ≤ L ^ |p| b ^ p` for every real exponent `p`. -/
theorem rpow_le_rpow_abs_mul_rpow {a b L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ L * b)
    (hba : b ≤ L * a) (p : ℝ) : a ^ p ≤ L ^ |p| * b ^ p := by
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 0 := le_antisymm (by simpa using hba) hb
    rcases eq_or_ne p 0 with rfl | hp <;> simp [zero_rpow, *]
  rcases hb.eq_or_lt with rfl | hb
  · exfalso
    linarith
  have h := Real.rpow_le_rpow_abs (div_pos ha hb).le ((div_le_iff₀ hb).2 hab)
    (by rwa [inv_div, div_le_iff₀ ha]) p
  rwa [Real.div_rpow ha.le hb.le, div_le_iff₀ (Real.rpow_pos_of_pos hb p)] at h

/-- A power of a nonnegative real with exponent in `[0, 1]` is at most `1 + x`: `x ^ y ≤ 1` for
`x ≤ 1` and `x ^ y ≤ x` for `1 ≤ x`. -/
theorem rpow_le_one_add {x y : ℝ} (hx : 0 ≤ x) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) : x ^ y ≤ 1 + x := by
  rcases le_total x 1 with h | h
  · linarith [rpow_le_one hx h hy₀]
  · linarith [rpow_le_self_of_one_le h hy₁]

/-- A positive power `x ↦ x ^ a` maps the open unit interval onto itself. -/
theorem image_rpow_Ioo_zero_one {a : ℝ} (ha : 0 < a) :
    (fun x : ℝ ↦ x ^ a) '' Set.Ioo 0 1 = Set.Ioo 0 1 := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨y ^ a⁻¹, ⟨rpow_pos_of_pos hy.1 _,
    rpow_lt_one hy.1.le hy.2 (inv_pos.mpr ha)⟩, rpow_inv_rpow hy.1.le ha.ne'⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact ⟨rpow_pos_of_pos hx.1 a, rpow_lt_one hx.1.le hx.2 ha⟩

/-- A real number whose natural powers grow at most polynomially is at most `1`: otherwise
`r ^ x = exp (log r * x)` with `log r > 0` outgrows every power of `1 + x`. -/
theorem le_one_of_forall_pow_le_mul_rpow {r C s : ℝ}
    (h : ∀ n : ℕ, r ^ n ≤ C * (1 + n) ^ s) : r ≤ 1 := by
  by_contra! h1
  have h0 : 0 < r := zero_lt_one.trans h1
  have hlim : Tendsto (fun n : ℕ ↦ C * r * ((1 + n) ^ s / r ^ (1 + (n : ℝ)))) atTop (𝓝 0) := by
    simpa [rpow_def_of_pos h0] using
      (((isLittleO_rpow_exp_pos_mul_atTop s (log_pos h1)).comp_tendsto
        (tendsto_atTop_add_const_left _ 1 tendsto_natCast_atTop_atTop)).tendsto_div_nhds_zero
          ).const_mul (C * r)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists
  refine hn.not_ge ?_
  rw [rpow_add h0, rpow_one, rpow_natCast, mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
  calc r * r ^ n ≤ r * (C * (1 + n) ^ s) := by gcongr; exact h n
    _ = C * r * (1 + n) ^ s := by ring

/-- If `n ^ b ≤ C * n ^ a` for every natural number `n`, then `b ≤ a`: otherwise
`n ^ (b - a)` eventually exceeds `C`. -/
theorem le_of_forall_natCast_rpow_le_mul_rpow {a b C : ℝ}
    (h : ∀ n : ℕ, (n : ℝ) ^ b ≤ C * (n : ℝ) ^ a) : b ≤ a := by
  by_contra! hab
  have hev := ((tendsto_rpow_atTop (sub_pos.2 hab)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop C)
  obtain ⟨n, hCn, hn⟩ := (hev.and (eventually_gt_atTop 0)).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb := h n
  rw [← sub_add_cancel b a, rpow_add hn'] at hb
  have hpos := rpow_pos_of_pos hn' a
  simp only [Function.comp_apply] at hCn
  nlinarith

/-- If `c ^ e` is bounded on `(0, ∞)`, then `e = 0`: otherwise `c = (K + 1) ^ e⁻¹` gives
`c ^ e = K + 1`. This is how a scaling argument pins an exponent. -/
theorem eq_zero_of_forall_rpow_le {e K : ℝ} (h : ∀ c : ℝ, 0 < c → c ^ e ≤ K) : e = 0 := by
  by_contra he
  have hK : 0 < K + 1 := by
    have := h 1 one_pos
    rw [one_rpow] at this
    linarith
  have := h ((K + 1) ^ e⁻¹) (rpow_pos_of_pos hK _)
  rw [← rpow_mul hK.le, inv_mul_cancel₀ he, rpow_one] at this
  linarith

/-- If `(b ^ k) ^ e` is bounded over all integers `k` for some `b > 1`, then `e = 0`:
`(b ^ k) ^ e = (b ^ e) ^ k` is unbounded as `k → ∞` when `e > 0` and as `k → -∞` when `e < 0`.
This pins an exponent by a scaling argument that only has the dilations by the powers of `b`, such
as the dyadic dilations. -/
theorem eq_zero_of_forall_zpow_rpow_le {b e K : ℝ} (hb : 1 < b) (h : ∀ k : ℤ, (b ^ k) ^ e ≤ K) :
    e = 0 := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb.le
  have hk : ∀ k : ℤ, (b ^ k) ^ e = (b ^ e) ^ k := fun k ↦ by
    rw [← rpow_intCast, ← rpow_intCast, ← rpow_mul hb0, ← rpow_mul hb0, mul_comm]
  by_contra he
  rcases lt_or_gt_of_ne he with he | he
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt K (one_lt_inv_iff₀.2
      ⟨rpow_pos_of_pos (zero_lt_one.trans hb) e, rpow_lt_one_of_one_lt_of_neg hb he⟩)
    have := h (-n)
    rw [hk, zpow_neg, zpow_natCast, ← inv_pow] at this
    linarith
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt K (one_lt_rpow hb he)
    have := h n
    rw [hk, zpow_natCast] at this
    linarith

open scoped ENNReal NNReal in
/-- **A scaling estimate in real terms.** If `x ^ a Φ ≤ C (x ^ b B)` in `ℝ≥0∞` for some `x > 0`,
with `Φ ≠ 0` and `B < ∞`, then `Φ` is finite and `x ^ (a - b) ≤ C B / Φ` in `ℝ`. Applied to every
scale `x`, this turns a scaling estimate, whose two sides are powers of the scale times fixed
quantities, into a bound on `x ^ (a - b)` that pins the exponent `a - b`
(`Real.eq_zero_of_forall_rpow_le`, `Real.eq_zero_of_forall_zpow_rpow_le`). -/
theorem rpow_sub_le_div_of_ofReal_rpow_mul_le {x a b : ℝ} (hx : 0 < x) {Φ B : ℝ≥0∞} {C : ℝ≥0}
    (hΦ : Φ ≠ 0) (hB : B ≠ ∞) (h : ENNReal.ofReal (x ^ a) * Φ ≤ C * (ENNReal.ofReal (x ^ b) * B)) :
    x ^ (a - b) ≤ C * B.toReal / Φ.toReal := by
  have hR : (C : ℝ≥0∞) * (ENNReal.ofReal (x ^ b) * B) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB)
  have hΦt : Φ ≠ ∞ := fun hΦt ↦ hR <| top_le_iff.1 <| h.trans_eq' <| by
    rw [hΦt, ENNReal.mul_top (ENNReal.ofReal_pos.2 (rpow_pos_of_pos hx a)).ne']
  have hreal := ENNReal.toReal_mono hR h
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (rpow_nonneg hx.le _)]
    at hreal
  rw [le_div_iff₀ (ENNReal.toReal_pos hΦ hΦt)]
  refine le_of_mul_le_mul_left ?_ (rpow_pos_of_pos hx b)
  calc x ^ b * (x ^ (a - b) * Φ.toReal) = x ^ a * Φ.toReal := by
        rw [← mul_assoc, ← rpow_add hx, add_sub_cancel]
    _ ≤ C * (x ^ b * B.toReal) := hreal
    _ = x ^ b * (C * B.toReal) := mul_left_comm _ _ _

/-- If `0 ≤ A ≤ e^{-t}` and `0 ≤ c`, then `A ^ c ≤ e^{-c t}`. -/
theorem rpow_le_exp_neg_mul {A t c : ℝ} (hA : 0 ≤ A) (hAt : A ≤ exp (-t)) (hc : 0 ≤ c) :
    A ^ c ≤ exp (-(c * t)) := by
  refine (rpow_le_rpow hA hAt hc).trans_eq ?_
  rw [← exp_mul]
  ring_nf

/-- `(1 + r) ^ k ≤ e^{max k 0 · r}` for `0 ≤ r` and every real `k`. -/
theorem one_add_rpow_le_exp {r : ℝ} (hr : 0 ≤ r) (k : ℝ) :
    (1 + r) ^ k ≤ exp (max k 0 * r) :=
  calc (1 + r) ^ k ≤ (1 + r) ^ max k 0 :=
        rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
    _ ≤ exp r ^ max k 0 :=
        rpow_le_rpow (by linarith) (by linarith [add_one_le_exp r]) (le_max_right _ _)
    _ = exp (max k 0 * r) := by rw [← exp_mul, mul_comm]

/-- Peeling one factor off a real power: `t ^ s = t ^ (s - 1) * t` for every real `t` and
`s ≠ 0`. Unlike `Real.rpow_sub_one`, it needs no `t ≠ 0`: at `t = 0` both sides are `0`. -/
theorem rpow_eq_rpow_sub_one_mul {t s : ℝ} (hs : s ≠ 0) :
    t ^ s = t ^ (s - 1) * t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [zero_rpow hs]
  rw [← rpow_add_one ht, sub_add_cancel]

/-- A real power with exponent `1 - s` is the inverse of the power with exponent `s - 1`:
`t ^ (1 - s) = (t ^ (s - 1))⁻¹` for `0 ≤ t`. -/
theorem rpow_one_sub_eq_inv_rpow_sub_one {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    t ^ (1 - s) = (t ^ (s - 1))⁻¹ := by
  rw [← rpow_neg ht, neg_sub]

/-- Real powers distribute over a product whose first factor is nonnegative, with no condition on
the second factor: for `t < 0` both sides carry the same factor `cos (z π)`. -/
theorem mul_rpow_of_nonneg_left {a : ℝ} (ha : 0 ≤ a) (t z : ℝ) :
    (a * t) ^ z = a ^ z * t ^ z := by
  rcases ha.eq_or_lt with rfl | ha
  · rcases eq_or_ne z 0 with rfl | hz
    · simp
    · simp [zero_rpow hz]
  · rcases le_or_gt 0 t with ht | ht
    · exact mul_rpow ha.le ht
    · rw [rpow_def_of_neg (mul_neg_of_pos_of_neg ha ht), rpow_def_of_neg ht, rpow_def_of_pos ha,
        log_mul ha.ne' ht.ne, add_mul, exp_add]
      ring

/-- Dividing the base of a real power by a nonnegative number divides the power by the same power
of that number, whatever the sign of the base. Mathlib's `Real.div_rpow` needs a nonnegative
numerator as well. -/
theorem div_rpow_of_nonneg_right {c : ℝ} (hc : 0 ≤ c) (r a : ℝ) :
    (r / c) ^ a = r ^ a / c ^ a := by
  rw [div_eq_inv_mul, mul_rpow_of_nonneg_left (inv_nonneg.2 hc), inv_rpow hc, div_eq_inv_mul]

/-- A common factor `t ≥ 0` comes out of a product of two real powers whose exponents sum to `1`:
`(t x) ^ a (t y) ^ b = t (x ^ a y ^ b)` for all real `x`, `y`, `a` and `b` with `a + b = 1`. For
nonnegative bases and weights this is the homogeneity of the two-point weighted geometric mean. -/
theorem mul_rpow_mul_mul_rpow_of_add_eq_one {t x y a b : ℝ} (ht : 0 ≤ t) (hab : a + b = 1) :
    (t * x) ^ a * (t * y) ^ b = t * (x ^ a * y ^ b) := by
  simp only [mul_rpow_of_nonneg_left ht]
  rw [mul_mul_mul_comm, ← rpow_of_add_eq ht one_ne_zero hab, rpow_one]

/-- Normalizing the second base by a positive first base gives the product formula for the
scalar weighted geometric mean. The identity holds for any real second base and weight. -/
theorem mul_inv_mul_rpow_eq_rpow_one_sub_mul_rpow (t : ℝ) {a b : ℝ} (ha : 0 < a) :
    a * (a⁻¹ * b) ^ t = a ^ (1 - t) * b ^ t := by
  simpa only [mul_one, one_rpow, one_mul, mul_inv_cancel_left₀ ha.ne'] using
    (mul_rpow_mul_mul_rpow_of_add_eq_one (x := 1) (y := a⁻¹ * b)
      (a := 1 - t) (b := t) ha.le (sub_add_cancel 1 t)).symm

/-- Two real powers of a nonnegative base, each raised to a further real power, combine into one
power: `(x ^ y) ^ a (x ^ z) ^ b = x ^ w` for `0 ≤ x` and `y a + z b = w ≠ 0`. -/
theorem rpow_rpow_mul_rpow_rpow_of_add_eq {x y z a b w : ℝ} (hx : 0 ≤ x) (hw : w ≠ 0)
    (h : y * a + z * b = w) : (x ^ y) ^ a * (x ^ z) ^ b = x ^ w := by
  simp only [← rpow_mul hx]
  exact (rpow_of_add_eq hx hw h).symm

/-- **Interpolating two upper bounds.** If `0 ≤ P ≤ A` and `P ≤ B`, then `P ≤ A^δ B^(1 - δ)` for
every `0 ≤ δ ≤ 1`; in particular `min A B ≤ A^δ B^(1 - δ)` for `A, B ≥ 0`. -/
theorem le_rpow_mul_rpow_of_le_of_le {P A B δ : ℝ} (hP : 0 ≤ P) (hA : P ≤ A) (hB : P ≤ B)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : P ≤ A ^ δ * B ^ (1 - δ) := by
  calc P = P ^ δ * P ^ (1 - δ) := by
        rw [← rpow_add' hP (by norm_num), add_sub_cancel, rpow_one]
    _ ≤ A ^ δ * B ^ (1 - δ) := mul_le_mul (rpow_le_rpow hP hA hδ0)
        (rpow_le_rpow hP hB (by linarith)) (by positivity)
        (rpow_nonneg (hP.trans hA) _)

/-- **Interpolating a size bound with a Lipschitz-type bound.** If `0 ≤ P ≤ K a ^ e` and
`P ≤ K a ^ (e - c) r` with `0 < a`, then `P ≤ K a ^ (e - c θ) r ^ θ` for every `0 ≤ θ ≤ 1`. -/
theorem le_mul_rpow_mul_rpow_of_le_of_le {P K a e c r θ : ℝ} (hP : 0 ≤ P)
    (ha : 0 < a) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (h₁ : P ≤ K * a ^ e)
    (h₂ : P ≤ K * a ^ (e - c) * r) : P ≤ K * a ^ (e - c * θ) * r ^ θ := by
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left (hP.trans h₁) (rpow_pos_of_pos ha e)
  rcases hK.eq_or_lt with rfl | hKpos
  · simpa using h₁
  have hr : 0 ≤ r := nonneg_of_mul_nonneg_right (hP.trans h₂) (by positivity)
  calc P ≤ (K * a ^ e) ^ (1 - θ) * (K * (a ^ (e - c) * r)) ^ θ := by
        simpa [sub_sub_cancel, mul_assoc] using
          le_rpow_mul_rpow_of_le_of_le hP h₁ h₂ (sub_nonneg.2 hθ₁) (by linarith)
    _ = K * ((a ^ e) ^ (1 - θ) * (a ^ (e - c)) ^ θ) * r ^ θ := by
        rw [mul_rpow_mul_mul_rpow_of_add_eq_one hK (sub_add_cancel 1 θ),
          mul_rpow (rpow_nonneg ha.le _) hr]
        ring
    _ = K * a ^ (e - c * θ) * r ^ θ := by
        rw [← rpow_mul ha.le, ← rpow_mul ha.le, ← rpow_add ha]
        ring_nf

/-- **Balancing a geometric mean.** Given `a, b > 0` and `(1 - θ) r₀ + θ r₁ = 1`, some `c > 0`
satisfies `c ^ θ a = m ^ r₀` and `c ^ (θ - 1) b = m ^ r₁` for the geometric mean
`m = a ^ (1 - θ) b ^ θ`. -/
theorem exists_rpow_mul_eq_geomMean_rpow {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    {r₀ r₁ : ℝ} (hr : (1 - θ) * r₀ + θ * r₁ = 1) :
    ∃ c : ℝ, 0 < c ∧ c ^ θ * a = (a ^ (1 - θ) * b ^ θ) ^ r₀ ∧
      c ^ (θ - 1) * b = (a ^ (1 - θ) * b ^ θ) ^ r₁ := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · have hr₀ : r₀ = 1 := by linarith
    refine ⟨b / a ^ r₁, by positivity, ?_, ?_⟩
    · simp [hr₀]
    · simp only [zero_sub, rpow_neg_one, inv_div, sub_zero, rpow_one, rpow_zero, mul_one]
      exact div_mul_cancel₀ _ hb.ne'
  set m := a ^ (1 - θ) * b ^ θ with hm_def
  have hm : 0 < m := by positivity
  have hlog : log m = (1 - θ) * log a + θ * log b := by
    rw [hm_def, log_mul (by positivity) (by positivity), log_rpow ha, log_rpow hb]
  -- Take `c = exp ((r₀ log m - log a) / θ)`.
  set c := exp ((r₀ * log m - log a) / θ)
  have hc : 0 < c := exp_pos _
  refine ⟨c, hc, ?_, ?_⟩
  · rw [rpow_def_of_pos hc, log_exp, rpow_def_of_pos hm, ← exp_log ha, ← exp_add, log_exp]
    congr 1
    field_simp
    ring
  · rw [rpow_def_of_pos hc, log_exp, rpow_def_of_pos hm, ← exp_log hb, ← exp_add]
    congr 1
    field_simp
    linear_combination (-log m) * hr - hlog

/-- **Splitting a power bound.** If `s ^ p u ≤ M` with `s, u ≥ 0`, then
`s ^ (p θ) u ≤ M ^ θ u ^ (1 - θ)` for every `θ ≥ 0`: write `s ^ (p θ) u` as
`(s ^ p u) ^ θ u ^ (1 - θ)`. -/
theorem rpow_mul_mul_le_rpow_mul_rpow {s u M p θ : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hθ : 0 ≤ θ)
    (hM : s ^ p * u ≤ M) : s ^ (p * θ) * u ≤ M ^ θ * u ^ (1 - θ) := by
  calc s ^ (p * θ) * u = (u * s ^ p) ^ θ * (u * 1) ^ (1 - θ) := by
        rw [mul_rpow_mul_mul_rpow_of_add_eq_one hu (add_sub_cancel θ 1), one_rpow,
          mul_one ((s ^ p) ^ θ), rpow_mul hs, mul_comm u]
    _ ≤ M ^ θ * u ^ (1 - θ) := by
        rw [mul_comm u (s ^ p), mul_one u]
        gcongr

/-- For `a, C, I ≥ 0` and `q > 0`, `a ≤ C * I ^ (1 / q)` if and only if `a ^ q ≤ C ^ q * I`. -/
theorem le_mul_rpow_one_div_iff {a C I q : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hI : 0 ≤ I)
    (hq : 0 < q) : a ≤ C * I ^ (1 / q) ↔ a ^ q ≤ C ^ q * I := by
  rw [← rpow_le_rpow_iff ha (by positivity) hq, mul_rpow hC (by positivity), one_div,
    rpow_inv_rpow hI hq.ne']

/-- For `0 < ε` and `p < 0`, arbitrarily large `R'` satisfy `M * R' ^ p < ε`. -/
theorem exists_le_mul_rpow_lt_of_neg {M ε p : ℝ} (R : ℝ) (hε : 0 < ε) (hp : p < 0) :
    ∃ R', R ≤ R' ∧ M * R' ^ p < ε := by
  have h := (tendsto_rpow_neg_atTop (neg_pos.2 hp)).const_mul M
  rw [mul_zero] at h
  simp only [neg_neg] at h
  exact ((Filter.eventually_ge_atTop R).and (h.eventually_lt_const hε)).exists

/-- For every `K`, every `ε > 0` and every nonzero exponent `δ`, some `r > 0` has
`K * r ^ δ < ε`: small `r` when `δ > 0`, large `r` when `δ < 0`. -/
theorem exists_pos_mul_rpow_lt (K : ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ≠ 0) :
    ∃ r, 0 < r ∧ K * r ^ δ < ε := by
  rcases le_or_gt K 0 with hK | hK
  · exact ⟨1, one_pos, by rw [one_rpow, mul_one]; linarith⟩
  -- For `K > 0`, the radius `r = (ε / (2 K)) ^ δ⁻¹` has `K * r ^ δ = ε / 2`.
  refine ⟨(ε / (2 * K)) ^ δ⁻¹, by positivity, ?_⟩
  rw [rpow_inv_rpow (by positivity) hδ]
  field_simp
  linarith

open scoped ENNReal in
/-- An extended nonnegative real bounded by `K * r ^ s` for every `r > 0`, with `s ≠ 0`, is zero:
let `r` tend to `0` when `s > 0` and to `∞` when `s < 0`. -/
theorem _root_.ENNReal.eq_zero_of_forall_le_ofReal_mul_rpow {x : ℝ≥0∞} {K s : ℝ} (hs : s ≠ 0)
    (h : ∀ r : ℝ, 0 < r → x ≤ ENNReal.ofReal (K * r ^ s)) : x = 0 := by
  by_contra hx
  have hx' : x ≠ ∞ := ((h 1 one_pos).trans_lt ENNReal.ofReal_lt_top).ne
  have hpos : 0 < x.toReal := ENNReal.toReal_pos hx hx'
  obtain ⟨r, hr, hlt⟩ := exists_pos_mul_rpow_lt K hpos hs
  rw [← ENNReal.ofReal_lt_ofReal_iff hpos, ENNReal.ofReal_toReal hx'] at hlt
  exact hlt.not_ge (h r hr)

/-- If `0 < R' ≤ T`, `x ≤ T` and `S + 1 ≤ 0`, then `T ^ S * x ≤ R' ^ (S + 1)`: the bound
`T ^ S * x ≤ T ^ (S + 1)` followed by antitonicity of `r ↦ r ^ (S + 1)` for a nonpositive
exponent. -/
theorem rpow_mul_le_rpow_add_one {T S R' x : ℝ} (hR' : 0 < R') (hTR' : R' ≤ T)
    (hS1 : S + 1 ≤ 0) (hx : x ≤ T) : T ^ S * x ≤ R' ^ (S + 1) :=
  have hT : 0 < T := hR'.trans_le hTR'
  calc T ^ S * x ≤ T ^ S * T := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = T ^ (S + 1) := (rpow_add_one hT.ne' S).symm
    _ ≤ R' ^ (S + 1) := rpow_le_rpow_of_nonpos hR' hTR' hS1

/-- The limit of the ratio `D ^ n / (n ω (D ^ n - ρ ^ n))` as `D → ∞` is `(n ω)⁻¹`, for every
natural `n` and real `ω`, `ρ` (at `n = 0` both sides vanish). -/
theorem tendsto_pow_div_mul_sub_pow_atTop (n : ℕ) (ω ρ : ℝ) :
    Tendsto (fun D : ℝ => D ^ n / (n * ω * (D ^ n - ρ ^ n))) atTop (𝓝 ((n * ω)⁻¹)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have h₁ : Tendsto (fun D : ℝ => (ρ / D) ^ n) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := ρ)).div_atTop tendsto_id).pow n
    rwa [zero_pow hn0] at h
  have h₂ := (tendsto_const_nhds (x := (n * ω)⁻¹)).mul
    ((tendsto_const_nhds (x := (1 : ℝ)).sub h₁).inv₀ (by norm_num))
  rw [sub_zero, inv_one, mul_one] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_gt_atTop |ρ|] with D hD
  have hD0 : 0 < D := (abs_nonneg ρ).trans_lt hD
  have hDρ : D ^ n - ρ ^ n ≠ 0 := by
    have : ρ ^ n < D ^ n :=
      (le_abs_self _).trans_lt (by rw [abs_pow]; exact pow_lt_pow_left₀ hD (abs_nonneg ρ) hn0)
    exact (sub_pos.2 this).ne'
  rw [div_pow, one_sub_div (pow_pos hD0 n).ne', inv_div]
  field_simp

/-- Since `ρ ^ γ = ρ ^ (γ - β) ρ ^ β` for `0 < ρ`, a bound `ρ ^ (γ - β) ≤ R₁ ^ (γ - β)` gives
`ρ ^ γ ≤ R₁ ^ (γ - β) ρ ^ β`, trading the power `γ` of `ρ` for the power `β`. The bound holds,
for instance, when `ρ ≤ R₁` and `β ≤ γ` (by `Real.rpow_le_rpow`), or when `0 < R₁ ≤ ρ` and `γ ≤ β`
(by `Real.rpow_le_rpow_of_nonpos`). -/
theorem rpow_le_rpow_sub_mul_rpow {ρ R₁ β γ : ℝ} (hρ : 0 < ρ)
    (h : ρ ^ (γ - β) ≤ R₁ ^ (γ - β)) : ρ ^ γ ≤ R₁ ^ (γ - β) * ρ ^ β :=
  calc ρ ^ γ = ρ ^ (γ - β) * ρ ^ β := by rw [← rpow_add hρ, sub_add_cancel]
    _ ≤ R₁ ^ (γ - β) * ρ ^ β := by gcongr

/-- Trading `a` orders in a scaled exponent: `x ^ ((s - a) t) x ^ (a t) = x ^ (s t)` for
`0 < x`. -/
theorem rpow_sub_mul_mul_rpow_mul {x : ℝ} (hx : 0 < x) (s a t : ℝ) :
    x ^ ((s - a) * t) * x ^ (a * t) = x ^ (s * t) := by
  rw [← rpow_add hx, ← add_mul, sub_add_cancel]

/-- Trading `a` orders in a natural-number scaled exponent:
`(x ^ (s - a)) ^ n x ^ (a n) = x ^ (s n)` for `0 < x`. -/
theorem rpow_sub_pow_mul_rpow_mul_natCast {x : ℝ} (hx : 0 < x) (s a : ℝ) (n : ℕ) :
    (x ^ (s - a)) ^ n * x ^ (a * n) = x ^ (s * n) := by
  rw [← rpow_mul_natCast hx.le, rpow_sub_mul_mul_rpow_mul hx]

/-- Exponents of a positive real add along a chain: `x ^ (b - a) x ^ (c - b) = x ^ (c - a)` for
`0 < x`. -/
theorem rpow_sub_mul_rpow_sub {x : ℝ} (hx : 0 < x) (a b c : ℝ) :
    x ^ (b - a) * x ^ (c - b) = x ^ (c - a) := by
  rw [← rpow_add hx, sub_add_sub_cancel']

/-- A natural power whose exponent is a natural difference `n - j` with `j ≤ n` is the real power
with exponent `(n : ℝ) - j`. -/
theorem pow_sub_eq_rpow_sub (x : ℝ) {j n : ℕ} (hjn : j ≤ n) : x ^ (n - j) = x ^ ((n : ℝ) - j) := by
  rw [← rpow_natCast, Nat.cast_sub hjn]

/-- Splitting a negative exponent into a natural and a real part:
`x ^ (-(n + a)) = x⁻¹ ^ n x ^ (-a)` for `x ≠ 0`. -/
theorem rpow_neg_natCast_add {x : ℝ} (hx : x ≠ 0) (n : ℕ) (a : ℝ) :
    x ^ (-((n : ℝ) + a)) = x⁻¹ ^ n * x ^ (-a) := by
  rw [neg_add, add_comm, ← sub_eq_add_neg, rpow_sub_natCast hx, div_eq_mul_inv, ← inv_pow, mul_comm]

/-- A natural power cancels against the same part of a negative exponent:
`x ^ k x ^ (-(a + k)) = x ^ (-a)` for `x ≠ 0`. -/
theorem pow_mul_rpow_neg_add {x : ℝ} (hx : x ≠ 0) (a : ℝ) (k : ℕ) :
    x ^ k * x ^ (-(a + k)) = x ^ (-a) := by
  rw [show -a = -(a + k) + k by ring, rpow_add_natCast hx, mul_comm]

/-- For `x ≠ 0` and natural numbers `a ≤ b`, `(x ^ a / x ^ b) ^ M = x ^ (-(M |b - a|))`. -/
theorem pow_div_pow_pow_eq_rpow_of_le {x : ℝ} (hx : x ≠ 0) {a b : ℕ} (hab : a ≤ b) (M : ℕ) :
    (x ^ a / x ^ b) ^ M = x ^ (-(M * |(b : ℝ) - a|)) := by
  rw [abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hab)), ← Nat.cast_sub hab, ← Nat.cast_mul,
    rpow_neg_natCast_eq_inv_pow, mul_comm M, pow_mul, ← inv_pow, ← inv_pow, inv_pow_sub₀ hx hab,
    div_eq_inv_mul]

/-- If `a * b ≤ K` and `t⁻¹ ≤ c * b ^ q` with `a, b ≥ 0`, `t > 0` and `q ≥ 0`, then
`a ^ q ≤ K ^ q * c * t`. -/
theorem rpow_le_mul_of_mul_le_of_inv_le {a b K c t q : ℝ} (hq : 0 ≤ q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * b ≤ K) (hx : t⁻¹ ≤ c * b ^ q) (ht : 0 < t) :
    a ^ q ≤ K ^ q * c * t := by
  have hc : 0 ≤ c := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_le.1 hc).le (rpow_nonneg hb q)
    linarith [inv_pos.2 ht]
  have hone : 1 ≤ c * b ^ q * t := by
    rw [← inv_mul_cancel₀ ht.ne']
    exact mul_le_mul_of_nonneg_right hx ht.le
  calc a ^ q ≤ a ^ q * (c * b ^ q * t) := le_mul_of_one_le_right (by positivity) hone
    _ = (a * b) ^ q * (c * t) := by
        rw [mul_rpow ha hb]
        ring
    _ ≤ K ^ q * (c * t) := by gcongr
    _ = K ^ q * c * t := by ring

/-- Rescaling a power law: if `X ≤ N` and `C = C₀ N / R ^ α / 2`, then
`C₀ (r / R) ^ α X ≤ 2 (C r ^ α)` for `r ≥ 0`, `R ≥ 0` and `C₀ ≥ 0`. -/
theorem mul_rpow_div_mul_le_two_mul {α C₀ N R r X C : ℝ} (hC₀ : 0 ≤ C₀) (hr : 0 ≤ r)
    (hR : 0 ≤ R) (hX : X ≤ N) (hC : C = C₀ * N / R ^ α / 2) :
    C₀ * (r / R) ^ α * X ≤ 2 * (C * r ^ α) := by
  rcases hR.eq_or_lt with rfl | hR
  · rcases eq_or_ne α 0 with rfl | hα
    · simp only [rpow_zero, mul_one, div_one] at hC ⊢
      rw [hC]
      linarith [mul_le_mul_of_nonneg_left hX hC₀]
    · simp [hC, zero_rpow hα]
  calc _ ≤ C₀ * (r / R) ^ α * N := by gcongr
    _ = 2 * (C * r ^ α) := by rw [hC, div_rpow hr hR.le]; field_simp

/-- If `d ^ 2 * x ^ 2 ≤ B * d ^ (2 * β)` with `d > 0`, then `x ≤ √B * d ^ (β - 1)`. -/
theorem le_sqrt_mul_rpow_sub_one_of_sq_le {x d B β : ℝ} (hd : 0 < d)
    (h : d ^ 2 * x ^ 2 ≤ B * d ^ (2 * β)) : x ≤ sqrt B * d ^ (β - 1) := by
  have hsq : (d * x) ^ 2 ≤ B * (d ^ β) ^ 2 := by
    have hp : d ^ (2 * β) = (d ^ β) ^ 2 := by
      simpa only [Nat.cast_ofNat, mul_comm] using rpow_mul_natCast hd.le β 2
    rwa [hp, ← mul_pow] at h
  have h' : d * x ≤ sqrt B * d ^ β := (le_sqrt_of_sq_le hsq).trans_eq
    (by rw [sqrt_mul_sq, abs_of_nonneg (rpow_nonneg hd.le β)])
  rw [rpow_sub_one hd.ne', ← mul_div_assoc, le_div_iff₀ hd]
  linarith

/-- **Power decay of a quantity from power decay of an energy.** Suppose `E r ≤ A * r ^ (2 * β)`
for `0 < r < R / 2`, with `β > 0`. Then for every threshold `δ > 0` there are `0 < ε < R / 2`
and `B` such that for `0 < d < ε` the energy `E (2 * d)` is below `δ`, and every `x` with
`d ^ 2 * x ^ 2 ≤ K * E (2 * d)` satisfies `x ≤ √B * d ^ (β - 1)`. This turns energy decay and a
small-energy mean-value inequality on the disc of radius `2 * d` into a pointwise power bound. -/
theorem exists_pos_le_sqrt_mul_rpow_sub_one_of_le_mul_rpow {E : ℝ → ℝ} {R A K δ β : ℝ}
    (hR : 0 < R) (hK : 0 ≤ K) (hβ : 0 < β) (hδ : 0 < δ)
    (hpower : ∀ r ∈ Set.Ioo 0 (R / 2), E r ≤ A * r ^ (2 * β)) :
    ∃ ε > 0, ε < R / 2 ∧ ∃ B, ∀ d ∈ Set.Ioo 0 ε, E (2 * d) < δ ∧
      ∀ x, d ^ 2 * x ^ 2 ≤ K * E (2 * d) → x ≤ √B * d ^ (β - 1) := by
  -- Choose a radius on which the energy bound at the doubled radius is below `δ`.
  have ht : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul 2
  have hlim : Tendsto (fun r : ℝ ↦ A * (2 * r) ^ (2 * β)) (𝓝 0) (𝓝 0) := by
    simpa [zero_rpow (by positivity : 2 * β ≠ 0)] using
      (ht.rpow_const_nhds_zero (by positivity : 0 < 2 * β)).const_mul A
  obtain ⟨η, hη, hηbound⟩ := Metric.eventually_nhds_iff.mp (hlim.eventually (gt_mem_nhds hδ))
  refine ⟨min η (R / 4), lt_min hη (by positivity), (min_le_right _ _).trans_lt (by linarith),
    K * A * 2 ^ (2 * β), fun d hd ↦ ?_⟩
  have hpow := hpower (2 * d) ⟨by linarith [hd.1], by linarith [hd.2.trans_le (min_le_right _ _)]⟩
  have hsmall : A * (2 * d) ^ (2 * β) < δ := hηbound (by
    rw [dist_eq, sub_zero, abs_of_pos hd.1]
    exact hd.2.trans_le (min_le_left _ _))
  refine ⟨hpow.trans_lt hsmall, fun x hx ↦ le_sqrt_mul_rpow_sub_one_of_sq_le hd.1 ?_⟩
  have h := hx.trans (mul_le_mul_of_nonneg_left hpow hK)
  rw [mul_rpow (by norm_num) hd.1.le] at h
  linarith

/-- If `x ^ r ≤ (r - 1) y ^ r + z ^ r` for `1 ≤ r` and nonnegative `y`, `z`, both at most `n`,
then `x ≤ r ^ r⁻¹ n`. This turns the `Lʳ` trace inequality into a bound with constant
`r ^ r⁻¹` by the Sobolev norm. -/
theorem le_rpow_inv_mul_of_rpow_le {r x y z n : ℝ} (hr : 1 ≤ r) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hyn : y ≤ n) (hzn : z ≤ n) (h : x ^ r ≤ (r - 1) * y ^ r + z ^ r) :
    x ≤ r ^ r⁻¹ * n := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hn : 0 ≤ n := hy.trans hyn
  -- A negative `x` is below the nonnegative right side.
  rcases lt_or_ge x 0 with hx | hx
  · exact hx.le.trans (by positivity)
  have h1 : y ^ r ≤ n ^ r := rpow_le_rpow hy hyn hr0.le
  have h2 : z ^ r ≤ n ^ r := rpow_le_rpow hz hzn hr0.le
  rw [← rpow_le_rpow_iff hx (by positivity) hr0, mul_rpow (by positivity) hn,
    rpow_inv_rpow hr0.le hr0.ne']
  nlinarith [sub_nonneg.2 hr]

/-- Move a positive power from a nonnegative left side to the right while keeping a
nonnegative coefficient `c` outside the power. -/
theorem rpow_inv_le_mul_iff {x c y r : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hr : 0 < r) : x ^ r⁻¹ ≤ c ^ r⁻¹ * y ↔ x ≤ c * y ^ r := by
  calc
    x ^ r⁻¹ ≤ c ^ r⁻¹ * y ↔ x ≤ (c ^ r⁻¹ * y) ^ r :=
      rpow_inv_le_iff_of_pos hx (mul_nonneg (rpow_nonneg hc _) hy) hr
    _ ↔ x ≤ c * y ^ r := by rw [mul_rpow (rpow_nonneg hc _) hy, rpow_inv_rpow hc hr.ne']

/-- On `(0, ∞)`, every real power `u ↦ u ^ t` is quasiconvex: monotone for `t ≥ 0` and antitone
for `t ≤ 0`. -/
theorem quasiconvexOn_rpow_Ioi (t : ℝ) : QuasiconvexOn ℝ (Set.Ioi 0) fun u : ℝ ↦ u ^ t := by
  rcases le_total 0 t with ht | ht
  · exact ((monotoneOn_rpow_Ici_of_exponent_nonneg ht).mono Set.Ioi_subset_Ici_self).quasiconvexOn
      (convex_Ioi 0)
  · exact (antitoneOn_rpow_Ioi_of_exponent_nonpos ht).quasiconvexOn (convex_Ioi 0)

/-- For `0 ≤ q`, the function `t ↦ (max t 0) ^ q` is monotone. -/
theorem monotone_max_zero_rpow {q : ℝ} (hq : 0 ≤ q) : Monotone fun t : ℝ ↦ max t 0 ^ q :=
  (monotoneOn_rpow_Ici_of_exponent_nonneg hq).comp_sup_right

/-- For `1 ≤ q`, the function `t ↦ (max t 0) ^ q` is convex, as the composition of the convex
function `t ↦ max t 0` with the monotone convex function `t ↦ t ^ q` on `[0, ∞)`. -/
theorem convexOn_max_zero_rpow {q : ℝ} (hq : 1 ≤ q) :
    ConvexOn ℝ Set.univ fun t : ℝ ↦ max t 0 ^ q :=
  (convexOn_rpow hq).comp_of_mapsTo ((convexOn_id convex_univ).sup (convexOn_const 0 convex_univ))
    (monotoneOn_rpow_Ici_of_exponent_nonneg (zero_le_one.trans hq)) fun t _ ↦ le_max_right t 0

/-- Lower bound for a geometric sum: `(q : ℝ) * x ^ (((q : ℝ) - 1) / 2) ≤ ∑ j : Fin q, x ^ (j : ℕ)`
for every `q : ℕ` and `0 ≤ x`. -/
theorem natCast_mul_rpow_sub_one_div_two_le_sum_pow (x : ℝ) (hx : 0 ≤ x) (q : ℕ) :
    (q : ℝ) * x ^ (((q : ℝ) - 1) / 2) ≤ ∑ j : Fin q, x ^ (j : ℕ) := by
  rcases q with _ | q
  · simp
  have hq_sub : ((q + 1 : ℕ) : ℝ) - 1 = q := by push_cast; ring
  rw [hq_sub]
  rcases hx.eq_or_lt with rfl | hx
  · rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · have hne : (q : ℝ) / 2 ≠ 0 := by positivity
      rw [zero_rpow hne, mul_zero]
      exact Finset.sum_nonneg fun _ _ ↦ pow_nonneg le_rfl _
  have hpair (j : Fin (q + 1)) :
      2 * x ^ ((q : ℝ) / 2) ≤ x ^ (j : ℕ) + x ^ (j.rev : ℕ) := by
    have hmul : x ^ ((j : ℝ) / 2) * x ^ ((j.rev : ℝ) / 2) = x ^ ((q : ℝ) / 2) := by
      rw [← rpow_add hx]
      congr 1
      have hcast : (j : ℝ) + (j.rev : ℝ) = q := by
        rw [← Nat.cast_add, j.add_rev_cast]
      linarith
    rw [← hmul, ← mul_assoc]
    refine (two_mul_le_add_sq _ _).trans_eq ?_
    simp only [rpow_div_two_sq hx.le, rpow_natCast]
  have h2sum :
      2 * (((q + 1 : ℕ) : ℝ) * x ^ ((q : ℝ) / 2)) ≤ 2 * ∑ j : Fin (q + 1), x ^ (j : ℕ) := by
    calc 2 * (((q + 1 : ℕ) : ℝ) * x ^ ((q : ℝ) / 2))
        = ∑ _j : Fin (q + 1), 2 * x ^ ((q : ℝ) / 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ j : Fin (q + 1), (x ^ (j : ℕ) + x ^ (j.rev : ℕ)) :=
          Finset.sum_le_sum fun j _ ↦ hpair j
      _ = ∑ j : Fin (q + 1), x ^ (j : ℕ) + ∑ j : Fin (q + 1), x ^ (j.rev : ℕ) :=
          Finset.sum_add_distrib
      _ = 2 * ∑ j : Fin (q + 1), x ^ (j : ℕ) := by
          rw [Fintype.sum_bijective Fin.rev Fin.rev_bijective (fun j ↦ x ^ (j.rev : ℕ))
            (fun j ↦ x ^ (j : ℕ)) (fun _ ↦ rfl), two_mul]
  linarith

/-- `t ^ (s - 2) * t ^ 2 = t ^ s` after multiplication by `s`, for every real `t`. The factor is
needed only for `t = 0` and `s = 0`, where the two sides without it are `0` and `1`. -/
theorem mul_rpow_sub_two_mul_sq (s t : ℝ) : s * (t ^ (s - 2) * t ^ 2) = s * t ^ s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.zero_rpow hs]
  rw [← Real.rpow_add_natCast ht, Nat.cast_ofNat, sub_add_cancel]

/-- For every real `p`, `(1 - 1/p) ^ (-p) = (p / (p - 1)) ^ p`. These are the two usual forms of the
constant in Hardy's inequality. -/
theorem one_sub_inv_rpow_neg (p : ℝ) : (1 - p⁻¹) ^ (-p) = (p / (p - 1)) ^ p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [rpow_neg_eq_inv_rpow, ← one_div p, one_sub_div hp, inv_div]

end Real

/-- Real powers `g i ^ f i` with finitely supported exponents `f` have finite multiplicative
support. -/
theorem Function.HasFiniteSupport.hasFiniteMulSupport_fun_rpow {α : Type*} (g : α → ℝ)
    {f : α → ℝ} (hf : f.HasFiniteSupport) : (fun i ↦ g i ^ f i).HasFiniteMulSupport :=
  hf.subset fun i hi h ↦ hi (by simp [h])

/-- A positive real raised to a `finsum` is the `finprod` of the powers; if `f` has infinite
support, both sides equal `1`. -/
theorem Real.rpow_finsum_of_pos {α : Type*} {a : ℝ} (ha : 0 < a) (f : α → ℝ) :
    a ^ (∑ᶠ i, f i) = ∏ᶠ i, a ^ f i := by
  by_cases hf : f.HasFiniteSupport
  · rw [finsum_eq_sum f hf, finprod_eq_prod_of_mulSupport_subset _ (s := hf.toFinset)
      fun i hi ↦ hf.mem_toFinset.mpr fun h ↦ hi (by simp [h]), Real.rpow_sum_of_pos ha]
  · rw [finsum_of_infinite_support hf, Real.rpow_zero]
    rcases eq_or_ne a 1 with rfl | ha1
    · simp
    refine (finprod_of_infinite_mulSupport fun h ↦ hf (h.subset fun i hi h1 ↦ hi ?_)).symm
    rwa [← Real.rpow_right_inj ha ha1, Real.rpow_zero]

open scoped NNReal in
/-- A real power of a `finprod` of nonnegative reals is the `finprod` of the powers, the
real-exponent form of `finprod_pow`; if `f` has infinite multiplicative support, both sides equal
`1`. -/
theorem Real.finprod_rpow {α : Type*} {f : α → ℝ} (h0 : ∀ i, 0 ≤ f i) (r : ℝ) :
    (∏ᶠ i, f i) ^ r = ∏ᶠ i, f i ^ r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  lift f to α → ℝ≥0 using h0
  have h₁ := NNReal.toRealHom.toMonoidHom.map_finprod_of_injective NNReal.coe_injective f
  have h₂ := (NNReal.toRealHom.toMonoidHom.comp (NNReal.rpowMonoidHom r)).map_finprod_of_injective
    (NNReal.coe_injective.comp (NNReal.rpow_left_injective hr)) f
  simp only [MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    NNReal.coe_toRealHom, NNReal.rpowMonoidHom_apply, NNReal.coe_rpow] at h₁ h₂
  simpa only [← h₁] using h₂

/-- `(∏ i ∈ s, a i ^ n) ^ z = ∏ i ∈ s, a i ^ (n * z)` for a family `a` that is nonnegative on `s`,
a natural number `n` and a real exponent `z`. -/
theorem Real.finsetProd_pow_rpow {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i)
    (n : ℕ) (z : ℝ) : (∏ i ∈ s, a i ^ n) ^ z = ∏ i ∈ s, a i ^ (n * z) := by
  rw [← Real.finsetProd_rpow s _ fun i hi ↦ pow_nonneg (ha i hi) n]
  exact Finset.prod_congr rfl fun i hi ↦ (Real.rpow_natCast_mul (ha i hi) n z).symm

/-- Raising a finitely supported product of natural powers `∏ᵢ cᵢ ^ μᵢ` of nonnegative reals to a
real exponent `a` raises each base `cᵢ` to `a`. -/
theorem Finsupp.prod_pow_rpow {σ : Type*} (μ : σ →₀ ℕ) {c : σ → ℝ}
    (hc : ∀ i ∈ μ.support, 0 ≤ c i) (a : ℝ) :
    (μ.prod (c · ^ ·)) ^ a = μ.prod fun i k ↦ (c i ^ a) ^ k := by
  rw [Finsupp.prod, Finsupp.prod,
    ← Real.finsetProd_rpow _ _ fun i hi ↦ pow_nonneg (hc i hi) _]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (hc i hi),
    ← Real.rpow_mul (hc i hi), mul_comm]

open scoped Real in
/-- Write the square root of `2^(n-1)` using natural powers, including when `n = 0`. -/
theorem Nat.sqrt_two_rpow_natCast_sub_one (n : ℕ) :
    √(2 ^ ((n : ℝ) - 1)) = √2 ^ (n + 1) / 2 := by
  have h : (2 : ℝ) ^ ((n : ℝ) - 1) = (√2 ^ (n + 1) / 2) ^ 2 := by
    rw [div_pow, ← pow_mul, mul_comm (n + 1), pow_mul, Real.sq_sqrt zero_le_two,
      Real.rpow_sub_one two_ne_zero, Real.rpow_natCast]
    ring
  rw [h, Real.sqrt_sq (by positivity)]

/-! ### Two-sided exponential decay -/

namespace TauCeti

/-- **Rapid decay of the two-sided real exponential.** For any positive real rate `a`,
`exp (-(a * |x|))` is little-o of `|x| ^ s` at `cocompact ℝ`, for every real exponent `s`.

Adapted from `ForTauCeti/Analysis/Fourier/ExponentialAbs.lean` in
[AIQ-Kitware/aiq-dkps-formalization](https://github.com/AIQ-Kitware/aiq-dkps-formalization)
(Apache-2.0; copyright 2026 Kitware, Inc.; authors Jon Crall and GPT 5.6 High). -/
theorem exp_neg_mul_abs_isLittleO_abs_rpow_cocompact {a : ℝ} (ha : 0 < a) (s : ℝ) :
    (fun x : ℝ => Real.exp (-(a * |x|))) =o[cocompact ℝ]
      (fun x : ℝ => |x| ^ s) := by
  simpa only [Function.comp_def, Real.norm_eq_abs, neg_mul] using
    (isLittleO_exp_neg_mul_rpow_atTop ha s).comp_tendsto
      (tendsto_norm_cocompact_atTop (E := ℝ))

/-- For `x ≥ 1` and `0 ≤ q ≤ 1`, if `k ≥ B * log x` then `x^d * q^k` is
at most `x^e` for any `e ≥ d + B * log q`. -/
theorem rpow_mul_pow_le_rpow_of_log_le {x q B d e : ℝ} {k : ℕ} (hx : 1 ≤ x)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hk : B * Real.log x ≤ k) (he : d + B * Real.log q ≤ e) :
    x ^ d * q ^ k ≤ x ^ e := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  rcases hq.eq_or_lt with rfl | hq
  · rw [Real.log_zero, mul_zero, add_zero] at he
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa using Real.rpow_le_rpow_of_exponent_le hx he
    · rw [zero_pow hk0, mul_zero]
      exact Real.rpow_nonneg hx₀.le e
  have hlog := Real.log_nonneg hx
  have hqlog := Real.log_nonpos hq.le hq'
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hx₀, Real.rpow_def_of_pos hq,
    ← Real.exp_add, Real.rpow_def_of_pos hx₀, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonpos_right hk hqlog, mul_le_mul_of_nonneg_right he hlog]

/-- A real power is continuous on any set avoiding zero, or on any set if the exponent
is nonnegative. -/
theorem continuousOn_rpow_const {s : Set ℝ} {p : ℝ} (h : 0 ∉ s ∨ 0 ≤ p) :
    ContinuousOn (fun x : ℝ ↦ x ^ p) s :=
  continuousOn_id.rpow_const fun _ hx ↦ h.imp_left fun h0 he ↦ h0 (he ▸ hx)

/-- Continuity on `(0, ∞)` of a power-weighted composition `t ↦ t ^ q * g (c * t ^ p + φ)`
for any continuous function `g : ℝ → ℝ`. -/
theorem continuousOn_rpow_mul_comp_add {c p q φ : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    ContinuousOn (fun t : ℝ ↦ t ^ q * g (c * t ^ p + φ)) (Set.Ioi 0) :=
  (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl (Set.mem_Ioi.mp ht).ne').mul
    (hg.comp_continuousOn ((continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl (Set.mem_Ioi.mp ht).ne')).add
      continuousOn_const))

/-- The truncated cusp `min (‖x‖ ^ a) 1` has absolute value at most `1`. -/
theorem abs_min_norm_rpow_one_le_one {E : Type*} [SeminormedAddGroup E] (a : ℝ) (x : E) :
    |min (‖x‖ ^ a) 1| ≤ 1 := by
  rw [abs_of_nonneg (le_min (by positivity) zero_le_one)]
  exact min_le_right _ _

/-- For `x ≠ 0` in a normed group, the truncated power `max ‖x‖ ‖y‖ ^ p` is positive. -/
theorem max_norm_rpow_pos {E : Type*} [NormedAddGroup E] {x : E} (hx : x ≠ 0) (p : ℝ) (y : E) :
    0 < max ‖x‖ ‖y‖ ^ p :=
  Real.rpow_pos_of_pos ((norm_pos_iff.2 hx).trans_le (le_max_left _ _)) p

/-- For `x ≠ 0` in a normed group, the truncated power `y ↦ max ‖x‖ ‖y‖ ^ p` is continuous. -/
theorem continuous_max_norm_rpow {E : Type*} [NormedAddGroup E] {x : E} (hx : x ≠ 0) (p : ℝ) :
    Continuous fun y : E ↦ max ‖x‖ ‖y‖ ^ p :=
  (continuous_const.max continuous_norm).rpow_const fun _ ↦
    Or.inl ((norm_pos_iff.2 hx).trans_le (le_max_left _ _)).ne'

/-- A single power `P c ^ a`, `a ≠ 0`, with `P ≥ 0`, has infimum `0` on `(0, ∞)`: the power
`c ↦ c ^ a` maps `(0, ∞)` onto itself. -/
theorem isGLB_mul_rpow_of_ne_zero {P a : ℝ} (ha : a ≠ 0) (hP : 0 ≤ P) :
    IsGLB ((fun c ↦ P * c ^ a) '' Set.Ioi 0) 0 := by
  have himg : (fun c : ℝ ↦ c ^ a) '' Set.Ioi 0 = Set.Ioi 0 := by
    refine Set.Subset.antisymm ?_ fun y (hy : 0 < y) ↦ ⟨y ^ a⁻¹, Real.rpow_pos_of_pos hy _, ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact Real.rpow_pos_of_pos hc a
    · exact Real.rpow_inv_rpow hy.le ha
  have h := (isGLB_Ioi (a := (0 : ℝ))).mul_left hP
  rwa [← himg, Set.image_image, mul_zero] at h

/-- For `u ≤ 0`, `a ≥ 0`, `B ≥ 0` and `e > 0`, the infimum of `a c ^ u` over the scales `c > 0`
with `B c ≤ e` is `a (B / e) ^ (-u)`. For `B > 0` it is attained at the largest admissible scale
`c = e / B`; for `B = 0` every scale is admissible and the infimum is approached as `c → ∞`
(or attained everywhere when `u = 0`). -/
theorem isGLB_mul_rpow_of_mul_le {a u B e : ℝ} (ha : 0 ≤ a) (hu : u ≤ 0) (hB : 0 ≤ B)
    (he : 0 < e) :
    IsGLB ((fun c ↦ a * c ^ u) '' {c | 0 < c ∧ B * c ≤ e}) (a * (B / e) ^ (-u)) := by
  rcases hu.eq_or_lt with rfl | hu
  · have hne : ({c : ℝ | 0 < c ∧ B * c ≤ e}).Nonempty := by
      refine ⟨e / (B + 1), by positivity, ?_⟩
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have himg : (fun c : ℝ ↦ a * c ^ (0 : ℝ)) '' {c | 0 < c ∧ B * c ≤ e} = {a} := by
      ext y
      simp [hne, eq_comm]
    rw [himg, neg_zero, Real.rpow_zero, mul_one]
    exact isGLB_singleton
  rcases hB.eq_or_lt with rfl | hB
  · have hS : {c : ℝ | 0 < c ∧ 0 * c ≤ e} = Set.Ioi 0 := by
      ext c
      simp [he.le]
    rw [hS, zero_div, Real.zero_rpow (neg_pos.2 hu).ne', mul_zero]
    exact isGLB_mul_rpow_of_ne_zero hu.ne ha
  · have hpow : (B / e) ^ (-u) = (e / B) ^ u := by
      rw [Real.rpow_neg (div_pos hB he).le, ← Real.inv_rpow (div_pos hB he).le, inv_div]
    rw [hpow]
    refine IsLeast.isGLB ⟨⟨e / B, ⟨div_pos he hB, (mul_div_cancel₀ e hB.ne').le⟩, rfl⟩, ?_⟩
    rintro _ ⟨c, ⟨hc, hBc⟩, rfl⟩
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hc
      ((le_div_iff₀ hB).2 (by rwa [mul_comm])) hu.le) ha

/-- Raising a base greater than one to the conjugate exponent of `r > 1`
strictly increases it. -/
theorem self_lt_rpow_div_sub_one {x r : ℝ} (hx : 1 < x) (hr : 1 < r) :
    x < x ^ (r / (r - 1)) :=
  Real.self_lt_rpow_of_one_lt hx (Real.HolderConjugate.conjExponent hr).symm.lt

/-- The conjugate-power identity for a nonnegative base, written as a product of powers.
The identity holds for every real exponent other than one. -/
theorem rpow_div_sub_one_rpow {x r : ℝ} (hx : 0 ≤ x) (hr : r ≠ 1) :
    (x ^ (r / (r - 1))) ^ r = x ^ r * x ^ (r / (r - 1)) := by
  rcases hx.eq_or_lt with rfl | hx
  · rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · simp [Real.zero_rpow hr0, Real.zero_rpow (div_ne_zero hr0 (sub_ne_zero.mpr hr))]
  rw [← Real.rpow_mul hx.le, ← Real.rpow_add hx]
  congr 1
  rw [← sub_eq_iff_eq_add, ← mul_sub_one, div_mul_cancel₀ _ (sub_ne_zero.mpr hr)]

end TauCeti
