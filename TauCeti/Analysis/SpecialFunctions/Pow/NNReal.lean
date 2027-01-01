/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Basic.Real.ConjExponents
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Real powers in `ℝ≥0∞`

If `X ^ r ≤ C * X ^ (r - 1)` for a finite `X`, then `X ≤ C`: the factor `X ^ (r - 1)` cancels,
since it is neither `0` nor `∞` unless `X = 0`, in which case the conclusion is trivial. This is
the last step of every norming argument for `Lᵖ` norms, where `X` is a norm and `X ^ r` is its
pairing with the extremal function. In the same way, `m ≤ K * m ^ p` for a finite `m` and an
exponent `p < 1` gives `m ^ (1 - p) ≤ K`, which turns an estimate `μ(A) ≤ K μ(A) ^ (1/n)` into the
isoperimetric form `μ(A) ^ (1 - 1/n) ≤ K`. Two variants of this cancellation, with an extra
factor `x` or an outer power `s`, turn the inequalities of Maz'ya's truncation method into
Sobolev–Poincaré inequalities.

Dually, for conjugate exponents `p` and `q` and `0 < A < ∞`, the bounds `C H < A ^ (1 / q)` and
`A ≤ L H` give `C A ^ (1 / p) < L`, since `A ^ (1 / q) A ^ (1 / p) = A`. This is the last step of a
duality argument, which turns a lower bound on a pairing into a lower bound on the norm of a dual
operator.

For `1 ≤ r`, the tangent-line inequality `v ^ r ≤ u ^ r + r v ^ (r - 1) (v - u)` holds for all
`u, v` in `ℝ≥0∞`, with truncated subtraction; summed along partial sums it bounds the `r`-th power
of a sum, truncated at any height `M`, by its increments weighted with the slope at each partial
sum (`ENNReal.min_sum_rpow_le`).

The product `x ^ y * x ^ z` is at most `x ^ (y + z)` for all real exponents `y` and `z`, with no
hypothesis on `x`; this combines the powers of a function at two exponents when one of them may be
negative.

For `0 ≤ α ≤ 1`, `C = C₀ N / R ^ α / 2`, `M = D N` and `ρ = R / 2`, the number
`max (2 C) (2 M / ρ ^ α)` is at most `max C₀ (4 D) * R ^ (-α) * N`; this bounds a maximum of
rescaled constants in a power-law scaling argument.

For an exponent `p ∈ [0, 1]` the powers `x ^ p` and `x ^ (1 - p)` multiply back to `x`, with no
finiteness or positivity hypothesis on `x`. This is the case `s = t` of geometric interpolations
`t ^ p s ^ (1 - p)`, such as the distortion coefficient `τ_{K,N}^{(t)}(θ)` with `p = 1 / N`.
At `x = 0` the product `0 ^ α * 0 ^ (1 - α)` vanishes for every real `α`, since one exponent is
positive. A real power distributes over a product `c * r` whose factor `r` is neither `0` nor `∞`,
and `(p ^ α * q ^ (1 - α)) ^ α⁻¹ * q ^ (1 - α⁻¹) = p` for such `q` and `α ≠ 0`; these handle
the integrand `p ^ α q ^ (1 - α)` of Hellinger integrals. So does the inequality
`α p ≤ p ^ α q ^ (1 - α) + (α - 1) q` for `α ≥ 1`, the weighted inequality of
arithmetic and geometric means for the weights `1 / α` and `1 - 1 / α`; for `α > 1` and finite
`p` and `q` it is an equality exactly when `p = q`, by the strict tangent-line inequality for
real powers.
Rescaling the factors of a weighted geometric mean `a ^ p * b ^ q` by finite `F⁻¹` and `G⁻¹`
rescales it by `(F ^ p * G ^ q)⁻¹`; this normalizes suprema to one in Prékopa–Leindler.
For distinct `x` and `y` such a weighted geometric mean `x ^ (1 - p) * y ^ p` still dominates
`min x y`, which compares the hypotheses of the Prékopa–Leindler inequality and of its version
for the minimum.

A nonpositive real power is antitone on `ℝ≥0∞`. Because `0 ^ z = ∞` for `z < 0`, no positivity
hypothesis is needed, unlike its `ℝ≥0` counterpart `NNReal.rpow_le_rpow_of_nonpos`; this is what
makes `ℝ≥0∞`-valued bounds on weakly singular integrands such as `|x - c| ^ (-1/2)` hold
everywhere, the pole included. A power `x ^ z` with `z ≤ 1` of a base `x ≥ 1` is at most `x`;
this bounds dimensional constants `(κ ^ d) ^ (1 / p)` of `Lᵖ` estimates by `κ ^ d`. In the same
spirit as the antitonicity above, the inverse square root of a real `x` is at most
`‖x‖ₑ ^ (-1/2)`, with equality for `x > 0`. Two bounds on kernels `1 / √d` with `d` a product
of three linear factors follow: at infinity the kernel decays like `y ^ (-3/2)`, and near three
distinct poles the product of the factors `‖z - eᵢ‖ₑ ^ (-1/2)` is controlled by their sum,
since at most one of them can be large. For `0 < c`, the inverse square root of `c⁻¹ m` is
`√c m^(-1/2)` for every real `m`, with `0⁻¹ = ∞`; this is the scaling law of a length scale
`m^(-1/2)` built from a curvature quantity `m` that scales like `c⁻¹`.

Writing `a ^ p = a ^ (p - q) * a ^ q` for `a ≠ 0, ∞`, a bound `a ^ (p - q) ≤ b ^ (p - q)` turns into
`a ^ p ≤ b ^ (p - q) * a ^ q`. Applied to `a = ‖f x‖ₑ` and integrated, this compares `Lᵖ` and
`L^q` norms of a function whose values are bounded above or below by `b`.

A real power `y ↦ y ^ d` on `ℝ≥0∞` is upper semicontinuous from the right uniformly on intervals:
for `ε ≠ 0`, every `y ∈ [x, z]` satisfies `y ^ d ≤ x ^ d + ε` once `z` is close enough to `x`.
For `d ≥ 0` this is monotonicity and continuity; for `d < 0` the power is antitone. Enlarging a
set slightly thus changes its `d`-dimensional diameter sum by little, as in Hausdorff measure
approximations by open covers. In the exponent, the roots `c ^ (1 / p)` of a finite nonzero `c`
tend to `1` as `p → ∞`, which turns a lower or upper bound weighted by a power of a measure into
the corresponding bound in the limit of the `Lᵖ` seminorms. This is a case of the continuity of
`y ↦ a ^ y` in the real exponent for a finite nonzero base `a`; it also gives `c ^ ε → 1` as
`ε → 0`, so that a constant factor does not change an exponential rate in large deviations.
Dually, `ε⁻¹ ^ d → ∞` as `ε → 0⁺` for `d > 0`, so a finite constant factor in a power-law bound
`c * ε⁻¹ ^ d` is absorbed by any larger exponent `d'`, as in box-counting estimates.
Likewise `n ^ c → ∞` along the naturals for `c > 0`, so a quantity bounded below by `a * n ^ c`
at every positive natural `n`, with `a ≠ 0`, is infinite; this makes an optimal constant infinite
once it is shown to grow like a positive power of a length.
A nonnegative real power, being monotone and continuous on `ℝ≥0∞`, commutes with lower limits
along any nontrivial filter. A product of powers `a ^ r * b ^ s` with `0 < r` and `0 ≤ s` tends to
`0` when `a → 0` and `b` is eventually bounded by a finite constant. Its geometric-mean case
`r + s = 1` is the last step of density arguments in interpolation, where one endpoint error
vanishes and the other stays bounded.

A real power of `ENNReal.ofReal (a * r)` with `0 ≤ a` splits as `ofReal a ^ d * ofReal r ^ d`
for every exponent `d`, since neither factor is `∞`. This rescales the gauge `(2 r) ^ d` of
densities and Hausdorff measures.
For nonnegative bases and exponents, `ofReal a ^ p * ofReal b ^ q` is the image under
`ENNReal.ofReal` of the real product `a ^ p * b ^ q`; this transfers weighted geometric means
of nonnegative real functions to `ℝ≥0∞`. For a positive base `r`, `ofReal (r ^ (a + b))` splits
as `ofReal (r ^ a) * ofReal (r ^ b)` for all real exponents; this rescales radii in power-law
weights such as `r ^ (-λ)`. In particular `ofReal x = ofReal (x ^ a) * ofReal (x ^ (1 - a))`
for `x > 0`, which splits a Lebesgue weight `x` between two factors of a Schur kernel.
A common factor `r ^ a` with `0 ≤ r` in the terms of a finite product comes out of `ofReal` as
`ofReal (r ^ (a * #s))`, whatever the signs of the other factors; this rescales product weights.
For `0 ≤ x` and an arbitrary real exponent `p`,
`ENNReal.ofReal (x ^ p) ≤ ENNReal.ofReal x ^ p`, extending `ENNReal.ofReal_rpow_of_pos` across
`x = 0` where negative powers send `0` to `∞` in `ℝ≥0∞`. For a nonzero natural `n`, the power
`(n : ℝ≥0∞) ^ q` is `ENNReal.ofReal ((n : ℝ) ^ q)` for every real `q`.
For `t > 0` and `r ≥ 0`, the power `ofReal t ^ r` times the Chebyshev factor
`ofReal ((t / 2) ^ (-r)) * x ^ r` at half height is `(2 * x) ^ r`; this turns a weak-type bound
used at height `t / 2` into one at height `t`.

For a finite `x`, or a negative exponent `q`, the extended product `x * x ^ q` is the image under
`ENNReal.ofReal` of the real product `x.toReal * x.toReal ^ q`; both sides vanish at `x = 0` and,
for `q < 0`, at `x = ∞`.

Marcinkiewicz interpolation at the height `t / 2` produces the constant
`p * 2⁻¹ ^ (1 - p) / (p - 1)` times twice the weak-type constant; this simplifies to
`2 * p * 2 ^ (p - 1) / (p - 1)` times that constant.

For a base in `ℝ≥0` greater than one, power comparisons also express rational bounds and
closed intervals for a reciprocal radius parameter `α / r`. For two distinct real exponents
`x₀ ≠ x₁`, the two-parameter family `K * a ^ x` with `0 < a` takes any two prescribed nonzero
values at `x₀` and `x₁`; this fits rank-one operators to two endpoint constants.

For a nonzero real `y` and every real exponent `s`, the extended norm of `|y| ^ s` is
`‖y‖ₑ ^ s`. This complements Mathlib's `Real.eNorm_rpow_of_nonneg`, which needs a nonnegative
exponent; for a negative exponent `y ≠ 0` is needed, since `|0| ^ s = 0` in `ℝ` while
`‖0‖ₑ ^ s = ∞` in `ℝ≥0∞`.

Two elementary bounds feed interpolation and absorption arguments for `Lᵖ` estimates. For
`r ≥ 1`, `x ^ (1 - 1 / r) * y ≤ x + y ^ r`, since whichever of `x` and `y ^ r` is larger dominates
the product; this is a form of Young's inequality with constant one. A pointwise bound
`‖a‖ ≤ ‖b‖ + ‖c‖` between norms gives `‖a‖ₑ ^ q ≤ 2 ^ (q - 1) * (‖b‖ₑ ^ q + ‖c‖ₑ ^ q)` for `q ≥ 1`,
which integrates to a triangle inequality for `∫ ‖·‖ᵖ`.

For `0 < r` and `0 ≤ p`, the `p`-th power of each term of a family in `ℝ≥0∞` is at most the
`p`-th power `(∑' i, a i ^ r) ^ (p / r)` of the `ℓʳ` norm of the family.

On the dyadic block `2^k ≤ y ≤ 2^{k+1}` in `ℝ≥0∞`, the power `y^t` lies within a factor `2^{|t|}`
of `2^{tk}`, for every real `t`; this compares a weight `(n + 1)^t` with its dyadic condensation.
The real counterparts on dyadic intervals `[2^{-(k+1)}, 2^{-k}]` are in `Pow/Scaling.lean`.

For `r ≥ 0`, the decay profile `s ↦ ENNReal.ofReal ((1 + s) ^ (-r))` is antitone on `[0, ∞)`,
as needed for radially decreasing majorants of kernels.

On a seminormed group, `x ↦ c * ‖x‖₊ ^ a` tends to `0` at `0` for every positive exponent `a`.

For `γ > 0`, a monotone `a : ℝ → ℝ≥0∞` that is nonzero somewhere and a finite cutoff
`ENNReal.ofReal b` with `b : ℝ`, the sublevel set `{r > 0 | r ^ γ a(r) ≤ b}` is bounded above,
since `r ^ γ a(r)` tends to `∞`.

For nonnegative reals and a nonnegative exponent, `ENNReal.ofReal` preserves the power of a
finite average (`ENNReal.ofReal_sum_range_div_rpow`).

## Main declarations

* `ENNReal.pow_rpow_comm`: natural and real powers commute in `ℝ≥0∞`.
* `ENNReal.le_rpow_inv_mul_of_rpow_le_mul_rpow`: `x ^ ρ ≤ c * y ^ ρ` gives `x ≤ c ^ ρ⁻¹ * y` for
  `ρ > 0`.
* `ENNReal.rpow_one_div_le_rpow_one_div_mul_of_le_mul_rpow`: `a ≤ C * b ^ δ` gives
  `a ^ (1 / δ) ≤ C ^ (1 / δ) * b` for `δ > 0`.
* `ENNReal.le_of_rpow_le_mul_rpow_sub_one`: `X ^ r ≤ C * X ^ (r - 1)` gives `X ≤ C` for a finite
  `X`.
* `ENNReal.mul_rpow_lt_of_lt_rpow_of_le_mul`: `C H < A ^ (1 / q)` and `A ≤ L H` give
  `C A ^ (1 / p) < L` for conjugate `p, q` and `0 < A < ∞`.
* `ENNReal.rpow_le_rpow_sub_one_mul`: `a ^ r ≤ b ^ (r - 1) * a` for `a ≤ b` and `1 ≤ r`.
* `ENNReal.rpow_eq_iSup_min_natCast_rpow`: `x ^ r = ⨆ n : ℕ, min x n ^ r` for `0 < r`, the
  truncation of a power at finite heights.
* `ENNReal.rpow_one_sub_le_of_le_mul_rpow`: `m ≤ K * m ^ p` gives `m ^ (1 - p) ≤ K` for a finite
  `m` and `p < 1`.
* `ENNReal.rpow_mul_le_rpow_of_mul_le_mul_rpow`: `x a ≤ c a ^ θ` gives
  `x ^ (1 - θ)⁻¹ a ≤ c ^ (1 - θ)⁻¹` for a finite `a` and `θ < 1`.
* `ENNReal.le_rpow_of_le_mul_rpow_one_sub_inv`: `m ≤ K m ^ (1 - 1/a)` gives `m ≤ K ^ a` for a
  finite `m` and `0 < a`.
* `ENNReal.rpow_le_of_le_rpow_mul_rpow`: `X ≤ (Z X ^ a) ^ s` gives `X ^ b ≤ Z` for a finite `X`
  when `s⁻¹ = b + a` and `b, s > 0`.
* `ENNReal.rpow_mul_rpow_one_sub`: `x ^ p * x ^ (1 - p) = x` for `p ∈ [0, 1]`.
* `ENNReal.mul_rpow_one_sub_mul_mul_rpow`:
  `(a * c) ^ (1 - θ) * (b * c) ^ θ = a ^ (1 - θ) * b ^ θ * c` for `θ ∈ [0, 1]`.
* `ENNReal.coe_mul_rpow_one_sub_mul_coe_mul_rpow`: its form
  `(c a) ^ (1 - θ) * (c b) ^ θ = c a ^ (1 - θ) b ^ θ` for `a b c : ℝ≥0` coerced to `ℝ≥0∞`.
* `ENNReal.zero_rpow_mul_zero_rpow_one_sub`: `0 ^ α * 0 ^ (1 - α) = 0` for every real `α`.
* `ENNReal.mul_rpow_of_ne_zero_of_ne_top`: `(c * r) ^ z = c ^ z * r ^ z` for `r ≠ 0, ∞`.
* `ENNReal.rpow_mul_rpow_one_sub_rpow_inv_mul_rpow`:
  `(p ^ α * q ^ (1 - α)) ^ α⁻¹ * q ^ (1 - α⁻¹) = p` for `α ≠ 0` and `q ≠ 0, ∞`.
* `ENNReal.ofReal_mul_le_rpow_mul_rpow_one_sub_add`:
  `α p ≤ p ^ α q ^ (1 - α) + (α - 1) q` for `α ≥ 1`.
* `ENNReal.ofReal_mul_eq_rpow_mul_rpow_one_sub_add_iff`: its equality case, `p = q`, for `α > 1`
  and finite `p` and `q`.
* `ENNReal.le_rpow_add`: `x ^ y * x ^ z ≤ x ^ (y + z)` for all real `y` and `z`.
* `ENNReal.inv_mul_rpow_mul_inv_mul_rpow`:
  `(F⁻¹ * a) ^ p * (G⁻¹ * b) ^ q = (F ^ p * G ^ q)⁻¹ * (a ^ p * b ^ q)` for finite `F`, `G`.
* `ENNReal.sq_rpow_one_half`: `(x ^ 2) ^ (1 / 2) = x`, with no hypothesis on `x`.
* `ENNReal.coe_mul_rpow_inv_two`: `(c x) ^ (1 / 2) = √c x ^ (1 / 2)` for `c : ℝ≥0`.
* `ENNReal.ofReal_sum_range_div_rpow`: the `p`-th power of an average of nonnegative reals,
  computed in `ℝ≥0∞`.
* `ENNReal.ofReal_mul_rpow`: `ofReal (a * r) ^ d = ofReal a ^ d * ofReal r ^ d` for `0 ≤ a`.
* `ENNReal.ofReal_rpow_mul_ofReal_rpow`: `ofReal a ^ p * ofReal b ^ q = ofReal (a ^ p * b ^ q)`
  for nonnegative `a`, `b`, `p`, `q`.
* `ENNReal.le_ofReal_mul_rpow_mul_rpow_of_toReal_le`: a bound
  `X.toReal ≤ C A.toReal ^ s B.toReal ^ t` for finite `X`, `A`, `B` and `s, t ≥ 0` gives
  `X ≤ ofReal C * A ^ s * B ^ t`.
* `ENNReal.ofReal_rpow_add`: `ofReal (r ^ (a + b)) = ofReal (r ^ a) * ofReal (r ^ b)` for `0 < r`.
* `ENNReal.ofReal_prod_rpow_mul_mul`:
  `ofReal ((∏ i ∈ s, r ^ a * v i) * G) = ofReal (r ^ (a * #s)) * ofReal ((∏ i ∈ s, v i) * G)` for
  `0 ≤ r`.
* `ENNReal.ofReal_rpow_sub_one`: `ofReal (x ^ (a - 1)) = ofReal (x ^ a) * (ofReal x)⁻¹` for `0 < x`.
* `ENNReal.ofReal_eq_ofReal_rpow_mul_ofReal_rpow`:
  `ofReal x = ofReal (x ^ a) * ofReal (x ^ (1 - a))` for `0 < x`.
* `ENNReal.div_ofReal_rpow_of_pos`: `(a / ofReal x) ^ p = a ^ p * ofReal (x ^ (-p))` for `0 < x`
  and any real `p`.
* `ENNReal.ofReal_inv_rpow`: `ofReal (x⁻¹ ^ q) = (ofReal x)⁻¹ ^ q` for `0 < x` and any real `q`.
* `ENNReal.ofReal_rpow_le`: `ofReal (x ^ p) ≤ ofReal x ^ p` for `0 ≤ x` and any real `p`.
* `ENNReal.natCast_rpow_eq_ofReal`: `(n : ℝ≥0∞) ^ q = ofReal ((n : ℝ) ^ q)` for a natural `n ≠ 0`.
* `ENNReal.min_le_rpow_one_sub_mul_rpow`: `min x y ≤ x ^ (1 - p) * y ^ p` for `p ∈ [0, 1]`.
* `ENNReal.rpow_le_rpow_of_nonpos`: `x ≤ y` gives `y ^ z ≤ x ^ z` for `z ≤ 0`.
* `ENNReal.rpow_le_rpow_neg_mul_of_le_mul`: `a ≤ c * b` gives `b ^ s ≤ c ^ (-s) * a ^ s` for
  `c ≠ 0, ∞` and `s ≤ 0`.
* `ENNReal.rpow_le_self_of_one_le`: `x ^ z ≤ x` for `1 ≤ x` and `z ≤ 1`.
* `ENNReal.toReal_ofReal_rpow_one_div_toReal_le`: `C ^ (1 / p) ≤ C` for real `C ≥ 1` and
  `1 ≤ p ≤ ∞`.
* `ENNReal.rpow_inv_sub_inv_ne_top`: `a ^ (1/q - 1/p)` is finite for finite `a` and `0 < q ≤ p`.
* `ENNReal.rpow_inv_one_sub_rpow_ne_top`: `(1 - x ^ p)⁻¹ ^ (1 / p)` is finite for `x < 1` and any
  real `p`.
* `ENNReal.rpow_le_rpow_sub_mul_rpow`: `a ^ (p - q) ≤ b ^ (p - q)` gives
  `a ^ p ≤ b ^ (p - q) * a ^ q` for `a ≠ ∞` and `0 < p`.
* `ENNReal.eventually_forall_mem_Icc_rpow_le_add`: `y ^ d ≤ x ^ d + ε` for `y ∈ [x, z]` and `z`
  near `x`.
* `ENNReal.exists_pos_forall_mem_Icc_rpow_le_add`: for `x < r`, a radius `η > 0` with
  `x + η ≤ r` and `y ^ d ≤ x ^ d + ε` for `y ∈ [x, x + η]`.
* `ENNReal.exists_nnreal_pos_mul_rpow_lt`: for finite `K`, `c ≠ 0` and a nonzero exponent `δ`, some
  `r > 0` in `ℝ≥0` satisfies `K * r ^ δ < c`.
* `ENNReal.continuous_const_rpow`: `y ↦ a ^ y` is continuous for `a ∉ {0, ∞}`.
* `ENNReal.tendsto_rpow_one_div_atTop`: `c ^ (1 / p) → 1` as `p → ∞` for `c ∉ {0, ∞}`.
* `ENNReal.tendsto_const_mul_rpow_one_div_atTop`: `M * c ^ (1 / p) → M` as `p → ∞` for
  `c ∉ {0, ∞}` and any `M : ℝ≥0∞`.
* `ENNReal.liminf_rpow`: `(liminf u) ^ q = liminf (u ^ q)` for `0 ≤ q` along a nontrivial filter.
* `ENNReal.tendsto_rpow_mul_rpow_of_tendsto_zero`: `a ^ r * b ^ s → 0` when `a → 0`, `b` is
  eventually at most a finite `c`, `0 < r` and `0 ≤ s`.
* `ENNReal.tendsto_inv_rpow_nhdsGT_zero`: `ε⁻¹ ^ d → ∞` as `ε → 0⁺` in `ℝ≥0`, for `d > 0`.
* `ENNReal.eventually_mul_inv_rpow_le`: `c * ε⁻¹ ^ d ≤ ε⁻¹ ^ d'` for small `ε > 0`, for finite `c`
  and `d < d'`.
* `ENNReal.coe_mul_inv_rpow`: `((a * b : ℝ≥0) : ℝ≥0∞)⁻¹ ^ d = a⁻¹ ^ d * b⁻¹ ^ d` for `a b : ℝ≥0`
  and any real exponent `d`.
* `ENNReal.coe_inv_rpow_ne_top`: `(a : ℝ≥0∞)⁻¹ ^ d ≠ ∞` for nonzero `a : ℝ≥0` and any real
  exponent `d`.
* `ENNReal.eventually_inv_rpow_lt_mul`: `ε⁻¹ ^ d < c * ε⁻¹ ^ d'` for small `ε > 0`, for
  nonzero `c` and `d < d'`.
* `ENNReal.ofReal_inv_sqrt_le_enorm_rpow`: `ofReal (√x)⁻¹ ≤ ‖x‖ₑ ^ (-2⁻¹)` for every real `x`.
* `ENNReal.ofReal_inv_sqrt_le_of_pow_three_le`: `y³ ≤ 2 |d|` gives `1 / √d ≤ √2 y^(-3/2)`.
* `ENNReal.exists_enorm_sub_rpow_neg_half_mul_le`: for three distinct points `eᵢ`, the product of
  the `‖z - eᵢ‖ₑ ^ (-1/2)` is at most a constant times their sum.
* `ENNReal.le_two_rpow_mul_inv_rpow_mul`: a bound `(s / 2) ^ q * a ≤ B` gives
  `a ≤ 2 ^ q * (s ^ q)⁻¹ * B` for `s ≠ 0, ∞`.
* `ENNReal.ofReal_toReal_mul_rpow`: `ofReal (x.toReal * x.toReal ^ q) = x * x ^ q` for `q < 0` or
  finite `x`.
* `ENNReal.ofReal_mul_inv_two_rpow_div_mul_two_mul`: the Marcinkiewicz constant at height `t / 2`,
  `ofReal (p * 2⁻¹ ^ (1 - p) / (p - 1)) * (2 * A) = ofReal (2 * p * 2 ^ (p - 1) / (p - 1)) * A`.
* `ENNReal.rpow_one_sub_inv_mul_le_add_rpow`: `x ^ (1 - 1 / r) * y ≤ x + y ^ r` for `r ≥ 1`.
* `ENNReal.enorm_rpow_le_two_rpow_mul_add_of_norm_le_add`: `‖a‖ ≤ ‖b‖ + ‖c‖` gives
  `‖a‖ₑ ^ q ≤ 2 ^ (q - 1) * (‖b‖ₑ ^ q + ‖c‖ₑ ^ q)` for `q ≥ 1`.
* `ENNReal.rpow_add_le_two_rpow_max_sub_one_mul_rpow_add_rpow`:
  `(x + y) ^ q ≤ 2 ^ (max q 1 - 1) * (x ^ q + y ^ q)` for every `q ≥ 0`.
* `ENNReal.rpow_le_rpow_tsum_rpow_div`: `a j ^ p ≤ (∑' i, a i ^ r) ^ (p / r)` for `0 < r` and
  `0 ≤ p`.
* `ENNReal.rpow_le_two_rpow_abs_mul_two_rpow_mul`,
  `ENNReal.two_rpow_mul_le_two_rpow_abs_mul_rpow`: on the dyadic block `2^k ≤ y ≤ 2^{k+1}`,
  `y^t` and `2^{tk}` are each at most `2^{|t|}` times the other, for every real `t`.
* `ENNReal.natCast_div_le_add_mul_div_of_pow_le_rpow`: for a finite base `b > 1`,
  `b ^ m ≤ b ^ (d * (n + k))` implies `m / n ≤ d + d * k / n`.
* `ENNReal.coe_inv_pow_inv_rpow`: for nonzero `x : ℝ≥0`, `((x⁻¹ ^ m : ℝ≥0) : ℝ≥0∞)⁻¹ ^ y` equals
  `(x : ℝ≥0∞) ^ (y * m)`.
* `NNReal.rpow_mem_Ioo`: for `0 < x < 1` and real `y > 0`, `x ^ y` lies in `(0, 1)`.
* `NNReal.rpow_neg_mem_Icc_iff`: an interval of negative powers is equivalent to an interval
  for the reciprocal parameter `α / r`.
* `Real.eNorm_abs_rpow_of_ne_zero`: `‖|y| ^ s‖ₑ = ‖y‖ₑ ^ s` for `y ≠ 0` and any real `s`.
* `TauCeti.antitoneOn_ofReal_one_add_rpow_neg`: `s ↦ ENNReal.ofReal ((1 + s) ^ (-r))` is
  antitone on `[0, ∞)` for `0 ≤ r`.
* `TauCeti.tendsto_const_mul_nnnorm_rpow_nhds_zero`: `c * ‖x‖₊ ^ a → 0` as `x → 0` for `0 < a`.
* `TauCeti.bddAbove_setOf_ofReal_rpow_mul_le`: `{r > 0 | r ^ γ a(r) ≤ b}` is bounded above for
  `γ > 0`, a monotone `a` that is nonzero somewhere and a finite cutoff `ENNReal.ofReal b`
  with `b : ℝ`.
-/

public section

open scoped ENNReal NNReal Topology

namespace ENNReal

/-- Natural and real powers commute in `ℝ≥0∞`. -/
theorem pow_rpow_comm (x : ℝ≥0∞) (n : ℕ) (y : ℝ) : (x ^ n) ^ y = (x ^ y) ^ n := by
  rw [← rpow_natCast_mul, mul_comm, rpow_mul_natCast]

/-- Raising `x ^ y` to the power `z / y` gives `x ^ z` in `ℝ≥0∞`, for `y ≠ 0`. -/
theorem rpow_rpow_div_cancel (x : ℝ≥0∞) {y : ℝ} (z : ℝ) (hy : y ≠ 0) :
    (x ^ y) ^ (z / y) = x ^ z := by
  rw [← rpow_mul, mul_div_cancel₀ z hy]

/-- Taking `ρ`-th roots, `ρ > 0`: if `x ^ ρ ≤ c * y ^ ρ`, then `x ≤ c ^ ρ⁻¹ * y`. -/
theorem le_rpow_inv_mul_of_rpow_le_mul_rpow {x y c : ℝ≥0∞} {ρ : ℝ} (hρ : 0 < ρ)
    (h : x ^ ρ ≤ c * y ^ ρ) : x ≤ c ^ ρ⁻¹ * y := by
  calc x ≤ (c * y ^ ρ) ^ ρ⁻¹ := (le_rpow_inv_iff hρ).2 h
    _ = c ^ ρ⁻¹ * y := by rw [mul_rpow_of_nonneg _ _ (inv_nonneg.2 hρ.le), rpow_rpow_inv hρ.ne']

/-- Taking `δ`-th roots, `δ > 0`: if `a ≤ C * b ^ δ`, then `a ^ (1 / δ) ≤ C ^ (1 / δ) * b`. -/
theorem rpow_one_div_le_rpow_one_div_mul_of_le_mul_rpow {a b C : ℝ≥0∞} {δ : ℝ} (hδ : 0 < δ)
    (h : a ≤ C * b ^ δ) : a ^ (1 / δ) ≤ C ^ (1 / δ) * b :=
  (rpow_le_rpow h (one_div_pos.2 hδ).le).trans_eq <| by
    rw [mul_rpow_of_nonneg _ _ (one_div_pos.2 hδ).le, ← rpow_mul, mul_one_div_cancel hδ.ne',
      rpow_one]

/-- For finite nonzero `x` and positive `τ`, the bound `a ^ (1 / τ) * x ^ (-q) ≤ c`
is equivalent to `a ≤ c ^ τ * x ^ (q * τ)`. -/
theorem rpow_one_div_mul_rpow_neg_le_iff {a c x : ℝ≥0∞} {q τ : ℝ} (hτ : 0 < τ)
    (hx : x ≠ 0) (hxt : x ≠ ∞) :
    a ^ (1 / τ) * x ^ (-q) ≤ c ↔ a ≤ c ^ τ * x ^ (q * τ) := by
  rw [one_div, rpow_neg, ← div_eq_mul_inv,
    ENNReal.div_le_iff (rpow_pos (pos_iff_ne_zero.2 hx) hxt).ne'
      (rpow_ne_top_of_ne_zero hx hxt),
    rpow_inv_le_iff hτ, mul_rpow_of_nonneg _ _ hτ.le, ← rpow_mul]

/-- If `X ^ r ≤ C * X ^ (r - 1)` for a finite `X`, then `X ≤ C`. -/
theorem le_of_rpow_le_mul_rpow_sub_one {X C : ℝ≥0∞} {r : ℝ} (hX : X ≠ ∞)
    (h : X ^ r ≤ C * X ^ (r - 1)) : X ≤ C := by
  rcases eq_or_ne X 0 with hX0 | hX0
  · simp [hX0]
  have hXr : X ^ r = X ^ (r - 1) * X := by
    conv_lhs => rw [show r = (r - 1) + 1 by ring]
    rw [rpow_add _ _ hX0 hX, rpow_one]
  have hpow0 : X ^ (r - 1) ≠ 0 := by simp [rpow_eq_zero_iff, hX0, hX]
  rw [hXr, mul_comm C] at h
  exact (ENNReal.mul_le_mul_iff_right hpow0 (rpow_ne_top_of_ne_zero hX0 hX)).1 h

/-- For conjugate exponents `p` and `q` and `0 < A < ∞`: if `C * H < A ^ (1 / q)` and
`A ≤ L * H`, then `C * A ^ (1 / p) < L`. This is the last step of a duality argument, where `A`
is the pairing of a test function `A ^ (1 / p)` with a function of norm `H` and `L` bounds the
norm of the dual operator applied to the test function. -/
theorem mul_rpow_lt_of_lt_rpow_of_le_mul {p q : ℝ} (hpq : p.HolderConjugate q)
    {A C H L : ℝ≥0∞} (hA0 : A ≠ 0) (hA : A ≠ ∞) (hC : C * H < A ^ (1 / q)) (hL : A ≤ L * H) :
    C * A ^ (1 / p) < L := by
  have hp : 0 < 1 / p := one_div_pos.2 hpq.pos
  have hAp0 : A ^ (1 / p) ≠ 0 := by simp [rpow_eq_zero_iff, hA0, hpq.nonneg]
  have hApt : A ^ (1 / p) ≠ ∞ := rpow_ne_top_of_nonneg hp.le hA
  -- `C H A^(1/p) < A^(1/q) A^(1/p) = A ≤ L H`, and `H` cancels.
  have h₁ : C * H * A ^ (1 / p) < A := by
    have hsplit : A ^ (1 / q) * A ^ (1 / p) = A := by
      rw [← rpow_add_of_nonneg _ _ (one_div_pos.2 hpq.symm.pos).le hp.le, add_comm,
        hpq.one_div_add_one_div, one_div_one, rpow_one]
    simpa only [hsplit] using ENNReal.mul_lt_mul_left hAp0 hApt hC
  refine lt_of_not_ge fun hle ↦ (h₁.trans_le hL).not_ge ?_
  calc L * H ≤ C * A ^ (1 / p) * H := by gcongr
    _ = C * H * A ^ (1 / p) := by ring

/-- For `1 ≤ p`, `a ^ p = a * a ^ (p - 1)` in `ℝ≥0∞`. -/
theorem rpow_eq_mul_rpow_sub_one (a : ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    a ^ p = a * a ^ (p - 1) := by
  conv_lhs => rw [← add_sub_cancel 1 p,
    rpow_add_of_nonneg 1 (p - 1) zero_le_one (sub_nonneg.2 hp), rpow_one]

/-- For `1 ≤ r` and `a ≤ b`, `a ^ r ≤ b ^ (r - 1) * a`. -/
theorem rpow_le_rpow_sub_one_mul {a b : ℝ≥0∞} (hab : a ≤ b) {r : ℝ} (hr : 1 ≤ r) :
    a ^ r ≤ b ^ (r - 1) * a := by
  calc a ^ r = a ^ (r - 1) * a := by rw [rpow_eq_mul_rpow_sub_one a hr, mul_comm]
    _ ≤ b ^ (r - 1) * a := by gcongr

/-- **The tangent-line inequality for powers in `ℝ≥0∞`.** For `1 ≤ r`, the increment of `x ↦ x ^ r`
from `u` to `v` is at most its slope `r * v ^ (r - 1)` at the right endpoint times `v - u`. If
`v ≤ u`, the truncated difference vanishes and the inequality is monotonicity. -/
theorem rpow_le_rpow_add_ofReal_mul_rpow_sub_one_mul_tsub {r : ℝ} (hr : 1 ≤ r) (u v : ℝ≥0∞) :
    v ^ r ≤ u ^ r + ENNReal.ofReal r * v ^ (r - 1) * (v - u) := by
  rcases le_total v u with hvu | huv
  · exact (rpow_le_rpow hvu (by linarith)).trans le_self_add
  rcases eq_or_ne v ∞ with rfl | hv
  · rcases eq_or_ne u ∞ with rfl | hu
    · exact le_self_add
    have hslope : ENNReal.ofReal r * ∞ ^ (r - 1) ≠ 0 :=
      mul_ne_zero (ofReal_pos.2 (by linarith)).ne'
        (rpow_pos_of_nonneg zero_lt_top (by linarith)).ne'
    rw [top_sub hu, mul_top hslope, add_top]
    exact le_top
  lift v to ℝ≥0 using hv
  lift u to ℝ≥0 using ne_top_of_le_ne_top coe_ne_top huv
  have huv' : u ≤ v := coe_le_coe.1 huv
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have h := Real.rpow_add_mul_rpow_sub_one_mul_sub_le_rpow hr u.coe_nonneg v.coe_nonneg
  -- The inequality in `ℝ≥0`, checked in `ℝ`, then cast to `ℝ≥0∞`.
  have key : v ^ r ≤ u ^ r + r.toNNReal * v ^ (r - 1) * (v - u) := by
    rw [← NNReal.coe_le_coe]
    push_cast [NNReal.coe_sub huv', Real.coe_toNNReal _ hr0]
    nlinarith
  simpa [ENNReal.ofReal, coe_sub, coe_rpow_of_nonneg _ hr0,
    coe_rpow_of_nonneg _ (sub_nonneg.2 hr)] using coe_le_coe.2 key

/-- Telescoping the power `x ↦ min x M ^ r` along the partial sums of a finite family indexed by a
linear order bounds the truncated power of the total sum by the increments weighted with the slope
at each partial sum: `min (∑ᵢ bᵢ) M ^ r ≤ r ∑ⱼ min (∑_{i ≤ j} bᵢ) M ^ (r - 1) bⱼ` for `1 ≤ r`.
With `M = ∞` this is the untruncated estimate. -/
theorem min_sum_rpow_le {ι : Type*} [LinearOrder ι] (s : Finset ι) (b : ι → ℝ≥0∞)
    (M : ℝ≥0∞) {r : ℝ} (hr : 1 ≤ r) :
    min (∑ i ∈ s, b i) M ^ r ≤
      ENNReal.ofReal r * ∑ j ∈ s, min (∑ i ∈ s with i ≤ j, b i) M ^ (r - 1) * b j := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp [ENNReal.zero_rpow_of_pos (by linarith : (0 : ℝ) < r)]
  | insert a s ha ih =>
    have has : a ∉ s := fun h ↦ lt_irrefl a (ha a h)
    -- The partial sums of the earlier indices do not see the new, largest index `a`.
    have hfilter : ∀ j ∈ s, ∑ i ∈ insert a s with i ≤ j, b i = ∑ i ∈ s with i ≤ j, b i :=
      fun j hj ↦ by simp [Finset.filter_insert, not_le.2 (ha j hj)]
    have hfull : ∑ i ∈ insert a s with i ≤ a, b i = b a + ∑ i ∈ s, b i := by
      rw [Finset.filter_true_of_mem fun i hi ↦ ?_, Finset.sum_insert has]
      rcases Finset.mem_insert.1 hi with rfl | hi
      exacts [le_rfl, (ha i hi).le]
    have hinc : min (b a + ∑ i ∈ s, b i) M - min (∑ i ∈ s, b i) M ≤ b a := by
      rw [tsub_le_iff_left, ← min_add_add_right]
      exact min_le_min (add_comm _ _).le le_self_add
    have hsum : ∑ j ∈ s, min (∑ i ∈ insert a s with i ≤ j, b i) M ^ (r - 1) * b j =
        ∑ j ∈ s, min (∑ i ∈ s with i ≤ j, b i) M ^ (r - 1) * b j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hfilter j hj]
    rw [Finset.sum_insert has, Finset.sum_insert has, hfull, hsum, mul_add]
    calc min (b a + ∑ i ∈ s, b i) M ^ r
        ≤ min (∑ i ∈ s, b i) M ^ r + ENNReal.ofReal r * min (b a + ∑ i ∈ s, b i) M ^ (r - 1) *
            (min (b a + ∑ i ∈ s, b i) M - min (∑ i ∈ s, b i) M) :=
          rpow_le_rpow_add_ofReal_mul_rpow_sub_one_mul_tsub hr _ _
      _ ≤ _ := by
          rw [add_comm, ← mul_assoc]
          gcongr

/-- A positive power `x ^ r` is the supremum of the powers of the truncations `min x n` at the
natural heights `n`: this removes a truncation at finite heights by monotone convergence. -/
theorem rpow_eq_iSup_min_natCast_rpow (x : ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    x ^ r = ⨆ n : ℕ, min x n ^ r := by
  rw [← iSup_rpow_of_pos hr, ← inf_iSup_eq, iSup_natCast, inf_top_eq]

/-- If `m ≤ K * m ^ p` for a finite `m` and an exponent `p < 1`, then `m ^ (1 - p) ≤ K`: the
factor `m ^ p` cancels. -/
theorem rpow_one_sub_le_of_le_mul_rpow {m K : ℝ≥0∞} {p : ℝ} (hp : p < 1) (hm : m ≠ ∞)
    (h : m ≤ K * m ^ p) : m ^ (1 - p) ≤ K := by
  rcases eq_or_ne m 0 with rfl | h0
  · rw [zero_rpow_of_pos (sub_pos.2 hp)]
    exact zero_le
  rwa [rpow_sub _ _ h0 hm, rpow_one, ENNReal.div_le_iff
    (rpow_pos (pos_iff_ne_zero.2 h0) hm).ne' (rpow_ne_top_of_ne_zero h0 hm)]

/-- From `x a ≤ c a^θ` with `a` finite and `θ < 1`, cancelling `a^θ` and raising to the power
`(1 - θ)⁻¹` gives `x^{(1 - θ)⁻¹} a ≤ c^{(1 - θ)⁻¹}`. -/
theorem rpow_mul_le_rpow_of_mul_le_mul_rpow {x a c : ℝ≥0∞} {θ : ℝ} (hθ1 : θ < 1)
    (ha : a ≠ ∞) (h : x * a ≤ c * a ^ θ) :
    x ^ (1 - θ)⁻¹ * a ≤ c ^ (1 - θ)⁻¹ := by
  rcases eq_or_ne a 0 with ha0 | ha0
  · simp [ha0]
  have hr : 0 < (1 - θ)⁻¹ := inv_pos.2 (sub_pos.2 hθ1)
  have h' : x * a ^ (1 - θ) ≤ c := by
    refine (ENNReal.mul_le_mul_iff_left (rpow_pos (pos_iff_ne_zero.2 ha0) ha).ne'
      (rpow_ne_top_of_ne_zero (y := θ) ha0 ha)).1 ?_
    rwa [mul_assoc, ← rpow_add _ _ ha0 ha, sub_add_cancel, rpow_one]
  calc x ^ (1 - θ)⁻¹ * a = (x * a ^ (1 - θ)) ^ (1 - θ)⁻¹ := by
        rw [mul_rpow_of_nonneg _ _ hr.le, ← rpow_mul, mul_inv_cancel₀ (sub_pos.2 hθ1).ne',
          rpow_one]
    _ ≤ c ^ (1 - θ)⁻¹ := rpow_le_rpow h' hr.le

/-- If `m ≤ K * m ^ (1 - a⁻¹)` for a finite `m` and `0 < a`, then `m ≤ K ^ a`: the factor
`m ^ (1 - a⁻¹)` cancels and the remaining `m ^ a⁻¹ ≤ K` is raised to the power `a`. -/
theorem le_rpow_of_le_mul_rpow_one_sub_inv {m K : ℝ≥0∞} {a : ℝ} (ha : 0 < a) (hm : m ≠ ∞)
    (h : m ≤ K * m ^ (1 - a⁻¹)) : m ≤ K ^ a := by
  have h' := rpow_one_sub_le_of_le_mul_rpow (by linarith [inv_pos.2 ha]) hm h
  rw [_root_.sub_sub_cancel] at h'
  calc m = (m ^ a⁻¹) ^ a := (rpow_inv_rpow ha.ne' m).symm
    _ ≤ K ^ a := rpow_le_rpow h' ha.le

/-- From `X ≤ (Z X^a)^s` with `X` finite and `s⁻¹ = b + a`, `b > 0`, cancelling `X^a` gives
`X^b ≤ Z`. -/
theorem rpow_le_of_le_rpow_mul_rpow {X Z : ℝ≥0∞} {a b s : ℝ} (hb : 0 < b) (hs : 0 < s)
    (hsab : s⁻¹ = b + a) (hX : X ≠ ∞) (h : X ≤ (Z * X ^ a) ^ s) : X ^ b ≤ Z := by
  rcases eq_or_ne X 0 with h0 | h0
  · simp [h0, zero_rpow_of_pos hb]
  have h1 : X ^ s⁻¹ ≤ Z * X ^ a :=
    calc X ^ s⁻¹ ≤ ((Z * X ^ a) ^ s) ^ s⁻¹ := rpow_le_rpow h (inv_nonneg.2 hs.le)
      _ = Z * X ^ a := by rw [← rpow_mul, mul_inv_cancel₀ hs.ne', rpow_one]
  rw [hsab, rpow_add _ _ h0 hX] at h1
  exact (ENNReal.mul_le_mul_iff_left (rpow_pos (pos_iff_ne_zero.2 h0) hX).ne'
    (rpow_ne_top_of_ne_zero h0 hX)).1 h1

/-- For `p ∈ [0, 1]`, the powers `x ^ p` and `x ^ (1 - p)` multiply back to `x`. -/
theorem rpow_mul_rpow_one_sub (x : ℝ≥0∞) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    x ^ p * x ^ (1 - p) = x := by
  rw [← rpow_add_of_nonneg _ _ hp₀ (sub_nonneg.2 hp₁), add_sub_cancel, rpow_one]

/-- For `0 ≤ θ ≤ 1`, the powers `1 - θ` and `θ` of `a * c` and `b * c` multiply to
`a ^ (1 - θ) * b ^ θ * c`: the common factor `c` is recombined from its two powers. -/
theorem mul_rpow_one_sub_mul_mul_rpow {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (a b c : ℝ≥0∞) :
    (a * c) ^ (1 - θ) * (b * c) ^ θ = a ^ (1 - θ) * b ^ θ * c := by
  rw [mul_rpow_of_nonneg _ _ (sub_nonneg.2 hθ₁), mul_rpow_of_nonneg _ _ hθ₀, mul_mul_mul_comm,
    mul_comm (c ^ (1 - θ)), rpow_mul_rpow_one_sub c hθ₀ hθ₁]

/-- For `0 ≤ θ ≤ 1` and `a b c : ℝ≥0`, the powers `1 - θ` and `θ` of `c * a` and `c * b`, taken
in `ℝ≥0∞`, multiply to `c * (a ^ (1 - θ) * b ^ θ)`. This combines interpolated constants which
share a factor, such as the factor `2` of twice a martingale type constant. -/
theorem coe_mul_rpow_one_sub_mul_coe_mul_rpow {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (a b c : ℝ≥0) :
    (↑(c * a) : ℝ≥0∞) ^ (1 - θ) * (↑(c * b) : ℝ≥0∞) ^ θ = ↑(c * (a ^ (1 - θ) * b ^ θ)) := by
  rw [mul_comm c a, mul_comm c b, mul_comm c]
  simp only [coe_mul, coe_rpow_of_nonneg _ (sub_nonneg.2 hθ₁), coe_rpow_of_nonneg _ hθ₀]
  exact mul_rpow_one_sub_mul_mul_rpow hθ₀ hθ₁ _ _ _

/-- For every real `α`, `0 ^ α * 0 ^ (1 - α) = 0` in `ℝ≥0∞`: one of the two exponents is
positive. -/
theorem zero_rpow_mul_zero_rpow_one_sub (α : ℝ) : (0 : ℝ≥0∞) ^ α * 0 ^ (1 - α) = 0 := by
  rcases lt_or_ge 0 α with h | h
  · rw [zero_rpow_of_pos h, zero_mul]
  · rw [zero_rpow_of_pos (y := 1 - α) (by linarith), mul_zero]

/-- A real power distributes over a product whose right factor is neither `0` nor `∞`, with no
hypothesis on the left factor. -/
theorem mul_rpow_of_ne_zero_of_ne_top (c : ℝ≥0∞) {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r ≠ ∞) (z : ℝ) :
    (c * r) ^ z = c ^ z * r ^ z := by
  rw [mul_rpow_eq_ite, ite_eq_right_iff]
  simp [hr0, hr]

/-- The exponent identity `(p ^ α * q ^ (1 - α)) ^ α⁻¹ * q ^ (1 - α⁻¹) = p` for `α ≠ 0` and
`0 < q < ∞`. -/
theorem rpow_mul_rpow_one_sub_rpow_inv_mul_rpow (p : ℝ≥0∞) {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (hq : q ≠ ∞) {α : ℝ} (hα : α ≠ 0) :
    (p ^ α * q ^ (1 - α)) ^ α⁻¹ * q ^ (1 - α⁻¹) = p := by
  rw [mul_rpow_of_ne_zero_of_ne_top _ (rpow_pos (pos_iff_ne_zero.mpr hq0) hq).ne'
      (rpow_ne_top_of_ne_zero hq0 hq), ← rpow_mul, ← rpow_mul,
    mul_inv_cancel₀ hα, rpow_one, mul_assoc, ← rpow_add _ _ hq0 hq,
    show (1 - α) * α⁻¹ + (1 - α⁻¹) = 0 by field_simp; ring, rpow_zero, mul_one]

/-- For `α ≥ 1`, `α p ≤ p ^ α q ^ (1 - α) + (α - 1) q`. For `α > 1`, where `q = ∞` or
`q = 0 < p` the right side is `∞`; elsewhere this is the weighted inequality of arithmetic and
geometric means applied to `p ^ α q ^ (1 - α)` and `q` with weights `1 / α` and `1 - 1 / α`. -/
theorem ofReal_mul_le_rpow_mul_rpow_one_sub_add {α : ℝ} (hα : 1 ≤ α) (p q : ℝ≥0∞) :
    ENNReal.ofReal α * p ≤ p ^ α * q ^ (1 - α) + ENNReal.ofReal (α - 1) * q := by
  rcases hα.eq_or_lt with rfl | hα
  · simp
  by_cases hq : q = ∞
  · rw [hq, mul_top (ofReal_pos.mpr (sub_pos.mpr hα)).ne', add_top]
    exact le_top
  have hα0 : 0 < α := by linarith
  by_cases hq0 : q = 0
  · by_cases hp0 : p = 0
    · simp [hp0]
    rw [hq0, zero_rpow_of_neg (by linarith),
      mul_top ((rpow_eq_zero_iff_of_pos hα0).not.mpr hp0), top_add]
    exact le_top
  have hw₁ : 0 ≤ α⁻¹ := inv_nonneg.mpr hα0.le
  have hw₂ : 0 ≤ 1 - α⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hα.le)
  -- `p = (p^α q^(1-α))^(1/α) q^(1 - 1/α)`, and the weighted mean inequality applies.
  have hamgm := geom_mean_le_arith_mean2_weighted α⁻¹.toNNReal (1 - α⁻¹).toNNReal
    (p ^ α * q ^ (1 - α)) q
    (by rw [← Real.toNNReal_add hw₁ hw₂, add_sub_cancel, Real.toNNReal_one])
  rw [Real.coe_toNNReal _ hw₁, Real.coe_toNNReal _ hw₂,
    rpow_mul_rpow_one_sub_rpow_inv_mul_rpow p hq0 hq hα0.ne'] at hamgm
  calc ENNReal.ofReal α * p
      ≤ ENNReal.ofReal α * (ENNReal.ofReal α⁻¹ * (p ^ α * q ^ (1 - α)) +
          ENNReal.ofReal (1 - α⁻¹) * q) := by gcongr; exact hamgm
    _ = p ^ α * q ^ (1 - α) + ENNReal.ofReal (α - 1) * q := by
      have h₁ : ENNReal.ofReal α * ENNReal.ofReal α⁻¹ = 1 := by
        rw [← ENNReal.ofReal_mul hα0.le, mul_inv_cancel₀ hα0.ne', ENNReal.ofReal_one]
      have h₂ : ENNReal.ofReal α * ENNReal.ofReal (1 - α⁻¹) = ENNReal.ofReal (α - 1) := by
        rw [← ENNReal.ofReal_mul hα0.le]; congr 1; field_simp
      rw [mul_add, ← mul_assoc _ (ENNReal.ofReal α⁻¹), h₁, one_mul,
        ← mul_assoc _ (ENNReal.ofReal (1 - α⁻¹)), h₂]

/-- The equality case of `ENNReal.ofReal_mul_le_rpow_mul_rpow_one_sub_add`: for `α > 1` and finite
`p` and `q`, `α p = p ^ α q ^ (1 - α) + (α - 1) q` exactly when `p = q`. Where `q = 0 < p` the
right side is `∞`; for `q > 0` and `p ≠ q` the strict tangent-line inequality
`Real.rpow_add_mul_rpow_sub_one_mul_sub_lt_rpow` at `q` makes the inequality strict. -/
theorem ofReal_mul_eq_rpow_mul_rpow_one_sub_add_iff {α : ℝ} (hα : 1 < α) {p q : ℝ≥0∞}
    (hp : p ≠ ∞) (hq : q ≠ ∞) :
    ENNReal.ofReal α * p = p ^ α * q ^ (1 - α) + ENNReal.ofReal (α - 1) * q ↔ p = q := by
  have hα0 : 0 < α := by linarith
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hq0 : q = 0
    · by_contra hp0
      rw [hq0] at hp0 h
      rw [zero_rpow_of_neg (by linarith),
        mul_top ((rpow_eq_zero_iff_of_pos hα0).not.mpr hp0), top_add] at h
      exact mul_ne_top ofReal_ne_top hp h
    by_contra hpq
    have h' := congrArg ENNReal.toReal h
    simp only [toReal_add (mul_ne_top (rpow_ne_top_of_nonneg hα0.le hp)
        (rpow_ne_top_of_ne_zero hq0 hq)) (mul_ne_top ofReal_ne_top hq),
      toReal_mul, ← toReal_rpow, toReal_ofReal hα0.le,
      toReal_ofReal (sub_nonneg.mpr hα.le)] at h'
    have hb : 0 < q.toReal := toReal_pos hq0 hq
    -- Multiplying `q ^ α + α q ^ (α - 1) (p - q) < p ^ α` by `q ^ (1 - α)` contradicts `h'`.
    have hlt := mul_lt_mul_of_pos_right
      (Real.rpow_add_mul_rpow_sub_one_mul_sub_lt_rpow hα toReal_nonneg hb.le
        fun e ↦ hpq ((toReal_eq_toReal_iff' hp hq).mp e))
      (Real.rpow_pos_of_pos hb (1 - α))
    have e₁ : q.toReal ^ α * q.toReal ^ (1 - α) = q.toReal := by
      rw [← Real.rpow_add hb, add_sub_cancel, Real.rpow_one]
    have e₂ : q.toReal ^ (α - 1) * q.toReal ^ (1 - α) = 1 := by
      rw [← Real.rpow_add hb, sub_add_sub_cancel, sub_self, Real.rpow_zero]
    have e : (q.toReal ^ α + α * q.toReal ^ (α - 1) * (p.toReal - q.toReal)) *
        q.toReal ^ (1 - α) = α * p.toReal - (α - 1) * q.toReal := by
      linear_combination e₁ + α * (p.toReal - q.toReal) * e₂
    linarith
  · rintro rfl
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [zero_rpow_mul_zero_rpow_one_sub, mul_zero, mul_zero, add_zero]
    rw [← rpow_add _ _ hp0 hp, add_sub_cancel, rpow_one]
    calc ENNReal.ofReal α * p = ENNReal.ofReal (1 + (α - 1)) * p := by rw [add_sub_cancel]
      _ = p + ENNReal.ofReal (α - 1) * p := by
        rw [ENNReal.ofReal_add zero_le_one (by linarith), ENNReal.ofReal_one, add_mul, one_mul]

/-- The product `x ^ y * x ^ z` is at most `x ^ (y + z)`, for every `x` and all real `y` and `z`;
this is the `ℝ≥0∞` form of `Real.le_rpow_add`. Away from `0` and `∞` it is an equality. At `0` and
at `∞` either the right side is `∞`, or one of the two factors on the left vanishes, or both
exponents vanish. -/
theorem le_rpow_add (x : ℝ≥0∞) (y z : ℝ) : x ^ y * x ^ z ≤ x ^ (y + z) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rcases lt_or_ge (y + z) 0 with hyz | hyz
    · simp [zero_rpow_of_neg hyz]
    rcases lt_or_ge 0 y with hy | hy
    · simp [zero_rpow_of_pos hy]
    rcases lt_or_ge 0 z with hz | hz
    · simp [zero_rpow_of_pos hz]
    obtain rfl : y = 0 := by linarith
    obtain rfl : z = 0 := by linarith
    simp
  rcases eq_or_ne x ∞ with rfl | hxtop
  · rcases lt_or_ge 0 (y + z) with hyz | hyz
    · simp [top_rpow_of_pos hyz]
    rcases lt_or_ge y 0 with hy | hy
    · simp [top_rpow_of_neg hy]
    rcases lt_or_ge z 0 with hz | hz
    · simp [top_rpow_of_neg hz]
    obtain rfl : y = 0 := by linarith
    obtain rfl : z = 0 := by linarith
    simp
  exact (rpow_add _ _ hx0 hxtop).ge

/-- Scaling the factors of `a ^ p * b ^ q` by `F⁻¹` and `G⁻¹` scales it by `(F ^ p * G ^ q)⁻¹`,
for finite `F` and `G` and nonnegative exponents. -/
theorem inv_mul_rpow_mul_inv_mul_rpow {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    {F G : ℝ≥0∞} (hF : F ≠ ∞) (hG : G ≠ ∞) (a b : ℝ≥0∞) :
    (F⁻¹ * a) ^ p * (G⁻¹ * b) ^ q = (F ^ p * G ^ q)⁻¹ * (a ^ p * b ^ q) := by
  rw [mul_rpow_of_nonneg _ _ hp, mul_rpow_of_nonneg _ _ hq, inv_rpow, inv_rpow,
    ENNReal.mul_inv (.inr (rpow_ne_top_of_nonneg hq hG)) (.inl (rpow_ne_top_of_nonneg hp hF))]
  ring

/-- The square root of a square in `ℝ≥0∞`, written as a real power: `(x ^ 2) ^ (1 / 2) = x`. -/
theorem sq_rpow_one_half (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← rpow_two, ← rpow_mul]
  norm_num

/-- The square root of `c x`, for `c : ℝ≥0`, is `√c` times the square root of `x`. -/
theorem coe_mul_rpow_inv_two (c : ℝ≥0) (x : ℝ≥0∞) :
    ((c : ℝ≥0∞) * x) ^ (2⁻¹ : ℝ) = NNReal.sqrt c * x ^ (2⁻¹ : ℝ) := by
  rw [mul_rpow_of_nonneg _ _ (by norm_num), ← coe_rpow_of_nonneg _ (by norm_num),
    ← one_div, ← NNReal.sqrt_eq_rpow]

/-- In `ℝ≥0∞`, `a ^ 2 ≤ b * c` if and only if `a ≤ b ^ (2 : ℝ)⁻¹ * c ^ (2 : ℝ)⁻¹`. -/
theorem sq_le_mul_iff {a b c : ℝ≥0∞} :
    a ^ 2 ≤ b * c ↔ a ≤ b ^ (2 : ℝ)⁻¹ * c ^ (2 : ℝ)⁻¹ := by
  rw [← mul_rpow_of_nonneg _ _ (by positivity), ← rpow_two, le_rpow_inv_iff (by positivity)]

/-- The `p`-th power, `p ≥ 0`, of the average of reals `b₀, …, bₙ ≥ 0`, computed in `ℝ≥0∞`: it is
the `p`-th power of the average of `ENNReal.ofReal b₀, …, ENNReal.ofReal bₙ`. -/
theorem ofReal_sum_range_div_rpow {p : ℝ} (hp : 0 ≤ p) {b : ℕ → ℝ} {n : ℕ}
    (hb : ∀ k ∈ Finset.range (n + 1), 0 ≤ b k) :
    ENNReal.ofReal (((∑ k ∈ Finset.range (n + 1), b k) / ((n : ℝ) + 1)) ^ p) =
      ((∑ k ∈ Finset.range (n + 1), ENNReal.ofReal (b k)) / ((n : ℝ≥0∞) + 1)) ^ p := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (div_nonneg (Finset.sum_nonneg hb) (by positivity)) hp,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_sum_of_nonneg hb,
    ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]

/-- A real power of `ENNReal.ofReal (a * r)` with `0 ≤ a` splits as a product, for every
exponent `d`. -/
theorem ofReal_mul_rpow {a : ℝ} (ha : 0 ≤ a) (r d : ℝ) :
    ENNReal.ofReal (a * r) ^ d = ENNReal.ofReal a ^ d * ENNReal.ofReal r ^ d := by
  rw [ofReal_mul ha, mul_rpow_of_ne_top ofReal_ne_top ofReal_ne_top]

/-- Squaring `ENNReal.ofReal (x ^ s) * b` doubles the exponent of the real weight `x ≥ 0`. -/
theorem sq_ofReal_rpow_mul {x : ℝ} (hx : 0 ≤ x) (s : ℝ) (b : ℝ≥0∞) :
    (ENNReal.ofReal (x ^ s) * b) ^ 2 = ENNReal.ofReal (x ^ (2 * s)) * b ^ 2 := by
  rw [mul_pow, ← ofReal_pow (Real.rpow_nonneg hx s), mul_comm (2 : ℝ)]
  congr 2
  exact (Real.rpow_mul_natCast hx s 2).symm

/-- For nonnegative bases and exponents, `ENNReal.ofReal` commutes with a product of real powers
`a ^ p * b ^ q`. -/
theorem ofReal_rpow_mul_ofReal_rpow {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (hq : 0 ≤ q) :
    ENNReal.ofReal a ^ p * ENNReal.ofReal b ^ q = ENNReal.ofReal (a ^ p * b ^ q) := by
  rw [ofReal_rpow_of_nonneg ha hp, ofReal_rpow_of_nonneg hb hq,
    ofReal_mul (Real.rpow_nonneg ha p)]

/-- A bound `X.toReal ≤ C A.toReal ^ s B.toReal ^ t` on the real parts of finite elements of
`ℝ≥0∞`, for `s, t ≥ 0`, gives the bound `X ≤ ofReal C * A ^ s * B ^ t` in `ℝ≥0∞`. -/
theorem le_ofReal_mul_rpow_mul_rpow_of_toReal_le {X A B : ℝ≥0∞} {C s t : ℝ} (hX : X ≠ ∞)
    (hA : A ≠ ∞) (hB : B ≠ ∞) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : X.toReal ≤ C * A.toReal ^ s * B.toReal ^ t) :
    X ≤ ENNReal.ofReal C * A ^ s * B ^ t := by
  rw [← ofReal_toReal hX, ← ofReal_toReal hA, ← ofReal_toReal hB,
    ofReal_rpow_of_nonneg toReal_nonneg hs, ofReal_rpow_of_nonneg toReal_nonneg ht,
    ← ofReal_mul' (by positivity), ← ofReal_mul' (by positivity)]
  exact ofReal_le_ofReal h

/-- For a positive real base, `ENNReal.ofReal` turns a sum of real exponents into a product of
powers. -/
theorem ofReal_rpow_add {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    ENNReal.ofReal (r ^ (a + b)) = ENNReal.ofReal (r ^ a) * ENNReal.ofReal (r ^ b) := by
  rw [← ofReal_mul (by positivity), Real.rpow_add hr]

/-- A common real power `r ^ a` of a nonnegative base in the terms of a finite product comes out of
`ENNReal.ofReal`, with no hypothesis on the other factors. -/
theorem ofReal_prod_rpow_mul_mul {ι : Type*} (s : Finset ι) {r : ℝ} (hr : 0 ≤ r) (a : ℝ)
    (v : ι → ℝ) (G : ℝ) :
    ENNReal.ofReal ((∏ i ∈ s, r ^ a * v i) * G) =
      ENNReal.ofReal (r ^ (a * s.card)) * ENNReal.ofReal ((∏ i ∈ s, v i) * G) := by
  rw [← Finset.pow_card_mul_prod, ← Real.rpow_mul_natCast hr, mul_assoc, ofReal_mul (by positivity)]

/-- For a positive real base, `ENNReal.ofReal (x ^ (a - 1)) = ofReal (x ^ a) * (ofReal x)⁻¹` for
every real exponent `a`. -/
theorem ofReal_rpow_sub_one {x : ℝ} (hx : 0 < x) (a : ℝ) :
    ENNReal.ofReal (x ^ (a - 1)) = ENNReal.ofReal (x ^ a) * (ENNReal.ofReal x)⁻¹ := by
  rw [← ofReal_inv_of_pos hx, ← ofReal_mul (by positivity), Real.rpow_sub_one hx.ne',
    div_eq_mul_inv]

/-- For a positive real base, `ENNReal.ofReal x = ofReal (x ^ a) * ofReal (x ^ (1 - a))` for every
real exponent `a`. -/
theorem ofReal_eq_ofReal_rpow_mul_ofReal_rpow {x : ℝ} (hx : 0 < x) (a : ℝ) :
    ENNReal.ofReal x = ENNReal.ofReal (x ^ a) * ENNReal.ofReal (x ^ (1 - a)) := by
  rw [← ofReal_rpow_add hx, add_sub_cancel, Real.rpow_one]

/-- For a positive real `x` and any real exponent `p`, dividing by `ENNReal.ofReal x` before
raising to the power `p` is multiplying by `ENNReal.ofReal (x ^ (-p))` afterwards. -/
theorem div_ofReal_rpow_of_pos {p x : ℝ} (hx : 0 < x) (a : ℝ≥0∞) :
    (a / ENNReal.ofReal x) ^ p = a ^ p * ENNReal.ofReal (x ^ (-p)) := by
  rw [div_eq_mul_inv, mul_rpow_eq_ite, ite_eq_right_iff.2 (by simp [hx]), inv_rpow, ← rpow_neg,
    ofReal_rpow_of_pos hx]

/-- For a positive real `x` and any real exponent `q`,
`ENNReal.ofReal (x⁻¹ ^ q) = (ENNReal.ofReal x)⁻¹ ^ q`. -/
theorem ofReal_inv_rpow {x : ℝ} (hx : 0 < x) (q : ℝ) :
    ENNReal.ofReal (x⁻¹ ^ q) = (ENNReal.ofReal x)⁻¹ ^ q := by
  rw [← ofReal_rpow_of_pos (inv_pos.2 hx), ofReal_inv_of_pos hx]

/-- For any nonnegative real base `x` and any real exponent `p`,
`ENNReal.ofReal (x ^ p) ≤ ENNReal.ofReal x ^ p`. Equality holds except when `x = 0` and `p < 0`,
where the left-hand side is `0` and the right-hand side is `∞`. -/
theorem ofReal_rpow_le {x p : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (x ^ p) ≤ ENNReal.ofReal x ^ p := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rcases eq_or_ne p 0 with rfl | hp <;> simp [Real.zero_rpow, *]
  · rw [ofReal_rpow_of_pos hx_pos]

/-- For a natural number `n ≠ 0` and any real exponent `q`, the power `(n : ℝ≥0∞) ^ q` is the real
power `(n : ℝ) ^ q`, cast to `ℝ≥0∞`. For `n = 0` and `q < 0` the left side is `∞` and the right side
is `0`. -/
theorem natCast_rpow_eq_ofReal {n : ℕ} (hn : n ≠ 0) (q : ℝ) :
    (n : ℝ≥0∞) ^ q = ENNReal.ofReal ((n : ℝ) ^ q) := by
  rw [← ofReal_natCast n, ofReal_rpow_of_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))]

/-- For `t > 0` and any real `r`, `ofReal t ^ r * (ofReal ((t / 2) ^ (-r)) * x ^ r) = (2 * x) ^ r`:
the power `t ^ r` of a height cancels the factor `(t / 2) ^ (-r)` of Chebyshev's inequality at half
that height, up to `2 ^ r`. -/
theorem ofReal_rpow_mul_ofReal_half_rpow_neg_mul {t : ℝ} (ht : 0 < t) (r : ℝ) (x : ℝ≥0∞) :
    ENNReal.ofReal t ^ r * (ENNReal.ofReal ((t / 2) ^ (-r)) * x ^ r) = (2 * x) ^ r := by
  have h2 : t ^ r * (t / 2) ^ (-r) = 2 ^ r := by
    rw [Real.rpow_neg (half_pos ht).le, Real.div_rpow ht.le zero_le_two]
    field_simp
  -- The factor `2` is neither `0` nor `∞`, so `(2 * x) ^ r = 2 ^ r * x ^ r` for every `r`.
  rw [← mul_assoc, ofReal_rpow_of_pos ht, ← ofReal_mul (by positivity), h2,
    ← ofReal_rpow_of_pos two_pos, ofReal_ofNat]
  simp [mul_rpow_eq_ite]

/-- For `p ∈ [0, 1]`, the weighted geometric mean `x ^ (1 - p) * y ^ p` dominates `min x y`. -/
theorem min_le_rpow_one_sub_mul_rpow (x y : ℝ≥0∞) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    min x y ≤ x ^ (1 - p) * y ^ p :=
  calc min x y = min x y ^ (1 - p) * min x y ^ p := by
        rw [mul_comm, rpow_mul_rpow_one_sub _ hp₀ hp₁]
    _ ≤ x ^ (1 - p) * y ^ p := mul_le_mul' (rpow_le_rpow (min_le_left _ _) (sub_nonneg.2 hp₁))
        (rpow_le_rpow (min_le_right _ _) hp₀)

/-- For `0 < p`, `a ^ p = ⨆ t < a, t ^ p` in `ℝ≥0∞`. -/
theorem rpow_eq_iSup_lt (a : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    a ^ p = ⨆ (t : ℝ≥0∞) (_ : t < a), t ^ p := by
  simp only [← ENNReal.iSup_rpow_of_pos hp, ENNReal.iSup_lt_eq_self]

/-- A nonpositive real power is antitone on `ℝ≥0∞`: `x ≤ y` gives `y ^ z ≤ x ^ z` for `z ≤ 0`. -/
theorem rpow_le_rpow_of_nonpos {x y : ℝ≥0∞} {z : ℝ} (hxy : x ≤ y) (hz : z ≤ 0) :
    y ^ z ≤ x ^ z := by
  obtain ⟨w, hw, rfl⟩ : ∃ w, 0 ≤ w ∧ z = -w := ⟨-z, neg_nonneg.mpr hz, (neg_neg z).symm⟩
  rw [rpow_neg, rpow_neg]
  exact ENNReal.inv_le_inv.mpr (rpow_le_rpow hxy hw)

/-- If `a ≤ c * b` with `c ≠ 0, ∞` and `s ≤ 0`, then `b ^ s ≤ c ^ (-s) * a ^ s`: a nonpositive power
is antitone, and the factor `c` comes out as `c ^ s`. -/
theorem rpow_le_rpow_neg_mul_of_le_mul {a b c : ℝ≥0∞} {s : ℝ} (hc₀ : c ≠ 0) (hc : c ≠ ∞)
    (hab : a ≤ c * b) (hs : s ≤ 0) : b ^ s ≤ c ^ (-s) * a ^ s := by
  calc
    b ^ s = c ^ (-s) * (b ^ s * c ^ s) := by
      rw [mul_comm (b ^ s), ← mul_assoc, ← rpow_add _ _ hc₀ hc, neg_add_cancel, rpow_zero, one_mul]
    _ = c ^ (-s) * (c * b) ^ s := by rw [mul_comm c b, mul_rpow_of_ne_zero_of_ne_top b hc₀ hc]
    _ ≤ c ^ (-s) * a ^ s := _root_.mul_le_mul_right (rpow_le_rpow_of_nonpos hab hs) _

/-- A real power at most `1` of an extended real `x ≥ 1` is at most `x`: the `ℝ≥0∞` counterpart of
`Real.rpow_le_self_of_one_le`. No sign condition on the exponent is needed. -/
theorem rpow_le_self_of_one_le {x : ℝ≥0∞} {z : ℝ} (hx : 1 ≤ x) (hz : z ≤ 1) : x ^ z ≤ x :=
  (rpow_le_rpow_of_exponent_le hx hz).trans_eq (rpow_one x)

/-- The norm factor `C ^ (1 / p)` of a change of measure by `C ≥ 1` in `Lᵖ`, for `1 ≤ p ≤ ∞`, is at
most `C`. -/
theorem toReal_ofReal_rpow_one_div_toReal_le {C : ℝ} (hC : 1 ≤ C) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (ENNReal.ofReal C ^ (1 / p).toReal).toReal ≤ C := by
  have hp' : (1 / p).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono one_ne_top
      (show 1 / p ≤ 1 by simpa using ENNReal.inv_le_one.2 hp)
  exact toReal_le_of_le_ofReal (by linarith)
    (rpow_le_self_of_one_le (one_le_ofReal.2 hC) hp')

/-- For finite `a` and exponents `0 < q ≤ p` in `ℝ≥0∞`, the power `a ^ (1/q - 1/p)` is finite,
since the exponent is nonnegative (with `1/∞` read as `0`). With `a = |Ω|` it is the factor of
Hölder's inequality comparing the `L^q` and `Lᵖ` norms on a domain of finite measure. -/
theorem rpow_inv_sub_inv_ne_top {a : ℝ≥0∞} (ha : a ≠ ∞) {q p : ℝ≥0∞} (hq : q ≠ 0) (hqp : q ≤ p) :
    a ^ (q.toReal⁻¹ - p.toReal⁻¹) ≠ ∞ := by
  refine ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 ?_) ha
  rcases eq_or_ne p ∞ with rfl | hp
  · simp
  · exact inv_anti₀ (ENNReal.toReal_pos hq (ne_top_of_le_ne_top hp hqp))
      (ENNReal.toReal_mono hp hqp)

/-- For `x < 1` and every real `p`, the constant `(1 - x ^ p)⁻¹ ^ (1 / p)` is finite. For
`p = p'.toReal` with `p' ≠ 0` it is the `ℓ^{p'}` norm of the geometric sequence `(x ^ k)_k`
(`MeasureTheory.eLpNorm_count_pow`), so that sequence lies in every `ℓ^{p'}`. -/
theorem rpow_inv_one_sub_rpow_ne_top {x : ℝ≥0∞} (hx : x < 1) (p : ℝ) :
    (1 - x ^ p)⁻¹ ^ (1 / p) ≠ ∞ := by
  rw [Ne, ENNReal.rpow_eq_top_iff, ENNReal.inv_eq_zero, ENNReal.inv_eq_top, one_div_pos,
    tsub_eq_zero_iff_le]
  rintro (⟨h, -⟩ | ⟨h, hp⟩)
  · exact ENNReal.sub_ne_top ENNReal.one_ne_top h
  · exact (ENNReal.rpow_lt_one hx hp).not_ge h

/-- Since `a ^ p = a ^ (p - q) * a ^ q` for `a ≠ 0, ∞`, a bound `a ^ (p - q) ≤ b ^ (p - q)` gives
`a ^ p ≤ b ^ (p - q) * a ^ q`, trading the power `p` of `a` for the power `q`. For `0 < p` the
case `a = 0` holds trivially, so only `a ≠ ∞` is assumed. -/
theorem rpow_le_rpow_sub_mul_rpow {a b : ℝ≥0∞} {p q : ℝ} (hp : 0 < p) (ha : a ≠ ∞)
    (h : a ^ (p - q) ≤ b ^ (p - q)) : a ^ p ≤ b ^ (p - q) * a ^ q := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_rpow_of_pos hp]
    exact zero_le
  rw [← sub_add_cancel p q, rpow_add _ _ ha0 ha, add_sub_cancel_right]
  gcongr

/-- For `ε ≠ 0`, every `y ∈ [x, z]` satisfies `y ^ d ≤ x ^ d + ε` once `z` is close enough to
`x`. -/
theorem eventually_forall_mem_Icc_rpow_le_add (x : ℝ≥0∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) (d : ℝ) :
    ∀ᶠ z in 𝓝 x, ∀ y ∈ Set.Icc x z, y ^ d ≤ x ^ d + ε := by
  rcases le_or_gt 0 d with hd | hd
  · rcases eq_or_ne (x ^ d) ∞ with hx | hx
    · exact Filter.Eventually.of_forall fun _ _ _ ↦ by simp [hx]
    filter_upwards [(continuous_rpow_const.tendsto x).eventually_lt_const
      (lt_add_right hx hε)] with z hz y hy
    exact (rpow_le_rpow hy.2 hd).trans hz.le
  · exact Filter.Eventually.of_forall fun _ y hy ↦
      (rpow_le_rpow_of_nonpos hy.1 hd.le).trans le_self_add

/-- For `x < r` and `ε ≠ 0` there is `η > 0` with `x + η ≤ r` such that every `y ∈ [x, x + η]`
satisfies `y ^ d ≤ x ^ d + ε`. -/
theorem exists_pos_forall_mem_Icc_rpow_le_add {x r ε : ℝ≥0∞} (hxr : x < r) (hε : ε ≠ 0) (d : ℝ) :
    ∃ η : ℝ≥0, 0 < η ∧ x + η ≤ r ∧ ∀ y ∈ Set.Icc x (x + η), y ^ d ≤ x ^ d + ε := by
  have hg : Filter.Tendsto (fun η : ℝ≥0 ↦ x + η) (𝓝 0) (𝓝 x) := by
    have hc : Continuous fun η : ℝ≥0 ↦ x + η := continuous_const.add continuous_coe
    simpa using hc.tendsto 0
  obtain ⟨η, ⟨hηr, hηd⟩, hη0⟩ := (((hg.eventually_lt_const hxr).and
    (hg.eventually (eventually_forall_mem_Icc_rpow_le_add x hε d))).filter_mono
    nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ≥0))
  exact ⟨η, hη0, hηr.le, hηd⟩

/-- For every finite `K`, every `c ≠ 0` and every nonzero exponent `δ`, some `r > 0` in `ℝ≥0` has
`K * r ^ δ < c`: small `r` when `δ > 0`, large `r` when `δ < 0`. This is the form of
`Real.exists_pos_mul_rpow_lt` in `ℝ≥0∞`. -/
theorem exists_nnreal_pos_mul_rpow_lt {K c : ℝ≥0∞} (hK : K ≠ ∞) (hc : c ≠ 0) {δ : ℝ}
    (hδ : δ ≠ 0) : ∃ r : ℝ≥0, 0 < r ∧ K * (r : ℝ≥0∞) ^ δ < c := by
  obtain ⟨n, hn, hlt⟩ := exists_nnreal_pos_mul_lt hK hc
  refine ⟨n ^ δ⁻¹, NNReal.rpow_pos hn, ?_⟩
  rwa [← coe_rpow_of_ne_zero (NNReal.rpow_pos hn).ne', NNReal.rpow_inv_rpow hδ, mul_comm]

/-- For a finite nonzero base `a`, the power `y ↦ a ^ y` is continuous in the real exponent. -/
theorem continuous_const_rpow (a : ℝ≥0∞) (h0 : a ≠ 0) (htop : a ≠ ∞) :
    Continuous fun y : ℝ ↦ a ^ y := by
  have ha : 0 < a.toReal := toReal_pos h0 htop
  rw [← ofReal_toReal htop]
  simp_rw [ofReal_rpow_of_pos ha]
  exact continuous_ofReal.comp (Real.continuous_const_rpow ha.ne')

/-- At a positive exponent `y`, the power `p ↦ x ^ p` is continuous in the real exponent for
every base `x`, including `0` and `∞`, whose powers are constant near `y`. -/
theorem continuousAt_const_rpow_of_pos (x : ℝ≥0∞) {y : ℝ} (hy : 0 < y) :
    ContinuousAt (fun p : ℝ ↦ x ^ p) y := by
  rcases eq_or_ne x 0 with rfl | h0
  · exact continuousAt_const.congr ((eventually_gt_nhds hy).mono fun p hp ↦
      (zero_rpow_of_pos hp).symm)
  rcases eq_or_ne x ∞ with rfl | htop
  · exact continuousAt_const.congr ((eventually_gt_nhds hy).mono fun p hp ↦
      (top_rpow_of_pos hp).symm)
  exact (continuous_const_rpow x h0 htop).continuousAt

/-- For a finite nonzero `c`, the roots `c ^ (1 / p)` tend to `1` as the real exponent `p` tends
to infinity. -/
theorem tendsto_rpow_one_div_atTop {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    Filter.Tendsto (fun p : ℝ ↦ c ^ (1 / p)) Filter.atTop (𝓝 1) := by
  simpa only [Function.comp_def, id, rpow_zero] using
    ((continuous_const_rpow c hc0 hc).tendsto 0).comp
      (tendsto_const_nhds.div_atTop Filter.tendsto_id)

/-- For a finite nonzero `c` and any `M : ℝ≥0∞`, `M * c ^ (1 / p)` tends to `M` as the real
exponent `p` tends to infinity. -/
theorem tendsto_const_mul_rpow_one_div_atTop (M : ℝ≥0∞) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    Filter.Tendsto (fun p : ℝ ↦ M * c ^ (1 / p)) Filter.atTop (𝓝 M) := by
  simpa only [mul_one] using
    Tendsto.const_mul (tendsto_rpow_one_div_atTop hc0 hc) (.inl one_ne_zero)

/-- A nonnegative real power, as a monotone continuous map of `ℝ≥0∞`, commutes with lower limits
along a nontrivial filter. -/
theorem liminf_rpow {ι : Type*} {l : Filter ι} [l.NeBot] (u : ι → ℝ≥0∞) {q : ℝ} (hq : 0 ≤ q) :
    Filter.liminf u l ^ q = Filter.liminf (fun i ↦ u i ^ q) l :=
  (monotone_rpow_of_nonneg hq).map_liminf_of_continuousAt u continuous_rpow_const.continuousAt

/-- A product of powers `a ^ r * b ^ s` with `0 < r` and `0 ≤ s` tends to `0` when `a` tends to
`0` and `b` is eventually bounded by a finite constant. The weights need not sum to `1`; the
geometric-mean case is `r + s = 1`. -/
theorem tendsto_rpow_mul_rpow_of_tendsto_zero {ι : Type*} {l : Filter ι} {a b : ι → ℝ≥0∞}
    {c : ℝ≥0∞} {r s : ℝ} (ha : Filter.Tendsto a l (𝓝 0)) (hb : ∀ᶠ i in l, b i ≤ c)
    (hc : c ≠ ∞) (hr : 0 < r) (hs : 0 ≤ s) :
    Filter.Tendsto (fun i ↦ a i ^ r * b i ^ s) l (𝓝 0) := by
  have h0 := ((continuous_rpow_const (y := r)).tendsto 0).comp ha
  rw [zero_rpow_of_pos hr] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using Tendsto.mul_const h0 (.inr (rpow_ne_top_of_nonneg hs hc)))
    (.of_forall fun _ ↦ zero_le) (hb.mono fun i hi ↦ ?_)
  exact mul_le_mul' le_rfl (rpow_le_rpow hi hs)

/-- As `ε → 0⁺` in `ℝ≥0`, `ε⁻¹ ^ d → ∞` for every positive exponent `d`. -/
theorem tendsto_inv_rpow_nhdsGT_zero {d : ℝ} (hd : 0 < d) :
    Filter.Tendsto (fun ε : ℝ≥0 ↦ (ε : ℝ≥0∞)⁻¹ ^ d) (𝓝[>] 0) (𝓝 ∞) := by
  have h0 : Filter.Tendsto (fun ε : ℝ≥0 ↦ (ε : ℝ≥0∞)) (𝓝[>] 0) (𝓝 0) :=
    (continuous_coe.tendsto' 0 0 coe_zero).mono_left nhdsWithin_le_nhds
  have hinv := (continuous_inv.tendsto (0 : ℝ≥0∞)).comp h0
  rw [inv_zero] at hinv
  have h := (continuous_rpow_const (y := d)).tendsto ∞ |>.comp hinv
  rwa [top_rpow_of_pos hd] at h

/-- A finite constant factor is absorbed by raising the exponent: for `d < d'`,
`c * ε⁻¹ ^ d ≤ ε⁻¹ ^ d'` for all small `ε > 0` in `ℝ≥0`. -/
theorem eventually_mul_inv_rpow_le {c : ℝ≥0∞} (hc : c ≠ ∞) {d d' : ℝ} (hdd' : d < d') :
    ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, c * (ε : ℝ≥0∞)⁻¹ ^ d ≤ (ε : ℝ≥0∞)⁻¹ ^ d' := by
  filter_upwards [(tendsto_inv_rpow_nhdsGT_zero (sub_pos.2 hdd')).eventually_const_lt hc.lt_top,
    self_mem_nhdsWithin] with ε hcε hε
  have h0 : (ε : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 coe_ne_top
  have htop : (ε : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (coe_ne_zero.2 (ne_of_gt hε))
  calc c * (ε : ℝ≥0∞)⁻¹ ^ d ≤ (ε : ℝ≥0∞)⁻¹ ^ (d' - d) * (ε : ℝ≥0∞)⁻¹ ^ d := by gcongr
    _ = (ε : ℝ≥0∞)⁻¹ ^ d' := by rw [← rpow_add _ _ h0 htop, sub_add_cancel]

/-- For `a, b : ℝ≥0` and any real exponent `d`, the inverse power of a product splits as the
product of the inverse powers in `ℝ≥0∞`. -/
theorem coe_mul_inv_rpow (a b : ℝ≥0) (d : ℝ) :
    ((a * b : ℝ≥0) : ℝ≥0∞)⁻¹ ^ d = (a : ℝ≥0∞)⁻¹ ^ d * (b : ℝ≥0∞)⁻¹ ^ d := by
  rw [coe_mul, ENNReal.mul_inv (.inr coe_ne_top) (.inl coe_ne_top),
    ENNReal.mul_rpow_of_ne_zero (ENNReal.inv_ne_zero.2 coe_ne_top)
      (ENNReal.inv_ne_zero.2 coe_ne_top)]

/-- For a nonzero `a : ℝ≥0` and any real exponent `d`, `(a : ℝ≥0∞)⁻¹ ^ d` is finite. -/
theorem coe_inv_rpow_ne_top {a : ℝ≥0} (ha : a ≠ 0) (d : ℝ) :
    (a : ℝ≥0∞)⁻¹ ^ d ≠ ∞ :=
  ENNReal.rpow_ne_top_of_ne_zero (ENNReal.inv_ne_zero.2 coe_ne_top)
    (ENNReal.inv_ne_top.2 (coe_ne_zero.2 ha))

/-- Raising the exponent strictly beats any nonzero constant factor: for `c ≠ 0` and `d < d'`,
`ε⁻¹ ^ d < c * ε⁻¹ ^ d'` for all small `ε > 0` in `ℝ≥0`. -/
theorem eventually_inv_rpow_lt_mul {c : ℝ≥0∞} (hc : c ≠ 0) {d d' : ℝ} (hdd' : d < d') :
    ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, (ε : ℝ≥0∞)⁻¹ ^ d < c * (ε : ℝ≥0∞)⁻¹ ^ d' := by
  filter_upwards [(tendsto_inv_rpow_nhdsGT_zero (sub_pos.2 hdd')).eventually_const_lt
      (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hc)), self_mem_nhdsWithin] with ε hcε hε
  have h0 : (ε : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 coe_ne_top
  have htop : (ε : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (coe_ne_zero.2 (ne_of_gt hε))
  have hpow0 : (ε : ℝ≥0∞)⁻¹ ^ d ≠ 0 := (rpow_pos (pos_iff_ne_zero.2 h0) htop).ne'
  have hpowtop : (ε : ℝ≥0∞)⁻¹ ^ d ≠ ∞ := rpow_ne_top_of_ne_zero h0 htop
  rw [ENNReal.inv_lt_iff_inv_lt, ← rpow_neg, neg_sub, rpow_sub _ _ h0 htop] at hcε
  exact (ENNReal.div_lt_iff (.inr hpow0) (.inr hpowtop)).mp hcε

/-- A quantity bounded below by `a * n ^ c` at every positive natural `n`, for some `a ≠ 0` and
`c > 0`, is infinite. -/
theorem eq_top_of_forall_mul_natCast_rpow_le {c : ℝ} (hc : 0 < c) {a T : ℝ≥0∞} (ha : a ≠ 0)
    (h : ∀ n : ℕ, n ≠ 0 → a * (n : ℝ≥0∞) ^ c ≤ T) : T = ∞ := by
  have hlim := Tendsto.const_mul ((tendsto_rpow_at_top hc).comp tendsto_nat_nhds_top)
    (Or.inl top_ne_zero) (a := a)
  rw [mul_top ha] at hlim
  exact top_le_iff.1 (le_of_tendsto hlim
    (Filter.eventually_atTop.2 ⟨1, fun n hn ↦ h n (Nat.one_le_iff_ne_zero.1 hn)⟩))

/-- The inverse square root of a real `x` is at most `‖x‖ₑ ^ (-1/2)`, as a value in `ℝ≥0∞`. The two
agree for `x > 0`; for `x ≤ 0` the left side is `0`. -/
theorem ofReal_inv_sqrt_le_enorm_rpow (x : ℝ) : ENNReal.ofReal (√x)⁻¹ ≤ ‖x‖ₑ ^ (-2⁻¹ : ℝ) := by
  rcases le_or_gt x 0 with hx | hx
  · simp [Real.sqrt_eq_zero'.mpr hx]
  rw [Real.inv_sqrt_eq_rpow, ← ofReal_rpow_of_pos hx, Real.eNorm_of_nonneg hx.le]
  norm_num

/-- For `0 < c`, `(c⁻¹ m)^(-1/2) = √c m^(-1/2)` in `ℝ≥0∞`, with `0⁻¹ = ∞`. -/
theorem ofReal_inv_mul_inv_rpow_inv_two {c : ℝ} (hc : 0 < c) (m : ℝ) :
    (ENNReal.ofReal (c⁻¹ * m))⁻¹ ^ (2⁻¹ : ℝ) =
      ENNReal.ofReal (Real.sqrt c) * (ENNReal.ofReal m)⁻¹ ^ (2⁻¹ : ℝ) := by
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hc.le),
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 (inv_pos.2 hc)).ne')
      (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_inv_of_pos (inv_pos.2 hc), inv_inv,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hc.le (by norm_num), Real.sqrt_eq_rpow, one_div]

/-- If `y > 0` and `y³ ≤ 2 |d|`, then `1 / √d ≤ √2 y^(-3/2)`, as values in `ℝ≥0∞`. This is the
decay at infinity of a kernel `1 / √d(x)` for a cubic `d` with leading coefficient `4`, with
`y = 1 + |x|`. -/
theorem ofReal_inv_sqrt_le_of_pow_three_le {d y : ℝ} (hy : 0 < y) (h : y ^ 3 ≤ 2 * |d|) :
    ENNReal.ofReal (√d)⁻¹ ≤ ENNReal.ofReal √2 * ENNReal.ofReal (y ^ (-(3 / 2 : ℝ))) := by
  rcases le_or_gt d 0 with hd | hd
  · simp [Real.sqrt_eq_zero'.mpr hd]
  rw [abs_of_pos hd] at h
  rw [← ofReal_mul (Real.sqrt_nonneg 2)]
  refine ofReal_le_ofReal ?_
  have hy3 : 0 < y ^ 3 / 2 := by positivity
  calc (√d)⁻¹ ≤ (√(y ^ 3 / 2))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr hy3) (Real.sqrt_le_sqrt (by linarith))
    _ = √2 * (y ^ 3) ^ (-1 / 2 : ℝ) := by
        rw [Real.sqrt_div' _ zero_le_two, inv_div, div_eq_mul_inv, Real.inv_sqrt_eq_rpow]
    _ = √2 * y ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast_mul hy.le]; norm_num

/-- For three distinct points `e₁, e₂, e₃` of a normed additive group, at most one of the factors
`‖z - eᵢ‖ₑ ^ (-1/2)` is large: the product of the three is at most a constant times their sum. -/
theorem exists_enorm_sub_rpow_neg_half_mul_le {E : Type*} [NormedAddGroup E] {e₁ e₂ e₃ : E}
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ z : E,
      ‖z - e₁‖ₑ ^ (-2⁻¹ : ℝ) * ‖z - e₂‖ₑ ^ (-2⁻¹ : ℝ) * ‖z - e₃‖ₑ ^ (-2⁻¹ : ℝ) ≤
        K * (‖z - e₁‖ₑ ^ (-2⁻¹ : ℝ) + ‖z - e₂‖ₑ ^ (-2⁻¹ : ℝ) + ‖z - e₃‖ₑ ^ (-2⁻¹ : ℝ)) := by
  set δ := min (min ‖e₁ - e₂‖ ‖e₁ - e₃‖) ‖e₂ - e₃‖
  have hδ : 0 < δ := lt_min (lt_min (norm_sub_pos_iff.mpr h₁₂) (norm_sub_pos_iff.mpr h₁₃))
    (norm_sub_pos_iff.mpr h₂₃)
  set k := ENNReal.ofReal (δ / 2) ^ (-2⁻¹ : ℝ)
  have hk : k ≠ ∞ := by simp [k, rpow_eq_top_iff, hδ]
  -- a point at distance at least `δ / 2` contributes a factor at most `k`
  have far {z e : E} (h : δ / 2 ≤ ‖z - e‖) : ‖z - e‖ₑ ^ (-2⁻¹ : ℝ) ≤ k :=
    rpow_le_rpow_of_nonpos (by rw [← ofReal_norm]; exact ofReal_le_ofReal h)
      (by norm_num)
  -- no point is within `δ / 2` of two of the `eᵢ`
  have near {z a b : E} (hab : δ ≤ ‖a - b‖) : δ / 2 ≤ ‖z - a‖ ∨ δ / 2 ≤ ‖z - b‖ := by
    by_contra! h
    have := norm_sub_le_norm_sub_add_norm_sub a z b
    rw [norm_sub_rev a z] at this
    linarith
  refine ⟨k * k, mul_ne_top hk hk, fun z ↦ ?_⟩
  set h₁ := ‖z - e₁‖ₑ ^ (-2⁻¹ : ℝ)
  set h₂ := ‖z - e₂‖ₑ ^ (-2⁻¹ : ℝ)
  set h₃ := ‖z - e₃‖ₑ ^ (-2⁻¹ : ℝ)
  have hδ₁₂ : δ ≤ ‖e₁ - e₂‖ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₁₃ : δ ≤ ‖e₁ - e₃‖ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₂₃ : δ ≤ ‖e₂ - e₃‖ := min_le_right _ _
  by_cases f₁ : δ / 2 ≤ ‖z - e₁‖
  · by_cases f₂ : δ / 2 ≤ ‖z - e₂‖
    · calc h₁ * h₂ * h₃ ≤ k * k * h₃ := by gcongr <;> exact far ‹_›
        _ ≤ k * k * (h₁ + h₂ + h₃) := by gcongr; exact le_add_self
    · have f₃ := (near hδ₂₃).resolve_left f₂
      calc h₁ * h₂ * h₃ ≤ k * h₂ * k := by gcongr <;> exact far ‹_›
        _ = k * k * h₂ := by ring
        _ ≤ k * k * (h₁ + h₂ + h₃) := by gcongr; exact le_add_self.trans le_self_add
  · have f₂ := (near hδ₁₂).resolve_left f₁
    have f₃ := (near hδ₁₃).resolve_left f₁
    calc h₁ * h₂ * h₃ ≤ h₁ * k * k := by gcongr <;> exact far ‹_›
      _ = k * k * h₁ := by ring
      _ ≤ k * k * (h₁ + h₂ + h₃) := by gcongr; exact le_self_add.trans le_self_add

/-- A bound on `(s / 2) ^ q * a` bounds `a`. -/
theorem le_two_rpow_mul_inv_rpow_mul {q : ℝ} {s a B : ℝ≥0∞} (hs : s ≠ 0) (hs' : s ≠ ∞)
    (h : (s / 2) ^ q * a ≤ B) : a ≤ 2 ^ q * (s ^ q)⁻¹ * B := by
  have hs2 : s / 2 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hs, ofNat_ne_top⟩
  have hs2' : s / 2 ≠ ∞ := div_ne_top hs' two_ne_zero
  rw [mul_le_iff_le_inv (rpow_pos (pos_iff_ne_zero.2 hs2) hs2').ne'
    (rpow_ne_top_of_ne_zero hs2 hs2')] at h
  convert h using 2
  rw [div_eq_mul_inv, mul_rpow_of_ne_zero hs (by simp), inv_rpow]
  rw [ENNReal.mul_inv
    (Or.inr (inv_ne_top.2 (rpow_pos two_pos ofNat_ne_top).ne'))
    (Or.inl (rpow_ne_top_of_ne_zero hs hs')), inv_inv, mul_comm]

/-- The constant that Marcinkiewicz interpolation at the height `2⁻¹ * t` produces from a weak-type
`(1, 1)` constant `A` and the `L^∞` constant `1`: the factor `2` of `2 * A` and the power
`2⁻¹ ^ (1 - p) = 2 ^ (p - 1)` combine into `2 * p * 2 ^ (p - 1) / (p - 1)`. -/
theorem ofReal_mul_inv_two_rpow_div_mul_two_mul (p : ℝ) (A : ℝ≥0∞) :
    ENNReal.ofReal (p * (2 : ℝ)⁻¹ ^ (1 - p) / (p - 1)) * (2 * A) =
      ENNReal.ofReal (2 * p * 2 ^ (p - 1) / (p - 1)) * A := by
  have hinv : ((2 : ℝ))⁻¹ ^ (1 - p) = 2 ^ (p - 1) := by
    rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_sub]
  have hsplit : 2 * p * 2 ^ (p - 1) / (p - 1) = 2 * (p * 2 ^ (p - 1) / (p - 1)) := by ring
  rw [hinv, hsplit, ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ofReal_ofNat]
  ring

/-- The real and extended forms of `x * x ^ q` agree everywhere, including at `0` and `∞`, provided
`q < 0` (both sides vanish at `∞`) or `x` is finite. -/
theorem ofReal_toReal_mul_rpow {x : ℝ≥0∞} {q : ℝ} (h : q < 0 ∨ x ≠ ∞) :
    ENNReal.ofReal (x.toReal * x.toReal ^ q) = x * x ^ q := by
  rcases eq_or_ne x ∞ with rfl | hx
  · simp [ENNReal.top_rpow_of_neg (h.resolve_right (by simp))]
  rcases eq_or_ne x 0 with rfl | hx₀
  · simp
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx, ENNReal.toReal_rpow,
    ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_ne_zero hx₀ hx)]

/-- `x ^ (1 - 1 / r) * y ≤ x + y ^ r` for `r ≥ 1`: whichever of `x` and `y ^ r` is larger
dominates the product. -/
theorem rpow_one_sub_inv_mul_le_add_rpow {r : ℝ} (hr : 1 ≤ r) (x y : ℝ≥0∞) :
    x ^ (1 - r⁻¹) * y ≤ x + y ^ r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hθ : 0 ≤ 1 - r⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hr)
  rcases le_or_gt (y ^ r) x with h | h
  · have hy : y ≤ x ^ r⁻¹ := by
      simpa only [ENNReal.rpow_rpow_inv hr0.ne'] using
        ENNReal.rpow_le_rpow h (inv_nonneg.2 hr0.le)
    calc x ^ (1 - r⁻¹) * y ≤ x ^ (1 - r⁻¹) * x ^ r⁻¹ := by gcongr
      _ = x := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ hθ (inv_nonneg.2 hr0.le), sub_add_cancel,
            ENNReal.rpow_one]
      _ ≤ x + y ^ r := le_self_add
  · have hx : x ^ (1 - r⁻¹) ≤ y ^ (r - 1) := by
      calc x ^ (1 - r⁻¹) ≤ (y ^ r) ^ (1 - r⁻¹) := ENNReal.rpow_le_rpow h.le hθ
        _ = y ^ (r - 1) := by
            rw [← ENNReal.rpow_mul]
            congr 1
            field_simp
    calc x ^ (1 - r⁻¹) * y ≤ y ^ (r - 1) * y := by gcongr
      _ = y ^ r := by rw [mul_comm, ← ENNReal.rpow_eq_mul_rpow_sub_one y hr]
      _ ≤ x + y ^ r := le_add_self

/-- A bound `‖a‖ ≤ ‖b‖ + ‖c‖` between norms, raised to a power `q ≥ 1` in `ℝ≥0∞`:
`‖a‖ₑ ^ q ≤ 2 ^ (q - 1) * (‖b‖ₑ ^ q + ‖c‖ₑ ^ q)`. -/
theorem enorm_rpow_le_two_rpow_mul_add_of_norm_le_add {E G H : Type*} [SeminormedAddGroup E]
    [SeminormedAddGroup G] [SeminormedAddGroup H] {a : E} {b : G} {c : H}
    (h : ‖a‖ ≤ ‖b‖ + ‖c‖) {q : ℝ} (hq : 1 ≤ q) :
    ‖a‖ₑ ^ q ≤ 2 ^ (q - 1) * (‖b‖ₑ ^ q + ‖c‖ₑ ^ q) := by
  have h' : ‖a‖ₑ ≤ ‖b‖ₑ + ‖c‖ₑ := by
    simpa only [← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      using ENNReal.ofReal_le_ofReal h
  exact (ENNReal.rpow_le_rpow h' (by linarith)).trans
    (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq)

/-- The power mean inequality `(x + y) ^ q ≤ 2 ^ (max q 1 - 1) * (x ^ q + y ^ q)` for every
`q ≥ 0`: the constant is `2 ^ (q - 1)` for `q ≥ 1` by convexity, and `1` for `q ≤ 1` by
subadditivity of `t ↦ t ^ q`. -/
theorem rpow_add_le_two_rpow_max_sub_one_mul_rpow_add_rpow (x y : ℝ≥0∞) {q : ℝ} (hq : 0 ≤ q) :
    (x + y) ^ q ≤ 2 ^ (max q 1 - 1) * (x ^ q + y ^ q) := by
  rcases le_total 1 q with h | h
  · rw [max_eq_left h]
    exact rpow_add_le_mul_rpow_add_rpow _ _ h
  · rw [max_eq_right h, sub_self, rpow_zero, one_mul]
    exact rpow_add_le_add_rpow _ _ hq h

/-- For `0 < r` and `0 ≤ p`, the `p`-th power of each term of a family `a` in `ℝ≥0∞` is at most
the `p`-th power `(∑' i, a i ^ r) ^ (p / r)` of the `ℓʳ` norm of the family. -/
theorem rpow_le_rpow_tsum_rpow_div {ι : Type*} (a : ι → ℝ≥0∞) (j : ι) {r p : ℝ} (hr : 0 < r)
    (hp : 0 ≤ p) : a j ^ p ≤ (∑' i, a i ^ r) ^ (p / r) := by
  rw [← rpow_rpow_div_cancel (a j) p hr.ne']
  gcongr
  exact le_tsum (fun i => a i ^ r) j

/-- `(2^{k+1})^t = 2^t 2^{tk}` for every real `t`. -/
theorem two_pow_succ_rpow (t : ℝ) (k : ℕ) :
    ((2 : ℝ≥0∞) ^ (k + 1)) ^ t = 2 ^ t * 2 ^ (t * k) := by
  rw [← rpow_natCast_mul, ← rpow_add _ _ two_ne_zero ofNat_ne_top]
  congr 1
  push_cast
  ring

private theorem one_le_two_rpow_abs (t : ℝ) : 1 ≤ (2 : ℝ≥0∞) ^ |t| := by
  simpa using rpow_le_rpow_of_exponent_le one_le_two (abs_nonneg t)

/-- On the dyadic block `2^k ≤ y ≤ 2^{k+1}`, the power `y^t` is at most `2^{|t|}` times its value
`2^{tk}` at the left end, for every real `t`. -/
theorem rpow_le_two_rpow_abs_mul_two_rpow_mul {y : ℝ≥0∞} {k : ℕ} (h₁ : 2 ^ k ≤ y)
    (h₂ : y ≤ 2 ^ (k + 1)) (t : ℝ) : y ^ t ≤ 2 ^ |t| * 2 ^ (t * k) := by
  rcases le_total 0 t with ht | ht
  · calc y ^ t ≤ ((2 : ℝ≥0∞) ^ (k + 1)) ^ t := rpow_le_rpow h₂ ht
      _ = 2 ^ |t| * 2 ^ (t * k) := by rw [abs_of_nonneg ht, two_pow_succ_rpow]
  · calc y ^ t ≤ ((2 : ℝ≥0∞) ^ k) ^ t := rpow_le_rpow_of_nonpos h₁ ht
      _ ≤ 2 ^ |t| * 2 ^ (t * k) := by
        rw [mul_comm t, rpow_natCast_mul]
        exact le_mul_of_one_le_left' (one_le_two_rpow_abs t)

/-- On the dyadic block `2^k ≤ y ≤ 2^{k+1}`, the value `2^{tk}` of the power `y^t` at the left end
is at most `2^{|t|} y^t`, for every real `t`. -/
theorem two_rpow_mul_le_two_rpow_abs_mul_rpow {y : ℝ≥0∞} {k : ℕ} (h₁ : 2 ^ k ≤ y)
    (h₂ : y ≤ 2 ^ (k + 1)) (t : ℝ) : (2 : ℝ≥0∞) ^ (t * k) ≤ 2 ^ |t| * y ^ t := by
  rcases le_total 0 t with ht | ht
  · rw [mul_comm t, rpow_natCast_mul]
    exact (rpow_le_rpow h₁ ht).trans (le_mul_of_one_le_left' (one_le_two_rpow_abs t))
  · have h : (2 : ℝ≥0∞) ^ (t * k) = 2 ^ |t| * ((2 : ℝ≥0∞) ^ (k + 1)) ^ t := by
      rw [two_pow_succ_rpow, abs_of_nonpos ht, ← mul_assoc,
        ← rpow_add _ _ two_ne_zero ofNat_ne_top, neg_add_cancel, rpow_zero, one_mul]
    rw [h]
    exact mul_le_mul' le_rfl (rpow_le_rpow_of_nonpos h₂ ht)

/-- For a finite base `b > 1`, an exponential bound `b ^ m ≤ b ^ (d * (n + k))` yields the ratio
bound `m / n ≤ d + d * k / n` in `ℝ≥0∞`. -/
theorem natCast_div_le_add_mul_div_of_pow_le_rpow {b : ℝ≥0∞} (hb₁ : 1 < b) (hbtop : b ≠ ∞)
    {m n k : ℕ} {d : ℝ≥0} (h : b ^ m ≤ b ^ ((d : ℝ) * (n + k))) :
    (m : ℝ≥0∞) / n ≤ (d : ℝ≥0∞) + (d : ℝ≥0∞) * k / n := by
  have hexp : (m : ℝ) ≤ (d : ℝ) * (n + k) := by
    by_contra! hlt
    exact (rpow_lt_rpow_of_exponent_lt hb₁ hbtop hlt).not_ge (by simpa [rpow_natCast] using h)
  have hcast : (m : ℝ≥0∞) ≤ (d : ℝ≥0∞) * n + (d : ℝ≥0∞) * k := by
    have hnn : (m : ℝ≥0) ≤ d * n + d * k := by
      rw [← mul_add]
      exact_mod_cast hexp
    exact_mod_cast hnn
  calc (m : ℝ≥0∞) / n
      ≤ ((d : ℝ≥0∞) * n + (d : ℝ≥0∞) * k) / n := ENNReal.div_le_div_right hcast _
    _ = (d : ℝ≥0∞) * n / n + (d : ℝ≥0∞) * k / n := ENNReal.add_div
    _ ≤ (d : ℝ≥0∞) + (d : ℝ≥0∞) * k / n := by gcongr; exact ENNReal.div_le_of_le_mul le_rfl

/-- For a nonzero `x : ℝ≥0`, natural `m`, and real exponent `y`,
`(((x⁻¹ ^ m : ℝ≥0) : ℝ≥0∞))⁻¹ ^ y = (x : ℝ≥0∞) ^ (y * m)`. -/
theorem coe_inv_pow_inv_rpow {x : ℝ≥0} (hx : x ≠ 0) (m : ℕ) (y : ℝ) :
    (((x⁻¹ ^ m : ℝ≥0) : ℝ≥0∞))⁻¹ ^ y = (x : ℝ≥0∞) ^ (y * m) := by
  rw [coe_pow, coe_inv hx, ENNReal.inv_pow, inv_inv, ← rpow_natCast, ← rpow_mul, mul_comm]

end ENNReal

namespace NNReal

/-- For a base greater than one, real powers are ordered exactly by their exponents. -/
theorem rpow_le_rpow_iff_of_one_lt {b : ℝ≥0} (hb : 1 < b) {x y : ℝ} :
    b ^ x ≤ b ^ y ↔ x ≤ y := by
  constructor
  · contrapose!
    exact rpow_lt_rpow_of_exponent_lt hb
  · exact rpow_le_rpow_of_exponent_le hb.le

/-- For `0 < x < 1` and real `y > 0`, the power `x ^ y` lies in `(0, 1)`. -/
theorem rpow_mem_Ioo {x : ℝ≥0} (hx : x ∈ Set.Ioo 0 1) {y : ℝ} (hy : 0 < y) :
    x ^ y ∈ Set.Ioo 0 1 :=
  ⟨rpow_pos hx.1, rpow_lt_one hx.2 hy⟩

/-- **Reciprocal radius interval dictionary.** For a base `c > 1`, the interval
`c ^ (-α/a) ≤ c ^ (-r) ≤ c ^ (-α/b)` is equivalent to `a ≤ α / r ≤ b` when
`r`, `a`, and `b` are positive. -/
theorem rpow_neg_mem_Icc_iff {c : ℝ≥0} (hc : 1 < c) (α r a b : ℝ)
    (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    c ^ (-r) ∈ Set.Icc (c ^ (-α / a)) (c ^ (-α / b)) ↔
      α / r ∈ Set.Icc a b := by
  simp only [Set.mem_Icc]
  rw [rpow_le_rpow_iff_of_one_lt hc, rpow_le_rpow_iff_of_one_lt hc]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · apply (le_div_iff₀ hr).2
      have := (div_le_iff₀ ha).1 h₁
      nlinarith
    · apply (div_le_iff₀ hr).2
      have := (le_div_iff₀ hb).1 h₂
      nlinarith
  · rintro ⟨h₁, h₂⟩
    constructor
    · have := (le_div_iff₀ hr).1 h₁
      exact (div_le_iff₀ ha).2 (by nlinarith)
    · have := (div_le_iff₀ hr).1 h₂
      exact (le_div_iff₀ hb).2 (by nlinarith)

/-- A rational lower bound on the ratio `α / r`, expressed as a comparison of powers.

For `r > 0`, the inequality `(b ^ (-α)) ^ q.den ≤ (b ^ (-r)) ^ q.num` is equivalent to
`q ≤ α / r`; the base is arbitrary above one. -/
theorem rpow_num_den_le_iff {b : ℝ≥0} (hb : 1 < b) (r : ℝ) (hr : 0 < r)
    (α : ℝ) (q : ℚ≥0) :
    (b ^ (-α)) ^ q.den ≤ (b ^ (-r)) ^ q.num ↔ (q : ℝ) ≤ α / r := by
  rw [← rpow_mul_natCast, ← rpow_mul_natCast, rpow_le_rpow_iff_of_one_lt hb,
    NNRat.cast_def, div_le_div_iff₀ (by exact_mod_cast q.den_pos) hr]
  constructor <;> intro h <;> nlinarith

/-- A rational upper bound on the ratio `α / r`, expressed as a comparison of powers.

For `r > 0`, the inequality `(b ^ (-r)) ^ q.num ≤ (b ^ (-α)) ^ q.den` is equivalent to
`α / r ≤ q`; the base is arbitrary above one. -/
theorem rpow_den_num_le_iff {b : ℝ≥0} (hb : 1 < b) (r : ℝ) (hr : 0 < r)
    (α : ℝ) (q : ℚ≥0) :
    (b ^ (-r)) ^ q.num ≤ (b ^ (-α)) ^ q.den ↔ α / r ≤ (q : ℝ) := by
  rw [← rpow_mul_natCast, ← rpow_mul_natCast, rpow_le_rpow_iff_of_one_lt hb,
    NNRat.cast_def, div_le_div_iff₀ hr (by exact_mod_cast q.den_pos)]
  constructor <;> intro h <;> nlinarith

/-- Bounding a maximum of rescaled constants: for `0 ≤ α ≤ 1`, `C = C₀ N / R ^ α / 2`, `M = D N`
and `ρ = R / 2`, the number `max (2 C) (2 M / ρ ^ α)` is at most `max C₀ (4 D) * R ^ (-α) * N`. -/
lemma max_two_mul_le_toNNReal {α C M ρ : ℝ≥0} {C₀ D N R : ℝ} (hα1 : (α : ℝ) ≤ 1)
    (hR : 0 < R) (hC₀ : 0 ≤ C₀) (hD : 0 ≤ D) (hN : 0 ≤ N) (hC : (C : ℝ) = C₀ * N / R ^ (α : ℝ) / 2)
    (hM : (M : ℝ) = D * N) (hρ : (ρ : ℝ) = R / 2) :
    max (2 * C) (2 * M / ρ ^ (α : ℝ)) ≤ (max C₀ (4 * D) * R ^ (-(α : ℝ)) * N).toNNReal := by
  have h2α : (2 : ℝ) ^ (α : ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hα1
  rw [Real.le_toNNReal_iff_coe_le (by positivity)]
  push_cast
  rw [hC, hM, hρ, Real.div_rpow hR.le zero_le_two, Real.rpow_neg hR.le]
  refine max_le ?_ ?_
  · calc 2 * (C₀ * N / R ^ (α : ℝ) / 2) = C₀ * (R ^ (α : ℝ))⁻¹ * N := by field_simp
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · calc 2 * (D * N) / (R ^ (α : ℝ) / 2 ^ (α : ℝ))
        = 2 * 2 ^ (α : ℝ) * D * (R ^ (α : ℝ))⁻¹ * N := by field_simp
      _ ≤ 2 * 2 * D * (R ^ (α : ℝ))⁻¹ * N := by gcongr
      _ ≤ _ := by
        rw [show (2 : ℝ) * 2 * D = 4 * D by ring]
        gcongr
        exact le_max_right _ _

/-- For distinct exponents `x₀ ≠ x₁`, the family `K * a ^ x` with `0 < a` takes any two nonzero
values `M₀` and `M₁` at `x₀` and `x₁`. -/
theorem exists_mul_rpow_eq {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁) {M₀ M₁ : ℝ≥0} (h₀ : M₀ ≠ 0)
    (h₁ : M₁ ≠ 0) : ∃ a K : ℝ≥0, 0 < a ∧ K * a ^ x₀ = M₀ ∧ K * a ^ x₁ = M₁ := by
  set a := (M₀ / M₁) ^ (x₀ - x₁)⁻¹
  have ha : 0 < a := by positivity
  refine ⟨a, M₀ * a ^ (-x₀), ha, ?_, ?_⟩
  · rw [mul_assoc, ← rpow_add ha.ne', neg_add_cancel, rpow_zero, mul_one]
  · have hx' : (x₀ - x₁)⁻¹ * (-x₀ + x₁) = -1 := by
      field_simp [sub_ne_zero.2 hx]
      ring
    rw [mul_assoc, ← rpow_add ha.ne', ← rpow_mul, hx', rpow_neg_one, inv_div,
      mul_div_cancel₀ _ h₀]

end NNReal

namespace Real

/-- For `y ≠ 0` and any real exponent `s`, the extended norm of `|y| ^ s` is `‖y‖ₑ ^ s`. -/
theorem eNorm_abs_rpow_of_ne_zero {y : ℝ} (hy : y ≠ 0) (s : ℝ) : ‖|y| ^ s‖ₑ = ‖y‖ₑ ^ s := by
  rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg y) _), Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_pos (abs_pos.2 hy)]

end Real

namespace TauCeti

/-- For `0 ≤ r`, the profile `s ↦ ENNReal.ofReal ((1 + s) ^ (-r))` is antitone on `[0, ∞)`. -/
theorem antitoneOn_ofReal_one_add_rpow_neg {r : ℝ} (hr : 0 ≤ r) :
    AntitoneOn (fun s : ℝ ↦ ENNReal.ofReal ((1 + s) ^ (-r))) (Set.Ici 0) :=
  fun a ha b _ hab ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
    (by linarith [Set.mem_Ici.1 ha]) (by linarith) (neg_nonpos.2 hr))

/-- For a positive exponent `a`, the map `x ↦ c * ‖x‖₊ ^ a` on a seminormed group tends to `0`
at `0`. -/
theorem tendsto_const_mul_nnnorm_rpow_nhds_zero {E : Type*} [SeminormedAddGroup E] (c : ℝ≥0)
    {a : ℝ} (ha : 0 < a) : Filter.Tendsto (fun x : E ↦ c * ‖x‖₊ ^ a) (𝓝 0) (𝓝 0) := by
  have h : Continuous fun x : E ↦ c * ‖x‖₊ ^ a :=
    continuous_const.mul ((NNReal.continuous_rpow_const ha.le).comp continuous_nnNorm)
  simpa [NNReal.zero_rpow ha.ne'] using h.tendsto 0

/-- For `γ > 0` and a monotone `a : ℝ → ℝ≥0∞` with `a(s₁) ≠ 0`, the set of `r > 0` with
`r ^ γ a(r) ≤ ENNReal.ofReal b` is bounded above for every finite cutoff `b : ℝ`. -/
theorem bddAbove_setOf_ofReal_rpow_mul_le {γ : ℝ} (hγ : 0 < γ) {a : ℝ → ℝ≥0∞} (ha : Monotone a)
    {s₁ : ℝ} (hs₁ : a s₁ ≠ 0) (b : ℝ) :
    BddAbove {r : ℝ | 0 < r ∧ ENNReal.ofReal (r ^ γ) * a r ≤ ENNReal.ofReal b} := by
  -- Beyond `s₁`, `a` is at least `α = min (a s₁) 1`, which is neither `0` nor `∞`.
  set α := min (a s₁) 1
  have hαtop : α ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  have hα : 0 < α.toReal :=
    ENNReal.toReal_pos (lt_min (pos_iff_ne_zero.2 hs₁) zero_lt_one).ne' hαtop
  refine ⟨max s₁ ((max b 0 / α.toReal) ^ γ⁻¹), fun r hr ↦ ?_⟩
  by_contra hrM
  rw [not_le, max_lt_iff] at hrM
  have hlt : max b 0 < r ^ γ * α.toReal := by
    rw [← div_lt_iff₀ hα]
    calc max b 0 / α.toReal
        = ((max b 0 / α.toReal) ^ γ⁻¹) ^ γ := (Real.rpow_inv_rpow (by positivity) hγ.ne').symm
      _ < r ^ γ := Real.rpow_lt_rpow (by positivity) hrM.2 hγ
  refine hr.2.not_gt ((ENNReal.ofReal_le_ofReal (le_max_left b 0)).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right b 0)).2 hlt) |>.trans_le ?_)
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _), ENNReal.ofReal_toReal hαtop]
  exact mul_le_mul_right ((min_le_left _ _).trans (ha hrM.1.le)) _

end TauCeti
