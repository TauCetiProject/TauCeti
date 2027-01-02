/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Algebra.Order.BigOperators.Fin
import TauCeti.Algebra.Order.Floor.Semifield
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling

/-!
# Elementary bounds on real powers

For `0 < x` and `|log x · y| ≤ 1`, `|x ^ y - 1| ≤ 2 |log x · y|`: a power with a small
logarithm is close to `1`. Likewise, for `0 < u` and any
exponent `p ∈ [p₁, p₂]`, `u ^ p ≤ u ^ p₁ + u ^ p₂`, which dominates `u ^ (Re s - 1)` for all
`u > 0` by the sum of its endpoint powers as `s` varies in a vertical strip `σ₁ ≤ Re s ≤ σ₂`.

A base at least `2` raised to a negative exponent of size at least `1` is at most `1 / 2`. This
is the shape in which the local ratio of an Euler factor is bounded away from `1`, so that the
denominator `1 - y ^ (-s)` stays bounded below. For a base `q ≥ 1` and natural numbers with
`2n < M`, `q ^ n √q ≤ q ^ (M / 2)`: this is how a count of at most `q ^ n √q` objects, each weighted
by `q ^ (-M / 2)`, is bounded by `1`, as for the step weights of Kneser's neighbour method.

The weight `t ^ (1 / log z) / log t` is antitone on `(1, z]`
(`Real.antitoneOn_rpow_inv_log_div_log`): as `t` grows to `z` the power grows by a factor at most
`exp (1 - log s / log t)`, which is at most `log t / log s`.

A negative power reverses a comparison up to a constant: if `0 < x ≤ a y` with `a ≥ 0` (so that
`a` and `y` are positive), then `y ^ (-q) ≤ a ^ q x ^ (-q)` for `q ≥ 0`. This dominates a
power `y ^ (-q)` by a shifted power such as `(T + |s|) ^ (-q)` when `T + |s|` is at most a
multiple of `y`, as in splitting an integral of a decaying integrand.

For nonnegative factors whose product is at least `t > 0`, splitting their common exponent
as `a + b` with `b ≤ 0` bounds the product of powers by `t ^ b` times the product of `a`-th powers.

The pointwise bound `TauCeti.one_add_abs_rpow_mul_exp_neg_le` controls an exponential weight
under a logarithmic lower bound by a real power of `1 + |x|`.

A quantity that is bounded near `t = 0` and of order `t ^ (-a)` away from it, with `a ≥ 0`, is of
order `(1 + t) ^ (-a)` for all `t ≥ 0`. This joins a uniform bound to a homogeneous decay estimate.

For any `θ < 1` and any exponent `β`, some base `τ ∈ (0, 1)` has `θ < τ ^ β`. This is how a
geometric ratio is chosen in iteration arguments, such as the absorption lemma. Dually, for any
`ρ < 1` and any base `b`, some exponent `θ ∈ (0, 1)` has `b ^ θ * ρ < 1`: the factor `b ^ θ` lost
by interpolating with a small parameter `θ` does not destroy a contraction constant `ρ`.

For `0 < w < 1` and exponents `a < b` with `0 < b`, some base `δ > 0` has `δ ^ b < w < δ ^ a`. This
is how a threshold is chosen when a function is split by the size of its coordinates, so that two
error terms with different exponents are both small on a prescribed scale.

A real number `A < √x` is at most `x ^ a` for some exponent `0 < a < 1 / 2`, since `x ^ a` is
continuous in `a` at `1 / 2` for `x ≠ 0`. This turns a strict gain over a square-root bound into a
power bound with exponent strictly below `1 / 2`, as in the finite tests for Rademacher type and
cotype.

For `0 < α` and `0 < b`, every multiple `c r ^ α` is at most `b` for some `r ∈ (0, 1]`. This is
how a small scale is chosen to absorb a term `c r ^ α X` into `X` in a priori estimates. The
bound can be had at every small scale at once: some `ε₀ > 0` has `c ε ^ α ≤ b` for all
`0 < ε ≤ ε₀`, as when one remainder term must be small uniformly in a parameter. Likewise,
for `0 < α`, every `c (ε ^ (1 + α) + ε ^ α)` is at most `b > 0` at some scale `ε ∈ (0, ε₀]`, as
when interpolation inequalities absorb a Hölder constant.

For `0 < c` and `1 < X₀`, a constant `K` in front of `X ^ B` is absorbed into a larger power:
`K X ^ B ≤ X ^ D y` for `X₀ ≤ X` and `c ≤ y`. This is how a growth bound and a lower bound at a
centre combine into the relative bound used by Jensen's and Landau's lemmas.

For `1 ≤ p`, the graph of `u ↦ u ^ p` on `[0, ∞)` lies above each of its tangent lines:
`v ^ p + p * v ^ (p - 1) * (u - v) ≤ u ^ p`, strictly so when `1 < p` and `u ≠ v`. Conversely,
for `0 ≤ p ≤ 1`, `u ≥ 0`, and `v > 0`, concavity reverses the inequality:
`u ^ p ≤ v ^ p + p * v ^ (p - 1) * (u - v)`. These are the convex and concave forms of
Bernoulli's inequality made homogeneous, giving first-order optimality tests and secant-tangent
comparisons for real powers. Dropping a negative term from the concave form gives
`u ^ p ≤ v ^ p + v ^ (p - 1) * u`, which splits a Hölder modulus of continuity into a uniform error
and a Lipschitz modulus at the scale `v`.

For `t ∈ [0, 1]` and any exponent `r`, the sum `(1 - t) ^ r + t ^ r` is positive, so it can be
used as the normalizing denominator of a pair of weights.

If `1 ≤ C`, `D < n` and `C ^ (D / (n - D)) < B + 1`, then `(⌊C B⌋₊ + 1) ^ D < (B + 1) ^ n`. This
is the counting step of Siegel's lemma: it compares the integer points of a box with the cells
of a partition of the image of that box under `D` linear forms.

If `2 ≤ d ^ (p - 2)`, then `d ^ (-p) ≤ 1 / (2 d ^ 2)`. So when `d` is the reduced denominator of
a rational `q`, an error `|ξ - q|` strictly below `d ^ (-p)` is strictly below `1 / (2 d ^ 2)`,
which is the hypothesis of Legendre's theorem `Real.exists_rat_eq_convergent`.

If `2 ≤ q ≤ q'` and `q ^ p < q (q + q')`, then `q ^ (p - 1) < 2 q'`, so
`(p - 1) log q < log 2 + log q'`. Hence `t < log q' / log q` once `log 2 < (p - 1 - t) log q`.
This reads off the growth of consecutive continued-fraction denominators from the lower error
bound `1 / (q (q + q')) < |ξ - p / q|`.

For `s ≥ 0` the weight `(1 + ‖x‖) ^ s` on a seminormed group is subadditive up to the constant
`2 ^ s`. This is the weight inequality behind product estimates in weighted sequence spaces. The
weight `1 + ‖x‖` itself is submultiplicative: `1 + ‖x + y‖ ≤ (1 + ‖x‖) (1 + ‖y‖)`. For a
nonpositive exponent `p` and points at distance at most `1`, the weight `(1 + ‖x‖) ^ p` at `x`
is at most `2 ^ (-p)` times the weight at `y`; this compares a weight on a unit interval with its
value at an endpoint.

For nonpositive exponents `α ≤ 0`, `t ↦ t ^ α` is antitone on `(0, ∞)`, so unit-step differences
of the antiderivative `t ↦ t ^ (α + 1) / (α + 1)` bracket `x ^ α`:
`((x + 1) ^ (α + 1) - x ^ (α + 1)) / (α + 1) ≤ x ^ α` for every `0 < x` and `α ≤ 0`, and
`x ^ α ≤ (x ^ (α + 1) - (x - 1) ^ (α + 1)) / (α + 1)` for `1 ≤ x` and `-1 < α ≤ 0` (including the
endpoint `x = 1` where `(x - 1) ^ (α + 1) = 0`). Telescoping these bounds controls discrete power
sums `∑ j ^ α` in the sublinear regime `-1 < α ≤ 0`.

For `p ≤ 1` and `0 < a`, `t ↦ t ^ p` is Lipschitz on `[a, ∞)` with constant `|p| a ^ (p - 1)`
(`Real.lipschitzOnWith_rpow_const_Ici`), the supremum of the absolute value of its derivative
there. Consequently the truncated power `r ↦ max s r ^ p` is Lipschitz on `[a, ∞)` with the same
constant (`Real.lipschitzOnWith_max_rpow_const_Ici`), which controls how it depends on the
truncation level `r`.

For every real exponent `β` and `0 ≤ t ≤ x`, `(x + t) ^ β ≤ max 1 (2 ^ β) * x ^ β`, bounding a
power of either sign uniformly across `[x, 2 * x]` as needed for derivative remainder bounds on
dyadic intervals.

For `0 < b` and `0 ≤ ε ≤ 1`, `b ^ ε - b ^ (-ε) ≤ 2 (b - 1) ε`. With `b = 2` this bounds the
length `(2 ^ ε - 2 ^ (-ε)) X` of the window `(2 ^ (-ε) X, 2 ^ ε X)` on which a sharp cutoff at
`X` and its smoothing at scale `ε` differ.

For a natural number `n ≤ x` and every real exponent `p`, `n ^ p ≤ max 1 (x ^ p)`. This bounds
all the weights `n ^ p` of a partial sum `∑_{n ≤ x}` at once, whatever the sign of `p`.

For `x ≥ 0`, `a > 0`, and either `x ≥ 1` or `⌊y⌋₊ < a`, the sum of roots `x ^ (1 / k)` over
`a ≤ k ≤ ⌊y⌋₊` is bounded by `(y + 1 - a)⁺ * x ^ (1 / a)`: the roots are nonincreasing in `k`
for `x ≥ 1`, while for `⌊y⌋₊ < a` the sum is empty. In particular, taking `y = Real.logb b x`
with `1 < b` satisfies `⌊y⌋₊ = 0 < a` automatically when `0 ≤ x < 1`.

For `0 < δ ≤ 1 / 2`, `δ ≤ ε / 2` and `θ ≤ 1`, `1 - ε ≤ (1 + δ)⁻¹ ^ θ` and
`((1 - δ) ^ θ)⁻¹ ≤ 1 + ε`. This turns a two-sided relative bound `(1 - δ) A ≤ B ≤ (1 + δ) A`
between positive quantities into a relative bound of size `ε` between their powers of exponent
`θ ≤ 1`, such as the negative powers of comparable operators.

For `0 ≤ b ≤ a`, `l ∈ [0, 1]` and `0 ≤ α ≤ 1`,
`(l a + (1 - l) b) ^ α ≤ l ^ α a ^ α + (1 - l ^ α) b ^ α`: the concavity of `x ↦ x ^ α` compares
the pairs `(l a, b)` and `(l b, l a + b - l b)`, which have the same sum. This is Enger's
two-number inequality, the induction step of the power inequality for a reliability function.

For `0 ≤ x` and `0 < ε ≤ 1`, `log (x + 1) ≤ x ^ ε / ε`. Unlike Mathlib's `Real.log_le_rpow_div`
for `log x`, the shifted logarithm is dominated by the power of `x` itself, so a coefficient bound
`log (n + 1)` becomes a power bound `n ^ ε / ε` at every `n ≥ 0`. Applying `Real.log_le_rpow_div`
at exponent `ε / p` and raising both sides to the `p`-th power bounds the powers of the logarithm
on `x ≥ 1`: `(log x) ^ p ≤ (p / ε) ^ p * x ^ ε` for every `p ≥ 0`. The condition `1 ≤ x` is needed
both for `0 ≤ log x` and for the case `p = 0`, where the statement reduces to `1 ≤ x ^ ε`.

In a monotone real sequence `a : Fin n → ℝ` of terms at least `1` whose product is at most `V`,
the `i`-th term is at most the real root `V ^ (1 / (n - i))`, where `n - i ≥ 1` is the length of
the tail that term starts. This is the root form of `Fin.le_of_prod_le_pow_of_monotone`, in which
a bound on a product of ordered successive minima bounds each minimum.

## Main results

* `Real.abs_rpow_sub_one_le`: `|x ^ y - 1| ≤ 2 |log x · y|` for `0 < x` and `|log x · y| ≤ 1`.
* `Real.rpow_le_rpow_add_rpow_of_mem_Icc`: `u ^ p ≤ u ^ p₁ + u ^ p₂` for `0 < u` and
  `p ∈ Set.Icc p₁ p₂`.
* `Real.rpow_add_one_le_rpow_mul`: `x ^ (s + 1) ≤ X ^ s * x` for `0 < X ≤ x` and `s ≤ 0`.
* `Real.rpow_le_rpow_sub_mul_rpow_of_le`: `x ^ γ ≤ T ^ (γ - β) * x ^ β` for `0 ≤ x ≤ T`,
  `β ≤ γ` and `0 < γ`.
* `Real.rpow_neg_div_pow`: `(b ^ (-(p : ℝ) / q)) ^ q = 1 / b ^ p` for `b ≥ 0` and `q ≠ 0`.
* `Real.rpow_neg_div_lt_iff` and `Real.lt_rpow_neg_div_iff`: `b ^ (-p / q) < u ↔ 1 < u ^ q * b ^ p`
  and `u < b ^ (-p / q) ↔ u ^ q * b ^ p < 1` for `b > 0`, `u ≥ 0`, and `q ≠ 0`.
* `Real.rpow_neg_inv_natCast_mem_ball`: `x ^ (-1 / n)` lies in the ball of radius `r > 0` about `0`
  for `x > (r ^ n)⁻¹` and `n ≠ 0`.
* `Real.sum_Icc_floor_rpow_one_div_le`:
  `∑ k ∈ Finset.Icc a ⌊y⌋₊, x ^ ((1 : ℝ) / k) ≤ max (y + 1 - a) 0 * x ^ ((1 : ℝ) / a)` for
  `x ≥ 0`, `a > 0`, and either `1 ≤ x` or `⌊y⌋₊ < a`.
* `Real.sum_Icc_floor_logb_rpow_one_div_le`: logarithmic-cutoff specialization of
  `Real.sum_Icc_floor_rpow_one_div_le` at `y = Real.logb b x` for `1 < b` and `0 ≤ x`.
* `Real.rpow_neg_le_half`: `y ^ (-s) ≤ 1 / 2` for `2 ≤ y` and `1 ≤ s`.
* `Real.pow_mul_sqrt_le_rpow_div_two`: `q ^ n √q ≤ q ^ (M / 2)` for `1 ≤ q` and `2n < M`.
* `Real.rpow_neg_le_mul_rpow_neg`: `y ^ (-q) ≤ a ^ q x ^ (-q)` for `0 < x ≤ a y`, `a ≥ 0` and
  `q ≥ 0`.
* `Real.finsetProd_rpow_add_le`: a positive lower bound for a product of nonnegative factors
  bounds the nonpositive part of a split exponent.
* `Real.exists_pos_lt_one_lt_rpow`: for `θ < 1` and any `β`, some `τ ∈ (0, 1)` has `θ < τ ^ β`.
* `Real.exists_rpow_lt_and_lt_rpow`: for `0 < w < 1`, `0 < b` and `a < b`, some `δ > 0` has
  `δ ^ b < w < δ ^ a`.
* `Real.exists_mem_Ioo_rpow_mul_lt_one`: for `ρ < 1` and any `b`, some `θ ∈ (0, 1)` has
  `b ^ θ * ρ < 1`.
* `Real.exists_pos_lt_one_half_le_rpow_of_lt_sqrt`: for `A < √x`, some `a ∈ (0, 1 / 2)` has
  `A ≤ x ^ a`.
* `Real.exists_pos_forall_mul_rpow_le`: for `0 < α` and `0 < b`, some `ε₀ > 0` has
  `c ε ^ α ≤ b` for every `0 < ε ≤ ε₀`.
* `Real.exists_forall_mul_le_mul_rpow`: for `α < 1` and `0 < ε`, some `δ > 0` has
  `K ℓ ≤ ε ℓ ^ α` for every `0 ≤ ℓ ≤ δ`.
* `Real.exists_mul_rpow_le_rpow_mul`: for `0 < c` and `1 < X₀`, some `D` has `K X ^ B ≤ X ^ D y`
  whenever `X₀ ≤ X` and `c ≤ y`.
* `Real.rpow_add_mul_rpow_sub_one_mul_sub_le_rpow`,
  `Real.rpow_add_mul_rpow_sub_one_mul_sub_lt_rpow`, and
  `Real.rpow_le_rpow_add_mul_rpow_sub_one_mul_sub`: convex and concave tangent-line inequalities
  for `u ↦ u ^ p`.
* `Real.rpow_le_rpow_add_rpow_sub_one_mul`: `u ^ p ≤ v ^ p + v ^ (p - 1) * u` for `0 ≤ p ≤ 1`,
  `0 ≤ u` and `0 < v`.
* `Real.one_sub_rpow_add_rpow_pos`: `0 < (1 - t) ^ r + t ^ r` for `t ∈ [0, 1]`.
* `Real.floor_mul_add_one_pow_lt`: `(⌊C B⌋₊ + 1) ^ D < (B + 1) ^ n` for `1 ≤ C`, `D < n` and
  `C ^ (D / (n - D)) < B + 1`.
* `Real.rpow_neg_le_one_div_two_mul_sq`: `d ^ (-p) ≤ 1 / (2 d ^ 2)` for `2 ≤ d ^ (p - 2)`.
* `Real.lt_log_div_log_of_rpow_lt`: `t < log q' / log q` for `2 ≤ q ≤ q'`,
  `q ^ p < q (q + q')` and `log 2 < (p - 1 - t) log q`.
* `Real.rpow_le_rpow_sub_sub_one_rpow_div` and `Real.add_one_rpow_sub_rpow_div_le_rpow`: unit
  backward- and forward-difference bounds on `t ↦ t ^ (α + 1) / (α + 1)` comparing with `x ^ α`
  for `α ≤ 0`.
* `Real.rpow_add_one_sub_one_le_mul_sum_range`: the telescoped forward-difference bound
  `(n + 1) ^ β - 1 ≤ β ∑_{k < n} (k + 1) ^ (β - 1)` for `0 ≤ β ≤ 1`.
* `Real.add_rpow_le_max_two_rpow_mul`: `(x + t) ^ β ≤ max 1 (2 ^ β) * x ^ β` for `0 ≤ t ≤ x`
  and every real `β`.
* `Real.rpow_sub_rpow_neg_le`: `b ^ ε - b ^ (-ε) ≤ 2 (b - 1) ε` for `0 < b` and `0 ≤ ε ≤ 1`.
* `Real.natCast_rpow_le_max_one_rpow`: `n ^ p ≤ max 1 (x ^ p)` for a natural number `n ≤ x` and
  every real `p`.
* `Real.log_add_one_le_rpow_div`: `log (x + 1) ≤ x ^ ε / ε` for `0 ≤ x` and `0 < ε ≤ 1`.
* `Real.one_sub_le_inv_rpow_and_inv_rpow_le`: `1 - ε ≤ (1 + δ)⁻¹ ^ θ` and
  `((1 - δ) ^ θ)⁻¹ ≤ 1 + ε` for `0 < δ ≤ 1 / 2`, `δ ≤ ε / 2` and `θ ≤ 1`.
* `Real.rpow_mul_add_mul_le`: `(l a + (1 - l) b) ^ α ≤ l ^ α a ^ α + (1 - l ^ α) b ^ α` for
  `0 ≤ b ≤ a`, `l ∈ [0, 1]` and `0 ≤ α ≤ 1`.
* `Real.le_mul_one_add_rpow_neg`: `u ≤ ((M + A) 2 ^ a + B) (1 + t) ^ (-a)` if `u ≤ M` and, for
  `t ≠ 0`, `u ≤ A t ^ (-a) + B (1 + t) ^ (-a)`, where `0 ≤ t` and `0 ≤ a`, `A`, `B`, `M`.
* `Real.antitoneOn_rpow_inv_log_div_log`: `t ^ (1 / log z) / log t` is antitone on `(1, z]`.
* `Real.one_sub_two_mul_rpow_neg_half_le`: `(1 - 2 s) ^ (-1/2) ≤ 1 + s + 3 s ^ 2 / 2 + 5 s ^ 3`
  for `0 ≤ s ≤ 1/8`.
* `TauCeti.log_rpow_le_div_rpow_mul_rpow` and `TauCeti.log_pow_le_div_pow_mul_rpow`:
  `(log x) ^ p ≤ (p / ε) ^ p * x ^ ε` for `1 ≤ x`, `0 < ε` and a real `p ≥ 0` or a natural `p`.
* `TauCeti.sqrt_mul_log_sq_le_div_sq_mul_rpow`: `√x * (log x) ^ 2 ≤ (2 / ε) ^ 2 * x ^ (1 / 2 + ε)`
  for `1 ≤ x` and `0 < ε`.
* `TauCeti.one_add_norm_add_rpow_le`: `(1 + ‖x + y‖) ^ s ≤ 2 ^ s ((1 + ‖x‖) ^ s + (1 + ‖y‖) ^ s)`
  for `0 ≤ s`.
* `TauCeti.one_add_norm_add_le`: `1 + ‖x + y‖ ≤ (1 + ‖x‖) (1 + ‖y‖)`.
* `TauCeti.one_add_norm_smul_add_smul_le`: `1 + ‖a • y + b • z‖ ≤ (1 + A R + B) (1 + ‖z‖)` for
  `‖a‖ ≤ A`, `‖b‖ ≤ B` and `‖y‖ ≤ R`.
* `TauCeti.one_add_norm_smul_add_smul_pow_le`:
  `(1 + ‖a • x + b • y‖) ^ m ≤ (1 + ‖x‖) ^ m * (1 + ‖y‖) ^ m` for `‖a‖ ≤ 1` and `‖b‖ ≤ 1`.
* `TauCeti.one_add_norm_pow_mul_one_add_norm_pow_le`:
  `(1 + ‖x‖) ^ i * (1 + ‖y‖) ^ j ≤ (1 + ‖x‖) ^ m * (1 + ‖y‖) ^ n` for `i ≤ m` and `j ≤ n`.
* `TauCeti.one_add_norm_add_rpow_le_mul`: `(1 + ‖x + y‖) ^ p ≤ (1 + ‖x‖) ^ |p| * (1 + ‖y‖) ^ p`
  for any `p : ℝ`.
* `TauCeti.one_add_norm_rpow_le_two_rpow_abs_mul_of_norm_sub_le_one`:
  `(1 + ‖x‖) ^ p ≤ 2 ^ |p| (1 + ‖y‖) ^ p` when `x` and `y` are at distance at most `1`.
* `TauCeti.abs_norm_add_rpow_sub_norm_rpow_le`: the elementary Brezis–Lieb inequality
  `|‖a + b‖ ^ p - ‖b‖ ^ p| ≤ ((1 + δ) ^ p - 1) ‖b‖ ^ p + (1 + δ⁻¹) ^ p ‖a‖ ^ p` for `0 ≤ p` and
  `0 < δ`.
* `TauCeti.rpow_mul_rpow_le_max`, `Prod.norm_fst_rpow_mul_norm_snd_rpow_le`, and
  `TauCeti.le_rpow_mul_rpow_mul_of_forall_pos`: `a ^ (1 - x) * b ^ x ≤ max a b` on `[0, 1]`, its
  product-seminorm corollary `‖p.1‖ ^ (1 - x) * ‖p.2‖ ^ x ≤ ‖p‖`, and right-continuity at `ε = 0`
  of `(M₀ + ε) ^ (1 - θ) * (M₁ + ε) ^ θ * C` for `θ ∈ [0, 1]`.
* `TauCeti.rpow_neg_one_add_div_le`: `(1 + u / q) ^ (-q) ≤ (1 + u / p) ^ (-p)` for `0 ≤ u` and
  `0 < p ≤ q`, and its consequence `TauCeti.one_add_div_pow_le_one_add_div_pow`:
  `(1 + u / p) ^ p ≤ (1 + u / q) ^ q` for natural numbers `p ≤ q`.
* `Fin.le_rpow_inv_of_prod_le_of_monotone`: `aᵢ ≤ V ^ (1 / (n - i))` for a monotone sequence
  `a : Fin n → ℝ` of terms at least `1` with `∏ⱼ aⱼ ≤ V`.
-/

public section

namespace Real

/-- For `0 < x` and `|log x · y| ≤ 1`, `|x ^ y - 1| ≤ 2 |log x · y|`. -/
theorem abs_rpow_sub_one_le {x y : ℝ} (hx : 0 < x) (h : |log x * y| ≤ 1) :
    |x ^ y - 1| ≤ 2 * |log x * y| := by
  rw [rpow_def_of_pos hx]
  exact abs_exp_sub_one_le h

/-- For `0 < u` and `p ∈ Set.Icc p₁ p₂`, `u ^ p ≤ u ^ p₁ + u ^ p₂`. -/
theorem rpow_le_rpow_add_rpow_of_mem_Icc {u p p₁ p₂ : ℝ} (hu : 0 < u) (hp : p ∈ Set.Icc p₁ p₂) :
    u ^ p ≤ u ^ p₁ + u ^ p₂ := by
  rcases le_total u 1 with hu1 | hu1
  · exact le_add_of_le_of_nonneg (rpow_le_rpow_of_exponent_ge hu hu1 hp.1) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (rpow_le_rpow_of_exponent_le hu1 hp.2)

/-- For `0 < X ≤ x` and `s ≤ 0`, `x ^ (s + 1) ≤ X ^ s * x`. -/
theorem rpow_add_one_le_rpow_mul {X x s : ℝ} (hX : 0 < X) (hXx : X ≤ x) (hs : s ≤ 0) :
    x ^ (s + 1) ≤ X ^ s * x :=
  calc x ^ (s + 1) = x ^ s * x := rpow_add_one (hX.trans_le hXx).ne' s
    _ ≤ X ^ s * x :=
      mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos hX hXx hs) (hX.le.trans hXx)

/-- For `0 ≤ x ≤ T`, `β ≤ γ` and `0 < γ`, `x ^ γ ≤ T ^ (γ - β) * x ^ β`: on `[0, T]` a power
`x ^ γ` is dominated by a constant multiple of the smaller power `x ^ β`. -/
theorem rpow_le_rpow_sub_mul_rpow_of_le {x T β γ : ℝ} (hx : 0 ≤ x) (hxT : x ≤ T)
    (hβγ : β ≤ γ) (hγ : 0 < γ) : x ^ γ ≤ T ^ (γ - β) * x ^ β := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [zero_rpow hγ.ne']
    exact mul_nonneg (rpow_nonneg hxT _) (rpow_nonneg le_rfl _)
  · exact rpow_le_rpow_sub_mul_rpow hx (rpow_le_rpow hx.le hxT (sub_nonneg.2 hβγ))

/-- For `b ≥ 0` and `q ≠ 0`, `(b ^ (-(p : ℝ) / q)) ^ q = 1 / b ^ p`. -/
theorem rpow_neg_div_pow {b : ℝ} {p q : ℕ} (hb : 0 ≤ b) (hq : q ≠ 0) :
    (b ^ (-(p : ℝ) / q)) ^ q = 1 / b ^ p := by
  rw [← rpow_mul_natCast hb, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq),
    rpow_neg hb, rpow_natCast, one_div]

/-- For `b > 0`, `u ≥ 0`, and `q ≠ 0`, `b ^ (-p / q) < u` if and only if `1 < u ^ q * b ^ p`. -/
theorem rpow_neg_div_lt_iff {b u : ℝ} {p q : ℕ} (hb : 0 < b) (hu : 0 ≤ u) (hq : q ≠ 0) :
    b ^ (-(p : ℝ) / q) < u ↔ 1 < u ^ q * b ^ p := by
  rw [← pow_lt_pow_iff_left₀ (by positivity) hu hq, rpow_neg_div_pow hb.le hq,
    div_lt_iff₀ (pow_pos hb p)]

/-- For `b > 0`, `u ≥ 0`, and `q ≠ 0`, `u < b ^ (-p / q)` if and only if `u ^ q * b ^ p < 1`. -/
theorem lt_rpow_neg_div_iff {b u : ℝ} {p q : ℕ} (hb : 0 < b) (hu : 0 ≤ u) (hq : q ≠ 0) :
    u < b ^ (-(p : ℝ) / q) ↔ u ^ q * b ^ p < 1 := by
  rw [← pow_lt_pow_iff_left₀ hu (by positivity) hq, rpow_neg_div_pow hb.le hq,
    lt_div_iff₀ (pow_pos hb p)]

/-- For `r > 0`, `n ≠ 0` and `x > (r ^ n)⁻¹`, the point `x ^ (-1 / n)` lies in the ball of
radius `r` about `0`. -/
theorem rpow_neg_inv_natCast_mem_ball {r x : ℝ} {n : ℕ} (hr : 0 < r) (hn : n ≠ 0)
    (hx : (r ^ n)⁻¹ < x) : x ^ (-(n : ℝ)⁻¹) ∈ Metric.ball (0 : ℝ) r := by
  have hx0 : 0 < x := (inv_pos.mpr (pow_pos hr n)).trans hx
  rw [mem_ball_zero_iff, norm_of_nonneg (rpow_nonneg hx0.le _),
    ← pow_lt_pow_iff_left₀ (rpow_nonneg hx0.le _) hr.le hn, rpow_neg hx0.le, inv_pow,
    rpow_inv_natCast_pow hx0.le hn]
  exact inv_lt_of_inv_lt₀ (pow_pos hr n) hx

/-- If `2 ≤ y` and `1 ≤ s`, then `y ^ (-s) ≤ 1 / 2`. -/
theorem rpow_neg_le_half {y s : ℝ} (hy : 2 ≤ y) (hs : 1 ≤ s) : y ^ (-s) ≤ 1 / 2 :=
  calc y ^ (-s) ≤ (2 : ℝ) ^ (-s) := rpow_le_rpow_of_nonpos two_pos hy (by linarith)
    _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) := rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    _ = 1 / 2 := by norm_num

/-- For `1 ≤ q` and natural numbers `n`, `M` with `2n < M`, `q ^ n * √q ≤ q ^ (M / 2)`, as
`n + 1/2 ≤ M/2`. -/
theorem pow_mul_sqrt_le_rpow_div_two {q : ℝ} (hq : 1 ≤ q) {n M : ℕ} (hM : 2 * n < M) :
    q ^ n * √q ≤ q ^ ((M : ℝ) / 2) := by
  have hM' : (2 * n + 1 : ℝ) ≤ M := by exact_mod_cast hM
  rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_add (by linarith)]
  exact rpow_le_rpow_of_exponent_le hq (by linarith)

/-- A negative power reverses a comparison up to a constant: if `0 < x ≤ a y` with `a ≥ 0` and
`q ≥ 0`, then `y ^ (-q) ≤ a ^ q x ^ (-q)`. The hypotheses force `a > 0` and `y > 0`. -/
theorem rpow_neg_le_mul_rpow_neg {x y a q : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hxy : x ≤ a * y) : y ^ (-q) ≤ a ^ q * x ^ (-q) := by
  have hay : 0 < a * y := hx.trans_le hxy
  have hy : 0 < y := pos_of_mul_pos_right hay ha
  replace ha : 0 < a := pos_of_mul_pos_left hay hy.le
  have h1 : (a * y) ^ (-q) ≤ x ^ (-q) := rpow_le_rpow_of_nonpos hx hxy (by linarith)
  rw [mul_rpow ha.le hy.le, rpow_neg ha.le] at h1
  calc y ^ (-q) = a ^ q * ((a ^ q)⁻¹ * y ^ (-q)) :=
        (mul_inv_cancel_left₀ (rpow_pos_of_pos ha q).ne' _).symm
    _ ≤ a ^ q * x ^ (-q) := by gcongr

/-- If `0 ≤ G` and `0 < H ≤ X * Y ≤ X`, a bound on `G * (X ^ r * Y ^ n)` by a multiple of
`X ^ (r - n - δ)` gives a bound on `G` by the same multiple of `H ^ (-n - δ)` for `δ ≥ 0`. -/
theorem le_mul_rpow_of_mul_pow_mul_pow_le {n r : ℕ} {G H X Y C δ : ℝ}
    (hG : 0 ≤ G) (hH : 0 < H) (hHX : H ≤ X * Y) (hle : X * Y ≤ X)
    (hδ : 0 ≤ δ)
    (h : G * (X ^ r * Y ^ n) ≤ C * X ^ ((r : ℝ) - n - δ)) :
    G ≤ C * H ^ (-(n : ℝ) - δ) := by
  have hXH : H ≤ X := hHX.trans hle
  have hX := hH.trans_le hXH
  have hY := pos_of_mul_pos_right (hH.trans_le hHX) hX.le
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left (le_trans (by positivity) h) (by positivity)
  apply le_of_mul_le_mul_right _ (mul_pos (pow_pos hH n)
    (rpow_pos_of_pos hX ((r : ℝ) - n)))
  calc
    _ ≤ G * ((X * Y) ^ n * X ^ ((r : ℝ) - n)) := by gcongr
    _ = G * (X ^ r * Y ^ n) := by
      rw [mul_pow, mul_right_comm, ← rpow_natCast X n, ← rpow_add hX,
        add_sub_cancel, rpow_natCast]
    _ ≤ C * X ^ ((r : ℝ) - n - δ) := h
    _ = C * X ^ (-δ) * X ^ ((r : ℝ) - n) := by
      rw [mul_assoc, ← rpow_add hX, sub_eq_add_neg _ δ, add_comm (-δ)]
    _ ≤ C * H ^ (-δ) * X ^ ((r : ℝ) - n) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) (by positivity)
      exact rpow_le_rpow_of_nonpos hH hXH (neg_nonpos.mpr hδ)
    _ = _ := by
      rw [← mul_assoc, mul_assoc C _ (H ^ n), ← rpow_natCast H n, ← rpow_add hH]
      ring_nf

/-- If a product of nonnegative factors is at least `t > 0`, the nonpositive part `b` of the
exponent `a + b` contributes at most `t ^ b` to the product of powers. -/
theorem finsetProd_rpow_add_le {ι : Type*} (s : Finset ι) {x : ι → ℝ} {a b t : ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (hb : b ≤ 0) (ht : 0 < t) (hle : t ≤ ∏ i ∈ s, x i) :
    ∏ i ∈ s, x i ^ (a + b) ≤ t ^ b * ∏ i ∈ s, x i ^ a := by
  rw [finsetProd_rpow s x hx, rpow_add (ht.trans_le hle), finsetProd_rpow s x hx, mul_comm (t ^ b)]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos ht hle hb)
    (rpow_nonneg (Finset.prod_nonneg hx) _)

/-- For `θ < 1` and any exponent `β`, some ratio `τ ∈ (0, 1)` has `θ < τ ^ β`. -/
theorem exists_pos_lt_one_lt_rpow {θ : ℝ} (hθ : θ < 1) (β : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ θ < τ ^ β := by
  rcases le_or_gt β 0 with hβ | hβ
  · exact ⟨1 / 2, by norm_num, by norm_num,
      hθ.trans_le (one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num) hβ)⟩
  · set c := max ((1 + θ) / 2) (1 / 2)
    have hc0 : 0 < c := lt_max_of_lt_right (by norm_num)
    have hc1 : c < 1 := max_lt (by linarith) (by norm_num)
    refine ⟨c ^ β⁻¹, rpow_pos_of_pos hc0 _, rpow_lt_one hc0.le hc1 (inv_pos.2 hβ), ?_⟩
    rw [← rpow_mul hc0.le, inv_mul_cancel₀ hβ.ne', rpow_one]
    exact lt_max_of_lt_left (by linarith)

/-- **Separating two powers.** For `0 < w < 1` and exponents `a < b` with `0 < b`, some `δ > 0` has
`δ ^ b < w < δ ^ a`. -/
theorem exists_rpow_lt_and_lt_rpow {w a b : ℝ} (hw : 0 < w) (hw1 : w < 1) (hb : 0 < b)
    (hab : a < b) : ∃ δ : ℝ, 0 < δ ∧ δ ^ b < w ∧ w < δ ^ a := by
  -- Take `δ = w ^ (1 / s)` for an exponent `s > 0` between `a` and `b`.
  obtain ⟨s, hs, hsb⟩ := exists_between (max_lt hab hb)
  obtain ⟨has, hs0⟩ := max_lt_iff.1 hs
  refine ⟨w ^ s⁻¹, rpow_pos_of_pos hw _, ?_, ?_⟩
  · rw [← rpow_mul hw.le, inv_mul_eq_div]
    exact rpow_lt_self_of_lt_one hw hw1 ((one_lt_div hs0).2 hsb)
  · rw [← rpow_mul hw.le, inv_mul_eq_div]
    exact self_lt_rpow_of_lt_one hw hw1 ((div_lt_one hs0).2 has)

/-- For `ρ < 1` and any real base `b`, some exponent `θ ∈ (0, 1)` has `b ^ θ * ρ < 1`. For `b ≠ 0`
this holds for all small `θ > 0`, since `b ^ θ → 1` as `θ → 0`; for `b = 0` the product is `0`. -/
theorem exists_mem_Ioo_rpow_mul_lt_one (b : ℝ) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, b ^ θ * ρ < 1 := by
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨1 / 2, by norm_num, by simp⟩
  have hlim : Filter.Tendsto (fun θ : ℝ => b ^ θ * ρ) (nhdsWithin 0 (Set.Ioi 0)) (nhds ρ) := by
    simpa using (((continuous_const_rpow hb).tendsto 0).mul_const ρ).mono_left nhdsWithin_le_nhds
  obtain ⟨θ, h, hθ⟩ := ((hlim.eventually_lt_const hρ).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  exact ⟨θ, hθ, h⟩

/-- A real number below `√x` is at most `x ^ a` for some exponent `0 < a < 1 / 2`. -/
theorem exists_pos_lt_one_half_le_rpow_of_lt_sqrt {x A : ℝ} (h : A < √x) :
    ∃ a : ℝ, 0 < a ∧ a < 1 / 2 ∧ A ≤ x ^ a := by
  rcases eq_or_ne x 0 with rfl | hx
  · refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
    rw [zero_rpow (by norm_num)]
    simpa using h.le
  have hev : ∀ᶠ a : ℝ in nhds (1 / 2), A < x ^ a :=
    (continuousAt_const_rpow hx).eventually (lt_mem_nhds (by simpa only [sqrt_eq_rpow] using h))
  obtain ⟨l, u, hlu, hsub⟩ := hev.exists_Ioo_subset
  obtain ⟨a, ha, ha'⟩ := exists_between (max_lt hlu.1 (by norm_num : (0 : ℝ) < 1 / 2))
  exact ⟨a, (le_max_right l 0).trans_lt ha, ha',
    (hsub ⟨(le_max_left l 0).trans_lt ha, ha'.trans hlu.2⟩).le⟩

/-- For `0 < α` and `0 < b`, every multiple `c r ^ α` is at most `b` for some `r ∈ (0, 1]`, since
`r ^ α → 0` as `r → 0`. -/
theorem exists_pos_le_one_mul_rpow_le (c : ℝ) {α b : ℝ} (hα : 0 < α) (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ c * r ^ α ≤ b := by
  have ht : Filter.Tendsto (fun r : ℝ => c * r ^ α) (nhds 0) (nhds (c * 0 ^ α)) :=
    ((continuous_rpow_const hα.le).tendsto 0).const_mul c
  rw [zero_rpow hα.ne', mul_zero] at ht
  obtain ⟨r, ⟨hrb, hr1⟩, hr⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (s := Set.Ioi 0) ((ht.eventually (eventually_le_nhds hb)).and (eventually_le_nhds one_pos))).and
    self_mem_nhdsWithin).exists
  exact ⟨r, hr, hr1, hrb⟩

/-- For `0 < α` and `0 < b`, some `ε₀ > 0` has `c ε ^ α ≤ b` for every `0 < ε ≤ ε₀`: take
`ε₀ ∈ (0, 1]` with `max c 0 * ε₀ ^ α ≤ b`. -/
theorem exists_pos_forall_mul_rpow_le (c : ℝ) {α b : ℝ} (hα : 0 < α) (hb : 0 < b) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → c * ε ^ α ≤ b := by
  obtain ⟨r, hr, -, hcr⟩ := exists_pos_le_one_mul_rpow_le (max c 0) hα hb
  exact ⟨r, hr, fun ε hε hεr ↦ (mul_le_mul (le_max_left c 0) (rpow_le_rpow hε.le hεr hα.le)
    (rpow_nonneg hε.le α) (le_max_right c 0)).trans hcr⟩

/-- For `α < 1` and `ε > 0`, `K * ℓ ≤ ε * ℓ ^ α` for all small enough `ℓ ≥ 0`: then
`K * ℓ ^ (1 - α) ≤ ε`. -/
theorem exists_forall_mul_le_mul_rpow {α : ℝ} (hα : α < 1) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ ℓ, 0 ≤ ℓ → ℓ ≤ δ → K * ℓ ≤ ε * ℓ ^ α := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_mul_rpow_le K (sub_pos.2 hα) hε
  refine ⟨δ, hδ, fun ℓ hℓ0 hℓ ↦ ?_⟩
  rcases hℓ0.eq_or_lt with rfl | hℓ0
  · simpa using mul_nonneg hε.le (rpow_nonneg le_rfl α)
  calc K * ℓ = K * ℓ ^ (1 - α) * ℓ ^ α := by
        rw [mul_assoc, ← rpow_add hℓ0, sub_add_cancel, rpow_one]
    _ ≤ ε * ℓ ^ α := by
        gcongr
        exact h ℓ hℓ0 hℓ

/-- For `0 < α`, `0 < b` and `0 < ε₀`, every `c (ε ^ (1 + α) + ε ^ α)` is at most `b` for some
scale `ε ∈ (0, ε₀]`. -/
theorem exists_pos_le_mul_rpow_add_rpow_le (c : ℝ) {α b ε₀ : ℝ} (hα : 0 < α) (hb : 0 < b)
    (hε₀ : 0 < ε₀) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ c * (ε ^ (1 + α) + ε ^ α) ≤ b := by
  obtain ⟨ε₁, hε₁, hε₁1, hsmall⟩ := exists_pos_le_one_mul_rpow_le (2 * max c 0) hα hb
  have hε : 0 < min ε₀ ε₁ := lt_min hε₀ hε₁
  refine ⟨min ε₀ ε₁, hε, min_le_left _ _, ?_⟩
  have hq : min ε₀ ε₁ ^ α ≤ ε₁ ^ α := rpow_le_rpow hε.le (min_le_right _ _) hα.le
  have hq' : min ε₀ ε₁ ^ (1 + α) ≤ min ε₀ ε₁ ^ α := by
    rw [rpow_add hε, rpow_one]
    exact mul_le_of_le_one_left (by positivity) ((min_le_right _ _).trans hε₁1)
  calc c * (min ε₀ ε₁ ^ (1 + α) + min ε₀ ε₁ ^ α)
      ≤ max c 0 * (min ε₀ ε₁ ^ (1 + α) + min ε₀ ε₁ ^ α) := by gcongr; exact le_max_left _ _
    _ ≤ max c 0 * (2 * ε₁ ^ α) := by gcongr; linarith
    _ = 2 * max c 0 * ε₁ ^ α := by ring
    _ ≤ b := hsmall

/-- A constant factor is absorbed into a larger power of a base bounded away from `1`, relative to
a quantity bounded below by a fixed `c > 0`: for `0 < c` and `1 < X₀` there is an exponent `D`
with `K X ^ B ≤ X ^ D y` whenever `X₀ ≤ X` and `c ≤ y`. This turns a growth bound
`‖f w‖ ≤ K X ^ B` and a lower bound `c ≤ ‖f z₀‖` into the relative bound `‖f w‖ ≤ X ^ D ‖f z₀‖`. -/
theorem exists_mul_rpow_le_rpow_mul (K B : ℝ) {c X₀ : ℝ} (hc : 0 < c) (hX₀ : 1 < X₀) :
    ∃ D : ℝ, ∀ X y : ℝ, X₀ ≤ X → c ≤ y → K * X ^ B ≤ X ^ D * y := by
  set E := |log K| + |log c|
  have hlog := log_pos hX₀
  refine ⟨B + E / log X₀, fun X y hX hy ↦ ?_⟩
  have hX0 : 0 < X := by linarith
  have hy0 : 0 ≤ y := hc.le.trans hy
  rcases le_or_gt K 0 with hK | hK
  · exact (mul_nonpos_of_nonpos_of_nonneg hK (by positivity)).trans (by positivity)
  have hKc : K ≤ c * exp E := by
    rw [← exp_log hK, ← exp_log hc, ← exp_add]
    exact exp_le_exp.mpr (by linarith [le_abs_self (log K), neg_abs_le (log c)])
  have hEX : exp E ≤ X ^ (E / log X₀) := by
    rw [rpow_def_of_pos hX0]
    refine exp_le_exp.mpr ?_
    calc E = log X₀ * (E / log X₀) := by field_simp
      _ ≤ log X * (E / log X₀) := by gcongr
  calc K * X ^ B ≤ c * X ^ (E / log X₀) * X ^ B := by gcongr; exact hKc.trans (by gcongr)
    _ = X ^ (B + E / log X₀) * c := by rw [rpow_add hX0]; ring
    _ ≤ _ := by gcongr

/-- **The strict tangent-line inequality for real powers.** For `1 < p` and distinct `u, v ≥ 0`,
`u ↦ u ^ p` lies strictly above its tangent line at `v`. -/
theorem rpow_add_mul_rpow_sub_one_mul_sub_lt_rpow {p u v : ℝ} (hp : 1 < p) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (huv : u ≠ v) : v ^ p + p * v ^ (p - 1) * (u - v) < u ^ p := by
  rcases hv.eq_or_lt with rfl | hv
  · rw [zero_rpow (by linarith), zero_rpow (by linarith)]
    simpa using rpow_pos_of_pos (hu.lt_of_ne' huv) p
  · have hs : -1 ≤ (u - v) / v := by
      rw [le_div_iff₀ hv]
      linarith
    have h := one_add_mul_self_lt_rpow_one_add hs (div_ne_zero (sub_ne_zero.2 huv) hv.ne') hp
    have hu_div : 1 + (u - v) / v = u / v := by
      field_simp
      ring
    rw [hu_div, div_rpow hu hv.le, lt_div_iff₀ (rpow_pos_of_pos hv p)] at h
    rw [rpow_sub_one hv.ne']
    calc v ^ p + p * (v ^ p / v) * (u - v) = (1 + p * ((u - v) / v)) * v ^ p := by
          field_simp
      _ < u ^ p := h

/-- **The tangent-line inequality for real powers.** For `1 ≤ p` and `u, v ≥ 0`, `u ↦ u ^ p` lies
above its tangent line at `v`. This is Bernoulli's inequality
`one_add_mul_self_le_rpow_one_add` made homogeneous. -/
theorem rpow_add_mul_rpow_sub_one_mul_sub_le_rpow {p u v : ℝ} (hp : 1 ≤ p) (hu : 0 ≤ u)
    (hv : 0 ≤ v) : v ^ p + p * v ^ (p - 1) * (u - v) ≤ u ^ p := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  rcases eq_or_ne u v with rfl | huv
  · simp
  exact (rpow_add_mul_rpow_sub_one_mul_sub_lt_rpow hp hu hv huv).le

/-- **The concave tangent-line inequality for real powers.** For `0 ≤ p ≤ 1`, `0 ≤ u`, and `0 < v`,
`u ↦ u ^ p` lies below its tangent line at `v`. This is Bernoulli's inequality
`rpow_one_add_le_one_add_mul_self` made homogeneous. -/
theorem rpow_le_rpow_add_mul_rpow_sub_one_mul_sub {p u v : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hu : 0 ≤ u) (hv : 0 < v) : u ^ p ≤ v ^ p + p * v ^ (p - 1) * (u - v) := by
  have hs : -1 ≤ (u - v) / v := by
    rw [le_div_iff₀ hv]
    linarith
  have h := rpow_one_add_le_one_add_mul_self hs hp₀ hp₁
  have hu_div : 1 + (u - v) / v = u / v := by
    field_simp
    ring
  rw [hu_div, div_rpow hu hv.le, div_le_iff₀ (rpow_pos_of_pos hv p)] at h
  rw [rpow_sub_one hv.ne']
  calc u ^ p ≤ (1 + p * ((u - v) / v)) * v ^ p := h
    _ = v ^ p + p * (v ^ p / v) * (u - v) := by field_simp

/-- **Comparing a power with a linear function at a scale.** For `0 ≤ p ≤ 1` and `0 < v`, the power
`u ^ p` is at most `v ^ p + v ^ (p - 1) * u`. -/
theorem rpow_le_rpow_add_rpow_sub_one_mul {p u v : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hu : 0 ≤ u)
    (hv : 0 < v) : u ^ p ≤ v ^ p + v ^ (p - 1) * u := by
  refine (rpow_le_rpow_add_mul_rpow_sub_one_mul_sub hp₀ hp₁ hu hv).trans ?_
  have h₁ : p * (u - v) ≤ u := by nlinarith [mul_nonneg hp₀ hv.le]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (rpow_nonneg hv.le (p - 1))
  linarith

/-- **A Lipschitz bound for real powers away from zero.** For `p ≤ 1` and `0 < a`, the power
`t ↦ t ^ p` is Lipschitz on `[a, ∞)` with constant `|p| a ^ (p - 1)`, the largest absolute value
of its derivative there. -/
theorem lipschitzOnWith_rpow_const_Ici {p a : ℝ} (hp : p ≤ 1) (ha : 0 < a) :
    LipschitzOnWith (|p| * a ^ (p - 1)).toNNReal (fun t : ℝ ↦ t ^ p) (Set.Ici a) := by
  refine (convex_Ici a).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun t ht ↦ (hasDerivAt_rpow_const (Or.inl (ha.trans_le ht).ne')).hasDerivWithinAt)
    fun t (ht : a ≤ t) ↦ ?_
  -- `|p t^(p - 1)| = |p| t^(p - 1) ≤ |p| a^(p - 1)`, as `t ↦ t^(p - 1)` is antitone for `p ≤ 1`.
  have h : t ^ (p - 1) ≤ a ^ (p - 1) := rpow_le_rpow_of_nonpos ha ht (by linarith)
  rw [le_toNNReal_iff_coe_le (by positivity)]
  simpa [abs_mul, abs_of_pos (rpow_pos_of_pos (ha.trans_le ht) _)] using
    mul_le_mul_of_nonneg_left h (abs_nonneg p)

/-- **A Lipschitz bound for truncated powers.** For `p ≤ 1`, `0 < a` and any `s`, the truncated
power `r ↦ max s r ^ p` is Lipschitz on `[a, ∞)` with constant `|p| a ^ (p - 1)`. -/
theorem lipschitzOnWith_max_rpow_const_Ici {p a : ℝ} (hp : p ≤ 1) (ha : 0 < a) (s : ℝ) :
    LipschitzOnWith (|p| * a ^ (p - 1)).toNNReal (fun r : ℝ ↦ max s r ^ p) (Set.Ici a) := by
  simpa only [mul_one, Function.comp_def, id_eq] using (lipschitzOnWith_rpow_const_Ici hp ha).comp
    ((LipschitzWith.id.const_max s).lipschitzOnWith (s := Set.Ici a))
    fun r (hr : a ≤ r) ↦ hr.trans (le_max_right s r)

/-- For `0 ≤ β ≤ 1`, `(n + 1) ^ β - 1 ≤ β ∑_{k < n} (k + 1) ^ (β - 1)`,
obtained by summing the concave tangent-line inequality over unit intervals. -/
theorem rpow_add_one_sub_one_le_mul_sum_range {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (n : ℕ) :
    ((n : ℝ) + 1) ^ β - 1 ≤ β * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ (β - 1) := by
  have htel := Finset.sum_range_sub (fun k : ℕ ↦ ((k : ℝ) + 1) ^ β) n
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, one_rpow] at htel
  rw [← htel, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have h := rpow_le_rpow_add_mul_rpow_sub_one_mul_sub
    (u := (k : ℝ) + 1 + 1) (v := (k : ℝ) + 1) hβ0 hβ1 (by positivity) (by positivity)
  rw [add_sub_cancel_left, mul_one] at h
  linarith

/-- For `t ∈ [0, 1]` and any exponent `r`, `(1 - t) ^ r + t ^ r` is positive: at least one of the
two bases is positive. -/
theorem one_sub_rpow_add_rpow_pos (r : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < (1 - t) ^ r + t ^ r := by
  rcases ht.1.eq_or_lt with rfl | ht₀
  · simpa using add_pos_of_pos_of_nonneg zero_lt_one (rpow_nonneg le_rfl r)
  · exact add_pos_of_nonneg_of_pos (rpow_nonneg (sub_nonneg.2 ht.2) r) (rpow_pos_of_pos ht₀ r)

/-- **The counting estimate of Siegel's lemma.** If `1 ≤ C`, `D < n` and
`C ^ (D / (n - D)) < B + 1`, then `(⌊C B⌋₊ + 1) ^ D < (B + 1) ^ n`: the `(B + 1) ^ n` integer
points of the box `[0, B]^n` outnumber the cells of a partition of `[0, C B]^D` into
`⌊C B⌋₊ + 1` intervals per coordinate. -/
theorem floor_mul_add_one_pow_lt {C : ℝ} (hC : 1 ≤ C) {D n B : ℕ} (hDn : D < n)
    (hB : C ^ ((D : ℝ) / (n - D)) < B + 1) :
    (⌊C * B⌋₊ + 1) ^ D < (B + 1) ^ n := by
  have hnD : (D : ℝ) < n := by exact_mod_cast hDn
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast
  calc ((⌊C * B⌋₊ : ℝ) + 1) ^ D ≤ (C * (B + 1)) ^ D := by
        gcongr
        linarith [Nat.floor_le (by positivity : 0 ≤ C * B)]
    _ = (C ^ ((D : ℝ) / (n - D))) ^ ((n : ℝ) - D) * (B + 1) ^ D := by
        rw [mul_pow, ← rpow_mul (by positivity), div_mul_cancel₀ _ (by linarith), rpow_natCast]
    _ < (B + 1) ^ ((n : ℝ) - D) * (B + 1) ^ D := by gcongr
    _ = (B + 1) ^ n := by
        rw [← rpow_natCast _ D, ← rpow_add (by positivity), sub_add_cancel, rpow_natCast]

/-- If `2 ≤ d ^ (p - 2)`, then `d ^ (-p) ≤ 1 / (2 d ^ 2)`. (For `d = 0` the hypothesis fails, as
`0 ^ x ≤ 1`.) -/
theorem rpow_neg_le_one_div_two_mul_sq {d p : ℝ} (h2 : 2 ≤ d ^ (p - 2)) :
    d ^ (-p) ≤ 1 / (2 * d ^ 2) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · linarith [zero_rpow_le_one (p - 2)]
  have hd : 0 < |d| := abs_pos.2 hd0
  have h2' : 2 ≤ |d| ^ (p - 2) :=
    h2.trans ((le_abs_self _).trans (abs_rpow_le_abs_rpow _ _))
  have hsplit : |d| ^ (-p) = (|d| ^ (p - 2))⁻¹ * (|d| ^ 2)⁻¹ := by
    rw [← rpow_neg hd.le, ← rpow_natCast, ← rpow_neg hd.le, ← rpow_add hd]
    congr 1
    push_cast
    ring
  calc d ^ (-p) ≤ |d| ^ (-p) := (le_abs_self _).trans (abs_rpow_le_abs_rpow _ _)
    _ = (|d| ^ (p - 2))⁻¹ * (|d| ^ 2)⁻¹ := hsplit
    _ ≤ 2⁻¹ * (d ^ 2)⁻¹ := by
        rw [sq_abs]
        gcongr
    _ = 1 / (2 * d ^ 2) := by rw [one_div, mul_inv]

/-- The logarithmic form of `q ^ p < q (q + q')`: if moreover `2 ≤ q ≤ q'` and
`log 2 < (p - 1 - t) log q`, then `t < log q' / log q`. -/
theorem lt_log_div_log_of_rpow_lt {q q' p t : ℝ} (hq : 2 ≤ q) (hqq' : q ≤ q')
    (hpow : q ^ p < q * (q + q')) (hlog2 : log 2 < (p - 1 - t) * log q) :
    t < log q' / log q := by
  have hq0 : 0 < q := by linarith
  have hlog : 0 < log q := log_pos (by linarith)
  have hpow' : q ^ (p - 1) < 2 * q' := by
    rw [rpow_sub_one hq0.ne', div_lt_iff₀ hq0]
    nlinarith
  have hlogs : (p - 1) * log q < log 2 + log q' := by
    rw [← log_rpow hq0, ← log_mul two_ne_zero (by linarith)]
    exact log_lt_log (rpow_pos_of_pos hq0 _) hpow'
  rw [lt_div_iff₀ hlog]
  nlinarith

/-- For `-1 < α ≤ 0` and `1 ≤ x`, `x ^ α` is bounded above by the unit backward difference of
`t ↦ t ^ (α + 1) / (α + 1)` (at `x = 1`, `(x - 1) ^ (α + 1) = 0` requires `-1 < α`). -/
theorem rpow_le_rpow_sub_sub_one_rpow_div {α : ℝ} (hα : -1 < α) (hα₀ : α ≤ 0) {x : ℝ}
    (hx : 1 ≤ x) :
    x ^ α ≤ (x ^ (α + 1) - (x - 1) ^ (α + 1)) / (α + 1) := by
  have hα₁ : 0 < α + 1 := by linarith
  have h := rpow_le_rpow_add_mul_rpow_sub_one_mul_sub (p := α + 1) (u := x - 1) (v := x)
    hα₁.le (by linarith) (by linarith) (by linarith)
  have hsub : x - 1 - x = -1 := by ring
  rw [add_sub_cancel_right, hsub, mul_neg_one] at h
  rw [le_div_iff₀ hα₁]
  linarith

/-- For `α ≤ 0` and `0 < x`, `x ^ α` is bounded below by the unit forward difference of
`t ↦ t ^ (α + 1) / (α + 1)`. -/
theorem add_one_rpow_sub_rpow_div_le_rpow {α : ℝ} (hα₀ : α ≤ 0) {x : ℝ} (hx : 0 < x) :
    ((x + 1) ^ (α + 1) - x ^ (α + 1)) / (α + 1) ≤ x ^ α := by
  rcases lt_trichotomy (α + 1) 0 with hlt | heq | hgt
  · have hprod : x ^ (α + 1) * (1 + x⁻¹) ^ (α + 1) = (x + 1) ^ (α + 1) := by
      rw [← mul_rpow hx.le (by positivity), mul_add, mul_one, mul_inv_cancel₀ hx.ne']
    have hrhs : x ^ (α + 1) * (1 + (α + 1) * x⁻¹) = x ^ (α + 1) + (α + 1) * x ^ α := by
      rw [rpow_add_one hx.ne']
      field_simp
    have hlog : log (1 + x⁻¹) ≤ x⁻¹ := by
      linarith [log_le_sub_one_of_pos (by positivity : 0 < 1 + x⁻¹)]
    have hbern : 1 + (α + 1) * x⁻¹ ≤ (1 + x⁻¹) ^ (α + 1) := by
      rw [rpow_def_of_pos (by positivity)]
      linarith [(add_one_le_exp (x⁻¹ * (α + 1))).trans
        (exp_le_exp.mpr (mul_le_mul_of_nonpos_right hlog hlt.le))]
    have hmul := mul_le_mul_of_nonneg_left hbern (rpow_nonneg hx.le (α + 1))
    rw [hprod, hrhs] at hmul
    rw [div_le_iff_of_neg hlt]
    linarith
  · rw [heq, div_zero]
    positivity
  · have h := rpow_le_rpow_add_mul_rpow_sub_one_mul_sub (p := α + 1) (u := x + 1) (v := x)
      hgt.le (by linarith) (by positivity) hx
    rw [add_sub_cancel_right, add_sub_cancel_left, mul_one] at h
    rw [div_le_iff₀ hgt]
    linarith

/-- On `[x, 2 * x]`, a real power `(x + t) ^ β` of either sign is bounded above by
`max 1 (2 ^ β) * x ^ β` whenever `0 ≤ t ≤ x` (including at `x = t = 0`). -/
theorem add_rpow_le_max_two_rpow_mul (β : ℝ) {x t : ℝ} (ht₀ : 0 ≤ t) (htx : t ≤ x) :
    (x + t) ^ β ≤ max 1 (2 ^ β) * x ^ β := by
  rcases (ht₀.trans htx).eq_or_lt with rfl | hx
  · obtain rfl : t = 0 := le_antisymm htx ht₀
    rw [add_zero]
    exact le_mul_of_one_le_left (rpow_nonneg le_rfl β) (le_max_left 1 (2 ^ β))
  · have hxt : 0 < x + t := by linarith
    rcases le_total 0 β with hβ | hβ
    · calc (x + t) ^ β ≤ (2 * x) ^ β := rpow_le_rpow hxt.le (by linarith) hβ
        _ = 2 ^ β * x ^ β := mul_rpow zero_le_two hx.le
        _ ≤ max 1 (2 ^ β) * x ^ β :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg hx.le β)
    · calc (x + t) ^ β ≤ x ^ β := rpow_le_rpow_of_nonpos hx (by linarith) hβ
        _ = 1 * x ^ β := (one_mul _).symm
        _ ≤ max 1 (2 ^ β) * x ^ β :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hx.le β)

/-- For `0 < b` and `0 ≤ ε ≤ 1`, `b ^ ε - b ^ (-ε) ≤ 2 (b - 1) ε`: by Bernoulli's inequality
`b ^ ε ≤ 1 + (b - 1) ε`, and then `b ^ (-ε) ≥ (1 + (b - 1) ε)⁻¹ ≥ 1 - (b - 1) ε`. -/
theorem rpow_sub_rpow_neg_le {b ε : ℝ} (hb : 0 < b) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    b ^ ε - b ^ (-ε) ≤ 2 * (b - 1) * ε := by
  have h1 : b ^ ε ≤ 1 + (b - 1) * ε := by
    simpa [mul_comm] using rpow_one_add_le_one_add_mul_self (s := b - 1) (by linarith) hε0 hε1
  have hpos : 0 < b ^ ε := rpow_pos_of_pos hb ε
  have h2 : 1 - (b - 1) * ε ≤ b ^ (-ε) := by
    rw [rpow_neg hb.le, ← one_div, le_div_iff₀ hpos]
    rcases le_total 0 (1 - (b - 1) * ε) with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h1 h, sq_nonneg ((b - 1) * ε)]
    · nlinarith
  linarith

/-- For a natural number `n ≤ x` and every real exponent `p`, `n ^ p ≤ max 1 (x ^ p)`, whatever
the sign of `p`. -/
theorem natCast_rpow_le_max_one_rpow {n : ℕ} {x : ℝ} (hnx : (n : ℝ) ≤ x) (p : ℝ) :
    (n : ℝ) ^ p ≤ max 1 (x ^ p) := by
  rcases le_total p 0 with h | h
  · refine le_trans ?_ (le_max_left _ _)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using zero_rpow_le_one p
    · exact rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) h
  · exact (rpow_le_rpow (by positivity) hnx h).trans (le_max_right _ _)

/-- For `x ≥ 0`, `a > 0`, and any real cutoff `y` with `1 ≤ x` or `⌊y⌋₊ < a`, the roots
`x ^ (1 / k)` over `a ≤ k ≤ ⌊y⌋₊` sum to at most `(y + 1 - a)⁺ * x ^ (1 / a)`. -/
theorem sum_Icc_floor_rpow_one_div_le {x : ℝ} (hx : 0 ≤ x) {a : ℕ} (ha : 0 < a) (y : ℝ)
    (hxy : 1 ≤ x ∨ ⌊y⌋₊ < a) :
    ∑ k ∈ Finset.Icc a ⌊y⌋₊, x ^ ((1 : ℝ) / k) ≤
      max (y + 1 - a) 0 * x ^ ((1 : ℝ) / a) := by
  rcases hxy with hx1 | hy
  · rcases lt_or_ge y 0 with hy0 | hy0
    · rw [Nat.floor_of_nonpos hy0.le, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      positivity
    · exact TauCeti.sum_Icc_floor_le_max_mul hy0 (rpow_nonneg hx _) a
        fun k hk ↦ rpow_le_rpow_of_exponent_le hx1
          (one_div_le_one_div_of_le (by exact_mod_cast ha)
            (by exact_mod_cast (Finset.mem_Icc.mp hk).1))
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact mul_nonneg (le_max_right _ _) (rpow_nonneg hx _)

/-- For `1 < b`, `0 ≤ x`, and `a > 0`, the roots `x ^ (1 / k)` over `a ≤ k ≤ ⌊logb b x⌋₊`
sum to at most `(logb b x + 1 - a)⁺ * x ^ (1 / a)`. -/
theorem sum_Icc_floor_logb_rpow_one_div_le {b x : ℝ} (hb : 1 < b) (hx : 0 ≤ x) {a : ℕ}
    (ha : 0 < a) :
    ∑ k ∈ Finset.Icc a ⌊logb b x⌋₊, x ^ ((1 : ℝ) / k) ≤
      max (logb b x + 1 - a) 0 * x ^ ((1 : ℝ) / a) := by
  refine sum_Icc_floor_rpow_one_div_le hx ha (logb b x) ?_
  rcases lt_or_ge x 1 with hx1 | hx1
  · refine Or.inr ?_
    rw [Nat.floor_of_nonpos (logb_nonpos hb hx hx1.le)]
    exact ha
  · exact Or.inl hx1

/-- For `0 ≤ x` and `0 < ε ≤ 1`, `log (x + 1) ≤ x ^ ε / ε`. -/
theorem log_add_one_le_rpow_div {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    log (x + 1) ≤ x ^ ε / ε := by
  have hsub : (x + 1) ^ ε ≤ x ^ ε + 1 := by
    simpa using rpow_add_le_add_rpow hx zero_le_one hε.le hε₁
  rw [le_div_iff₀ hε, mul_comm, ← log_rpow (by linarith)]
  linarith [log_le_sub_one_of_pos (rpow_pos_of_pos (by linarith : 0 < x + 1) ε)]

/-- The weight `t ^ (1 / log z) / log t` is antitone on `(1, z]`. This is the weight of Rankin's
trick at the exponent `1 / log z`, divided by `log t`. -/
theorem antitoneOn_rpow_inv_log_div_log (z : ℝ) :
    AntitoneOn (fun t : ℝ ↦ t ^ (1 / Real.log z) / Real.log t) (Set.Ioc 1 z) := by
  intro s hs' t ht' hst
  have hs : 1 < s := hs'.1
  have htz : t ≤ z := ht'.2
  beta_reduce
  have ha : 0 < Real.log s := Real.log_pos hs
  have hab : Real.log s ≤ Real.log t := Real.log_le_log (by linarith) hst
  have hb : 0 < Real.log t := ha.trans_le hab
  have hbL : Real.log t ≤ Real.log z := Real.log_le_log (by linarith) htz
  -- With `r = log s / log t ≤ 1`: `exp ((log t - log s) / log z) ≤ exp (1 - r) ≤ 1 / r`.
  have h1 : Real.exp (Real.log t * (1 / Real.log z)) =
      Real.exp (Real.log s * (1 / Real.log z)) *
        Real.exp ((Real.log t - Real.log s) / Real.log z) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : (Real.log t - Real.log s) / Real.log z ≤ 1 - Real.log s / Real.log t := by
    rw [one_sub_div hb.ne']
    exact div_le_div_of_nonneg_left (sub_nonneg.2 hab) hb hbL
  have h3 : Real.exp (1 - Real.log s / Real.log t) * (Real.log s / Real.log t) ≤ 1 :=
    calc Real.exp (1 - Real.log s / Real.log t) * (Real.log s / Real.log t)
        ≤ Real.exp (1 - Real.log s / Real.log t) * Real.exp (Real.log s / Real.log t - 1) :=
          mul_le_mul_of_nonneg_left
            (by linarith [Real.add_one_le_exp (Real.log s / Real.log t - 1)]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero]
  rw [div_le_div_iff₀ hb ha, Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos (by linarith),
    h1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc Real.exp ((Real.log t - Real.log s) / Real.log z) * Real.log s
      ≤ Real.exp (1 - Real.log s / Real.log t) * Real.log s :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h2) ha.le
    _ = Real.exp (1 - Real.log s / Real.log t) * (Real.log s / Real.log t) * Real.log t := by
        field_simp
    _ ≤ Real.log t := mul_le_of_le_one_left hb.le h3

/-- **Relative closeness of the powers of `1 ± δ`.** For `0 < δ ≤ 1 / 2`, `δ ≤ ε / 2` and
`θ ≤ 1`, `1 - ε ≤ (1 + δ)⁻¹ ^ θ` and `((1 - δ) ^ θ)⁻¹ ≤ 1 + ε`: a two-sided relative bound of
size `δ` survives a power of exponent at most `1` as a two-sided relative bound of size `ε`. -/
theorem one_sub_le_inv_rpow_and_inv_rpow_le {δ ε θ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hδε : δ ≤ ε / 2) (hθ : θ ≤ 1) :
    1 - ε ≤ (1 + δ)⁻¹ ^ θ ∧ ((1 - δ) ^ θ)⁻¹ ≤ 1 + ε := by
  have hδ1 : 0 < 1 - δ := by linarith
  constructor
  · calc 1 - ε ≤ (1 + δ)⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
          nlinarith
      _ = (1 + δ)⁻¹ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by positivity)
          (inv_le_one_of_one_le₀ (by linarith)) hθ
  · calc ((1 - δ) ^ θ)⁻¹ ≤ (1 - δ)⁻¹ := by
          refine inv_anti₀ hδ1 ?_
          calc 1 - δ = (1 - δ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ1 (by linarith) hθ
      _ ≤ 1 + ε := by
          rw [inv_eq_one_div, div_le_iff₀ hδ1]
          nlinarith

/-- **Enger's two-number inequality.** For `0 ≤ b ≤ a`, `l ∈ [0, 1]` and `0 ≤ α ≤ 1`,
`(l a + (1 - l) b) ^ α ≤ l ^ α a ^ α + (1 - l ^ α) b ^ α`. This is the form
`z ^ α + u ^ α - v ^ α ≥ (z + u - v) ^ α` of J. Enger, *Om IFRA-fördelningar* (KTH course note,
SF2937), with `z = l a`, `u = b` and `v = l b`. -/
theorem rpow_mul_add_mul_le {a b l α : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (hl : l ∈ Set.Icc 0 1) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    (l * a + (1 - l) * b) ^ α ≤ l ^ α * a ^ α + (1 - l ^ α) * b ^ α := by
  have hv : 0 ≤ l * b := mul_nonneg hl.1 hb
  have hz : l * b ≤ l * a := mul_le_mul_of_nonneg_left hba hl.1
  have hu : l * b ≤ b := mul_le_of_le_one_left hb hl.2
  -- The pair `(l * a, b)` lies between `l * b` and `l * a + b - l * b`, with the same sum.
  have hconv : ConvexOn ℝ (Set.Icc (l * b) (l * a + b - l * b)) (-fun x : ℝ ↦ x ^ α) :=
    ((Real.concaveOn_rpow hα₀ hα₁).subset
      (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.2 hv)) (convex_Icc _ _)).neg
  have h := hconv.map_add_map_add_sub_le (x := l * a) ⟨hz, by linarith⟩
  rw [show l * b + (l * a + b - l * b) - l * a = b by ring] at h
  simp only [Pi.neg_apply, Real.mul_rpow hl.1 (hb.trans hba), Real.mul_rpow hl.1 hb] at h
  rw [show l * a + (1 - l) * b = l * a + b - l * b by ring]
  linarith

/-- For `0 ≤ s ≤ 1/8`, `(1 - 2 s) ^ (-1/2) ≤ 1 + s + 3 s ^ 2 / 2 + 5 s ^ 3`: the expansion of
`(1 - 2 s) ^ (-1/2)` to second order, with a cubic remainder. -/
theorem one_sub_two_mul_rpow_neg_half_le {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 8) :
    (1 - 2 * s) ^ (-1 / 2 : ℝ) ≤ 1 + s + 3 * s ^ 2 / 2 + 5 * s ^ 3 := by
  set p := 1 + s + 3 * s ^ 2 / 2 + 5 * s ^ 3
  have hp : 0 < p := by positivity
  have hrem : 0 ≤ s ^ 3 * (5 - 55 / 4 * s - 19 / 2 * s ^ 2 - 5 * s ^ 3 - 50 * s ^ 4) :=
    mul_nonneg (by positivity) (by nlinarith [pow_nonneg hs0 2, pow_nonneg hs0 3, pow_nonneg hs0 4])
  have hid : (1 - 2 * s) * p ^ 2 - 1 =
      s ^ 3 * (5 - 55 / 4 * s - 19 / 2 * s ^ 2 - 5 * s ^ 3 - 50 * s ^ 4) := by
    simp only [p]
    ring
  rw [neg_div, rpow_neg (by linarith), ← sqrt_eq_rpow]
  refine inv_le_of_inv_le₀ hp (le_sqrt_of_sq_le ?_)
  rw [inv_pow, ← one_div, div_le_iff₀ (by positivity)]
  linarith [hid, hrem]

/-- A quantity bounded by `M`, and off `t = 0` by `A t ^ (-a) + B (1 + t) ^ (-a)`, is at most a
multiple of `(1 + t) ^ (-a)`. -/
theorem le_mul_one_add_rpow_neg {a A B M t u : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (ht : 0 ≤ t) (hu : u ≤ M)
    (hu' : t ≠ 0 → u ≤ A * t ^ (-a) + B * (1 + t) ^ (-a)) :
    u ≤ ((M + A) * 2 ^ a + B) * (1 + t) ^ (-a) := by
  have h2 : (2 : ℝ) ^ a * (1 + t) ^ (-a) = ((1 + t) / 2) ^ (-a) := by
    rw [div_rpow (by positivity) zero_le_two, rpow_neg zero_le_two, div_inv_eq_mul,
      mul_comm]
  rw [add_mul, mul_assoc, h2]
  rcases le_total t 1 with h1 | h1
  · have hle : 1 ≤ ((1 + t) / 2) ^ (-a) :=
      one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) (by linarith) (by linarith)
    calc u ≤ (M + A) * 1 := by linarith
      _ ≤ (M + A) * ((1 + t) / 2) ^ (-a) := by gcongr
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hle : t ^ (-a) ≤ ((1 + t) / 2) ^ (-a) :=
      rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    refine (hu' (by linarith)).trans (add_le_add_left ?_ _)
    calc A * t ^ (-a) ≤ A * ((1 + t) / 2) ^ (-a) := by gcongr
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hM

end Real

namespace TauCeti

open _root_.Real in
/-- A logarithmic lower bound on a potential bounds its exponential weight by a power. -/
theorem one_add_abs_rpow_mul_exp_neg_le {p a c x vx : ℝ}
    (ha : 0 ≤ a)
    (hx : 1 ≤ |x|) (hVx : c * log |x| ≤ vx) :
    (1 + |x|) ^ p * exp (-a * vx) ≤
      2 ^ max (a * c) 0 * (1 + |x|) ^ (p - a * c) := by
  have hxabs : 0 < |x| := lt_of_lt_of_le zero_lt_one hx
  have hexp : exp (-a * vx) ≤ |x| ^ (-(a * c)) := by
    rw [Real.rpow_def_of_pos hxabs]
    apply exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonpos_left hVx (by linarith : -a ≤ 0)
    nlinarith [hmul]
  have hbase : 0 < 1 + |x| := by positivity
  have hpow : |x| ^ (-(a * c)) ≤
      2 ^ max (a * c) 0 * (1 + |x|) ^ (-(a * c)) := by
    by_cases hac : 0 ≤ a * c
    · calc
        _ ≤ ((1 + |x|) / 2) ^ (-(a * c)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        _ = _ := by
          rw [max_eq_left hac, Real.div_rpow_eq_rpow_neg_mul_rpow hbase.le
            (by norm_num : (0 : ℝ) < 2)]
          simp only [neg_neg]
    · calc
        _ ≤ (1 + |x|) ^ (-(a * c)) :=
          Real.rpow_le_rpow hxabs.le (by linarith) (by linarith)
        _ = _ := by simp [max_eq_right (le_of_not_ge hac)]
  calc
    _ ≤ (1 + |x|) ^ p * |x| ^ (-(a * c)) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ (1 + |x|) ^ p *
        (2 ^ max (a * c) 0 * (1 + |x|) ^ (-(a * c))) :=
      mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hbase.le _)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add hbase]
      congr 2

/-- For `1 ≤ x`, `0 < ε`, and `0 ≤ p`, the `p`-th real power of `log x` is bounded by
`(p / ε) ^ p * x ^ ε`. -/
theorem log_rpow_le_div_rpow_mul_rpow {x ε p : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) (hp : 0 ≤ p) :
    Real.log x ^ p ≤ (p / ε) ^ p * x ^ ε := by
  rcases hp.eq_or_lt with rfl | hp
  · simpa using Real.one_le_rpow hx hε.le
  · have hx0 : 0 ≤ x := zero_le_one.trans hx
    have hlog : Real.log x ≤ x ^ (ε / p) / (ε / p) :=
      Real.log_le_rpow_div hx0 (div_pos hε hp)
    have hdiv : x ^ (ε / p) / (ε / p) = p / ε * x ^ (ε / p) := by
      field_simp
    calc
      Real.log x ^ p ≤ (p / ε * x ^ (ε / p)) ^ p :=
        Real.rpow_le_rpow (Real.log_nonneg hx) (hdiv ▸ hlog) hp.le
      _ = (p / ε) ^ p * (x ^ (ε / p)) ^ p :=
        Real.mul_rpow (div_nonneg hp.le hε.le) (Real.rpow_nonneg hx0 _)
      _ = (p / ε) ^ p * x ^ ε := by
        rw [← Real.rpow_mul hx0, div_mul_cancel₀ ε hp.ne']

/-- For `1 ≤ x`, `0 < ε`, and `k : ℕ`, `(log x) ^ k ≤ (k / ε) ^ k * x ^ ε`. -/
theorem log_pow_le_div_pow_mul_rpow {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) (k : ℕ) :
    Real.log x ^ k ≤ ((k : ℝ) / ε) ^ k * x ^ ε := by
  simpa only [Real.rpow_natCast] using
    log_rpow_le_div_rpow_mul_rpow hx hε (Nat.cast_nonneg k)

/-- For `1 ≤ x` and `0 < ε`, `√x * (log x) ^ 2 ≤ (2 / ε) ^ 2 * x ^ (1 / 2 + ε)`. -/
theorem sqrt_mul_log_sq_le_div_sq_mul_rpow {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    √x * Real.log x ^ 2 ≤ (2 / ε) ^ 2 * x ^ ((1 / 2 : ℝ) + ε) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  calc
    √x * Real.log x ^ 2 ≤ x ^ (1 / 2 : ℝ) * (((2 : ℝ) / ε) ^ 2 * x ^ ε) := by
      rw [← Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_left (log_pow_le_div_pow_mul_rpow hx hε 2) (Real.sqrt_nonneg x)
    _ = (2 / ε) ^ 2 * (x ^ (1 / 2 : ℝ) * x ^ ε) := by ring
    _ = (2 / ε) ^ 2 * x ^ ((1 / 2 : ℝ) + ε) := by rw [← Real.rpow_add hx0]

/-- The weight `(1 + ‖x‖) ^ s` is subadditive up to a constant: for `s ≥ 0`,
`(1 + ‖x + y‖) ^ s ≤ 2 ^ s ((1 + ‖x‖) ^ s + (1 + ‖y‖) ^ s)`. -/
theorem one_add_norm_add_rpow_le {E : Type*} [SeminormedAddGroup E] {s : ℝ} (hs : 0 ≤ s)
    (x y : E) :
    (1 + ‖x + y‖) ^ s ≤ 2 ^ s * ((1 + ‖x‖) ^ s + (1 + ‖y‖) ^ s) := by
  have hx : 0 ≤ 1 + ‖x‖ := by positivity
  have hy : 0 ≤ 1 + ‖y‖ := by positivity
  calc (1 + ‖x + y‖) ^ s ≤ (2 * max (1 + ‖x‖) (1 + ‖y‖)) ^ s := by
        gcongr
        linarith [norm_add_le x y, le_max_left (1 + ‖x‖) (1 + ‖y‖),
          le_max_right (1 + ‖x‖) (1 + ‖y‖)]
    _ = 2 ^ s * max (1 + ‖x‖) (1 + ‖y‖) ^ s :=
        Real.mul_rpow zero_le_two (hx.trans (le_max_left _ _))
    _ ≤ 2 ^ s * ((1 + ‖x‖) ^ s + (1 + ‖y‖) ^ s) := by
        gcongr
        rcases le_total (1 + ‖x‖) (1 + ‖y‖) with h | h
        · rw [max_eq_right h]
          exact le_add_of_nonneg_left (Real.rpow_nonneg hx s)
        · rw [max_eq_left h]
          exact le_add_of_nonneg_right (Real.rpow_nonneg hy s)

/-- The weight `1 + ‖x‖` is submultiplicative: `1 + ‖x + y‖ ≤ (1 + ‖x‖) (1 + ‖y‖)`. -/
theorem one_add_norm_add_le {E : Type*} [SeminormedAddGroup E] (x y : E) :
    1 + ‖x + y‖ ≤ (1 + ‖x‖) * (1 + ‖y‖) := by
  nlinarith [norm_add_le x y, norm_nonneg x, norm_nonneg y,
    mul_nonneg (norm_nonneg x) (norm_nonneg y)]

/-- An affine image with bounded coefficients and bounded base point grows at most linearly: if
`‖a‖ ≤ A`, `‖b‖ ≤ B` and `‖y‖ ≤ R`, then `1 + ‖a • y + b • z‖ ≤ (1 + A R + B) (1 + ‖z‖)`. The
constant does not depend on `y`, so a polynomial bound along `z ↦ a • y + b • z` becomes one in
`‖z‖` uniformly over such `y`. -/
theorem one_add_norm_smul_add_smul_le {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {a b : 𝕜} {y : E} {A B R : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B)
    (hy : ‖y‖ ≤ R) (z : E) : 1 + ‖a • y + b • z‖ ≤ (1 + A * R + B) * (1 + ‖z‖) := by
  have h := norm_add_le (a • y) (b • z)
  rw [norm_smul, norm_smul] at h
  have hAR : ‖a‖ * ‖y‖ ≤ A * R := mul_le_mul ha hy (norm_nonneg _) ((norm_nonneg _).trans ha)
  have hBz : ‖b‖ * ‖z‖ ≤ B * ‖z‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  nlinarith [norm_nonneg z, (norm_nonneg b).trans hb, mul_nonneg (norm_nonneg a) (norm_nonneg y),
    mul_nonneg (add_nonneg zero_le_one ((mul_nonneg (norm_nonneg a) (norm_nonneg y)).trans hAR))
      (norm_nonneg z)]

/-- The polynomial weight of a sum with contractive coefficients is bounded by the
product of the two weights. -/
theorem one_add_norm_smul_add_smul_pow_le {𝕜 E : Type*} [SeminormedAddGroup 𝕜]
    [SeminormedAddGroup E] [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E] {a b : 𝕜} (ha : ‖a‖ ≤ 1)
    (hb : ‖b‖ ≤ 1) (x y : E) (m : ℕ) :
    (1 + ‖a • x + b • y‖) ^ m ≤ (1 + ‖x‖) ^ m * (1 + ‖y‖) ^ m := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ((one_add_norm_add_le _ _).trans ?_) m
  gcongr
  · exact (norm_smul_le a x).trans (mul_le_of_le_one_left (norm_nonneg _) ha)
  · exact (norm_smul_le b y).trans (mul_le_of_le_one_left (norm_nonneg _) hb)

/-- A product of two polynomial weights is monotone in the exponents. -/
theorem one_add_norm_pow_mul_one_add_norm_pow_le {D E : Type*} [SeminormedAddGroup D]
    [SeminormedAddGroup E] (x : D) (y : E) {i j m n : ℕ} (hi : i ≤ m) (hj : j ≤ n) :
    (1 + ‖x‖) ^ i * (1 + ‖y‖) ^ j ≤ (1 + ‖x‖) ^ m * (1 + ‖y‖) ^ n := by
  gcongr <;> simp

/-- Multiplicative shift bound (Peetre's inequality) for the weight `1 + ‖x‖`: for every real
exponent `p`, `(1 + ‖x + y‖) ^ p ≤ (1 + ‖x‖) ^ |p| * (1 + ‖y‖) ^ p`. -/
theorem one_add_norm_add_rpow_le_mul {E : Type*} [SeminormedAddGroup E] (p : ℝ) (x y : E) :
    (1 + ‖x + y‖) ^ p ≤ (1 + ‖x‖) ^ |p| * (1 + ‖y‖) ^ p := by
  rcases le_total 0 p with hp | hp
  · calc (1 + ‖x + y‖) ^ p ≤ ((1 + ‖x‖) * (1 + ‖y‖)) ^ p :=
            Real.rpow_le_rpow (by positivity) (one_add_norm_add_le x y) hp
      _ = (1 + ‖x‖) ^ |p| * (1 + ‖y‖) ^ p := by
            rw [Real.mul_rpow (by positivity) (by positivity), abs_of_nonneg hp]
  · have h1 : (1 + ‖y‖) * (1 + ‖x‖)⁻¹ ≤ 1 + ‖x + y‖ := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      simpa only [neg_add_cancel_left, norm_neg, mul_comm] using one_add_norm_add_le (-x) (x + y)
    calc (1 + ‖x + y‖) ^ p ≤ ((1 + ‖y‖) * (1 + ‖x‖)⁻¹) ^ p :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h1 hp
      _ = (1 + ‖x‖) ^ |p| * (1 + ‖y‖) ^ p := by
            rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
              ← Real.rpow_neg (by positivity), abs_of_nonpos hp, mul_comm]

/-- For any real exponent `p` and points at distance at most `1`, the weight `(1 + ‖x‖) ^ p` is
bounded by `2 ^ |p|` times its value at `y`. -/
theorem one_add_norm_rpow_le_two_rpow_abs_mul_of_norm_sub_le_one {E : Type*}
    [SeminormedAddGroup E] (p : ℝ) {x y : E} (h : ‖x - y‖ ≤ 1) :
    (1 + ‖x‖) ^ p ≤ (2 : ℝ) ^ |p| * (1 + ‖y‖) ^ p := by
  calc (1 + ‖x‖) ^ p = (1 + ‖(x - y) + y‖) ^ p := by rw [sub_add_cancel]
    _ ≤ (1 + ‖x - y‖) ^ |p| * (1 + ‖y‖) ^ p := one_add_norm_add_rpow_le_mul p (x - y) y
    _ ≤ (2 : ℝ) ^ |p| * (1 + ‖y‖) ^ p := by
        gcongr
        linarith

/-- **The elementary Brezis–Lieb inequality.** For `0 ≤ p` and `δ > 0`, the `p`-th power of the
norm changes by at most `((1 + δ) ^ p - 1) ‖b‖ ^ p + (1 + δ⁻¹) ^ p ‖a‖ ^ p` when `a` is added to
`b`. The first coefficient tends to `0` with `δ`. -/
theorem abs_norm_add_rpow_sub_norm_rpow_le {E : Type*} [SeminormedAddGroup E] {p δ : ℝ}
    (hp : 0 ≤ p) (hδ : 0 < δ) (a b : E) :
    |‖a + b‖ ^ p - ‖b‖ ^ p| ≤ ((1 + δ) ^ p - 1) * ‖b‖ ^ p + (1 + δ⁻¹) ^ p * ‖a‖ ^ p := by
  -- `(s + t) ^ p ≤ (1 + δ) ^ p s ^ p + (1 + δ⁻¹) ^ p t ^ p`: one of `s + t ≤ (1 + δ) s` and
  -- `s + t ≤ (1 + δ⁻¹) t` holds.
  have key {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
      (s + t) ^ p ≤ (1 + δ) ^ p * s ^ p + (1 + δ⁻¹) ^ p * t ^ p := by
    rcases le_or_gt t (δ * s) with h | h
    · calc (s + t) ^ p ≤ ((1 + δ) * s) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
        _ = (1 + δ) ^ p * s ^ p := Real.mul_rpow (by positivity) hs
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · have h' : s < δ⁻¹ * t := (lt_inv_mul_iff₀ hδ).2 h
      calc (s + t) ^ p ≤ ((1 + δ⁻¹) * t) ^ p :=
            Real.rpow_le_rpow (by positivity) (by linarith) hp
        _ = (1 + δ⁻¹) ^ p * t ^ p := Real.mul_rpow (by positivity) ht
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have hη : 0 ≤ (1 + δ) ^ p - 1 := sub_nonneg.2 (Real.one_le_rpow (by linarith) hp)
  rw [abs_sub_le_iff]
  constructor
  · have hab : ‖a + b‖ ≤ ‖b‖ + ‖a‖ := (norm_add_le a b).trans_eq (add_comm _ _)
    have h := (Real.rpow_le_rpow (norm_nonneg _) hab hp).trans (key (norm_nonneg b) (norm_nonneg a))
    linarith
  · rcases le_total ‖a + b‖ ‖b‖ with hab | hab
    · have hb : ‖b‖ ≤ ‖a + b‖ + ‖a‖ := by
        simpa [add_comm ‖a + b‖] using norm_add_le (-a) (a + b)
      have h := (Real.rpow_le_rpow (norm_nonneg _) hb hp).trans
        (key (norm_nonneg (a + b)) (norm_nonneg a))
      have h' := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hab hp) hη
      linarith
    · have := Real.rpow_le_rpow (norm_nonneg _) hab hp
      have : 0 ≤ ((1 + δ) ^ p - 1) * ‖b‖ ^ p + (1 + δ⁻¹) ^ p * ‖a‖ ^ p := by positivity
      linarith

/-- For `0 ≤ a`, `0 ≤ b`, and `x ∈ [0, 1]`, the geometric interpolant `a ^ (1 - x) * b ^ x` is at
most `max a b`. -/
theorem rpow_mul_rpow_le_max {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    a ^ (1 - x) * b ^ x ≤ max a b := by
  calc a ^ (1 - x) * b ^ x
      ≤ max a b ^ (1 - x) * max a b ^ x :=
        mul_le_mul (Real.rpow_le_rpow ha (le_max_left a b) (sub_nonneg.2 hx.2))
          (Real.rpow_le_rpow hb (le_max_right a b) hx.1)
          (Real.rpow_nonneg hb _) (Real.rpow_nonneg (ha.trans (le_max_left a b)) _)
    _ = max a b := by
        rw [← Real.rpow_add' (ha.trans (le_max_left a b)) (by simp), sub_add_cancel, Real.rpow_one]

/-- Continuity from the right of `(M₀ + ε) ^ (1 - θ) * (M₁ + ε) ^ θ * C` at `ε = 0` for
`θ ∈ [0, 1]`, used to pass Riesz–Thorin bounds from positive endpoint constants to nonnegative
ones. -/
theorem le_rpow_mul_rpow_mul_of_forall_pos {A M₀ M₁ θ C : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hle : ∀ ε > 0, A ≤ (M₀ + ε) ^ (1 - θ) * (M₁ + ε) ^ θ * C) :
    A ≤ M₀ ^ (1 - θ) * M₁ ^ θ * C := by
  have hcont : Continuous fun ε : ℝ ↦ (M₀ + ε) ^ (1 - θ) * (M₁ + ε) ^ θ * C :=
    (((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (sub_nonneg.2 hθ.2)).mul
      ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr hθ.1)).mul continuous_const
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero] at hlim
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hle)

/-- For `u ≥ 0` and `0 < p ≤ q`, the decreasing Bernoulli comparison
`(1 + u / q) ^ (-q) ≤ (1 + u / p) ^ (-p)`. -/
theorem rpow_neg_one_add_div_le {u p q : ℝ} (hu : 0 ≤ u) (hp : 0 < p) (hpq : p ≤ q) :
    (1 + u / q) ^ (-q) ≤ (1 + u / p) ^ (-p) := by
  have hq : 0 < q := hp.trans_le hpq
  have hqp : 1 ≤ q / p := (one_le_div hp).mpr hpq
  have hber : 1 + u / p ≤ (1 + u / q) ^ (q / p) := by
    have h := one_add_mul_self_le_rpow_one_add (div_nonneg hu hq.le |>.trans' (by linarith)) hqp
    refine le_trans (le_of_eq ?_) h
    field_simp
  have hpow : (1 + u / p) ^ p ≤ (1 + u / q) ^ q := by
    calc (1 + u / p) ^ p ≤ ((1 + u / q) ^ (q / p)) ^ p :=
          Real.rpow_le_rpow (by positivity) hber hp.le
      _ = (1 + u / q) ^ q := by
          rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ q hp.ne']
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) p) hpow

/-- For `u ≥ 0`, the sequence `(1 + u / p) ^ p` is monotone in the natural number `p`. -/
theorem one_add_div_pow_le_one_add_div_pow {u : ℝ} (hu : 0 ≤ u) {p q : ℕ} (hpq : p ≤ q) :
    (1 + u / p) ^ p ≤ (1 + u / q) ^ q := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simpa using one_le_pow₀ (le_add_of_nonneg_right (by positivity : 0 ≤ u / q))
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have h := rpow_neg_one_add_div_le hu hp' (Nat.cast_le.2 hpq)
  simp only [Real.rpow_neg_natCast, zpow_neg, zpow_natCast] at h
  exact (inv_le_inv₀ (by positivity) (by positivity)).1 h

end TauCeti

/-- For `p` in a product of seminormed groups and `x ∈ [0, 1]`,
`‖p.1‖ ^ (1 - x) * ‖p.2‖ ^ x ≤ ‖p‖`. -/
theorem Prod.norm_fst_rpow_mul_norm_snd_rpow_le {E F : Type*} [SeminormedAddGroup E]
    [SeminormedAddGroup F] (p : E × F) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖p.1‖ ^ (1 - x) * ‖p.2‖ ^ x ≤ ‖p‖ := by
  rw [Prod.norm_def]
  exact TauCeti.rpow_mul_rpow_le_max (norm_nonneg p.1) (norm_nonneg p.2) hx

/-- **Ordered-product root bound.** In a monotone sequence `a : Fin n → ℝ` of terms at least `1`
whose product is at most `V`, the `i`-th term is at most `V ^ (1 / (n - i))`, the real root of
order the length `n - i ≥ 1` of the tail it starts. For `(1, 2, 4)` and `V = 8` the last term is
bounded by `8 ^ 1`, and for `(2, 2)` and `V = 4` the first by `√4 = 2`. -/
theorem Fin.le_rpow_inv_of_prod_le_of_monotone {n : ℕ} {a : Fin n → ℝ} (ha1 : ∀ j, 1 ≤ a j)
    (ha : Monotone a) {V : ℝ} (hV : ∏ j, a j ≤ V) (i : Fin n) :
    a i ≤ V ^ ((n - i : ℕ) : ℝ)⁻¹ := by
  have h := (pow_sub_le_prod_of_monotone ha1 ha i).trans hV
  have ha0 : 0 ≤ a i := zero_le_one.trans (ha1 i)
  rw [Real.le_rpow_inv_iff_of_pos ha0 ((pow_nonneg ha0 _).trans h)
    (Nat.cast_pos.2 (Nat.sub_pos_of_lt i.isLt)), Real.rpow_natCast]
  exact h
