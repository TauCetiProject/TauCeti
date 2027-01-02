/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Normed.Affine.Isometry.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.InterBall
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# Additive Haar measures on real normed spaces

In a finite-dimensional real normed space, the real measure of a positive-radius ball is its radius
raised to the dimension times the real measure of the unit ball, independently of its centre;
equivalently, `n / r` times the measure of the ball of radius `r` is `n rⁿ⁻¹` times the measure of
the unit ball, where `n` is the dimension, and this is the derivative in `r` of the measure of the
ball. It agrees with the measure of the closed ball, which
therefore differs from the open ball by a null set. A set inside a closed ball with the measure of a
ball of the same radius likewise agrees with it up to a null set. In a nontrivial space, concentric
balls are ordered by measure as by radius, so the points `x` whose centered ball of radius `‖x‖` has
measure below `m` form a set of measure `m`. The ratio of the measures of two closed balls is
controlled by the ratio of their radii raised to the dimension, also for the restriction of the
measure to a set of positive density in the balls, the closed and open shells between concentric
balls have measure the difference of the powers of the radii, and the part of a ball outside a
translate of itself is controlled by the distance between the centres. The measure of an affine
image `y + r • S` relative to a ball of radius `r` is that of `S` relative to the unit ball, and a
homothety of ratio `r ≠ 0` pushes the measure forward to its multiple by `|r|⁻ⁿ`, and an
invertible affine map `x ↦ c + A x` pushes it to its multiple by `|det A|⁻¹`.

A function bounded by `K s ^ μ` on the closed ball of radius `s r` about the origin and vanishing
off it has `∫ ‖f‖ ≤ K rⁿ |B(0, 1)| s ^ (μ + n)`, since that ball has measure `(s r)ⁿ |B(0, 1)|`.
A set closed under passing to vectors of smaller norm is almost everywhere the largest open ball
about `0` inside it, whose radius may be infinite; if the set is bounded, it is almost everywhere a
ball of real radius.

For a continuous linear equivalence `L` and a scale `t`, the rescaled coordinate
`t⁻¹ • L (y - x)` turns integrals of functions of it into integrals over the target scaled by
`c |t|ⁿ`, when `L` carries the measure to `c` times a Haar measure of the target. In positive
dimension `n`, rescaling a set of positive finite measure by the inverse `n`-th root of its measure
gives a set of measure one.

## Main results

* `MeasureTheory.Measure.addHaar_real_ball_of_pos`: the real measure of a positive-radius ball.
* `MeasureTheory.Measure.addHaar_real_ball`: the real measure of a nonnegative-radius ball in a
  nontrivial space.
* `MeasureTheory.Measure.addHaar_real_ball_div_addHaar_real_ball`: the ratio of the real measures
  of two balls is the ratio of their radii raised to the dimension.
* `MeasureTheory.Measure.addHaar_ball_two_mul`: doubling the radius of a ball multiplies its
  measure by `2ⁿ` in dimension `n`.
* `MeasureTheory.Measure.setAverage_ball_le_div_pow_mul_setAverage_ball`,
  `MeasureTheory.Measure.rpow_setAverage_ball_le_div_pow_rpow_mul`: the average of a function,
  integrable and almost everywhere nonnegative on `B(y, s)`, over a ball `B(x, r) ⊆ B(y, s)` of
  radius `r ≥ 0` is at most `(s / r)ⁿ` times its average over `B(y, s)`, and the same holds for
  nonnegative powers of both sides.
* `MeasureTheory.Measure.setAverage_ball_div_le_pow_mul_setAverage_ball`: the average of a
  nonnegative function over `B(x, R / k)`, `k ≥ 1`, is at most `kⁿ` times its average over
  `B(x, R)`.
* `MeasureTheory.Measure.addHaar_real_ball_rpow`: `μ (ball x r) ^ e = r ^ (n e) μ (ball 0 1) ^ e` in
  dimension `n`, and `MeasureTheory.Measure.addHaar_real_ball_rpow_of_finrank_mul_eq`, the same
  with the exponent `s = n e` of `r` given.
* `MeasureTheory.Measure.addHaar_ball_rpow_of_finrank_mul_eq`: its extended form, for the measure
  with values in `ℝ≥0∞`.
* `MeasureTheory.Measure.ofReal_mul_addHaar_ball_rpow_neg_inv`: `r μ (ball x r) ^ (-1/q)` is
  `r ^ (1 - n/q) μ (ball 0 1) ^ (-1/q)` in dimension `n`.
* `MeasureTheory.Measure.addHaar_ball_rpow_ne_top`: `μ (ball x r) ^ q` is finite for `r > 0` and
  every real `q`.
* `MeasureTheory.Measure.addHaar_real_ball_div_rpow_le` and
  `MeasureTheory.Measure.addHaar_ball_div_rpow_le`: `μ (ball y (R / κ)) ^ e ≤ κⁿ μ (ball x R) ^ e`
  for `κ ≥ 1` and `e ≥ -1` in dimension `n`.
* `MeasureTheory.Measure.addHaar_real_ball_half_rpow_le`:
  `μ (ball x (R / 2)) ^ e ≤ 2ⁿ μ (ball x R) ^ e` for `e ≥ -1` in dimension `n`.
* `MeasureTheory.Measure.addHaar_ball_rpow_le_of_half_le`: its extended form
  `μ (ball x ρ) ^ e ≤ 2ⁿ μ (ball x R) ^ e` for `R / 2 ≤ ρ` and `-1 ≤ e ≤ 0`.
* `MeasureTheory.Measure.toReal_eLpNorm_const_ball`: the `L^q` norm of a constant `c` on a ball
  of radius `r > 0` is `‖c‖ (rⁿ μ (ball 0 1))^{1/q}` in dimension `n`.
* `MeasureTheory.Measure.eLpNorm_ball_eq_ofReal_rpow_mul_setAverage_rpow`: the `Lᵖ` norm, `p > 0`,
  of a nonnegative function on a ball `B(z, r)` is `r^(n/p) μ (ball 0 1)^(1/p)` times its `Lᵖ`
  mean `(⨍_{B(z, r)} f^p)^(1/p)` in dimension `n`.
* `MeasureTheory.Measure.finrank_div_mul_addHaar_real_ball`:
  `(n / r) μ (ball x r) = n rⁿ⁻¹ μ (ball 0 1)` in dimension `n`.
* `MeasureTheory.Measure.hasDerivAt_measureReal_ball`: `ρ ↦ μ (ball x ρ)` has derivative
  `n rⁿ⁻¹ μ (ball 0 1)` at every `r > 0`.
* `MeasureTheory.Measure.addHaar_real_ball_mul_diam_ball_pow_div_le`:
  `μ (ball 0 1) (diam (ball x r))ⁿ⁺¹ / μ (ball x r) ≤ 2ⁿ⁺¹ r` in dimension `n`.
* `MeasureTheory.Measure.addHaar_real_ball_rpow_mul_diam_ball_pow_div_le`:
  `μ (ball 0 1) ^ (1 - 1/n) (diam (ball x r))ⁿ / μ (ball x r) ≤ 2ⁿ μ (ball 0 1) ^ (-1/n)` in
  dimension `n`.
* `MeasureTheory.Measure.addHaar_closedBall_ae_eq_ball`: closed and open balls agree up to a null
  set in a nontrivial space.
* `MeasureTheory.Measure.addHaar_closedBall_ae_eq_ball_of_ne_zero`: the same agreement at nonzero
  radius, including trivial spaces.
* `MeasureTheory.Measure.addHaar_setOf_le_norm_sub_le_ae_eq_setOf_lt_norm_sub_lt`:
  closed and open annuli agree up to a Haar-null set.
* `MeasureTheory.Measure.addHaar_setOf_le_norm_sub_le_ae_eq_interior`:
  a closed annulus and its interior agree up to a Haar-null set, including in a trivial space.
* `MeasureTheory.Measure.addHaar_inter_closedBall_eq_addHaar_inter_ball`,
  `MeasureTheory.Measure.addHaar_inter_closedBall_eq_addHaar_inter_ball_of_ne_zero`: the part of a
  set in a closed ball has the measure of its part in the open ball.
* `MeasureTheory.Measure.restrict_closedBall_eq_restrict_ball`,
  `MeasureTheory.Measure.restrict_closedBall_eq_restrict_ball_of_ne_zero`: restricting to a closed
  ball or to the open ball of the same radius gives the same measure.
* `MeasureTheory.Measure.restrict_restrict_closedBall_eq_restrict_ball_inter`: for the
  restriction to a set `Ω`, restricting further to a closed ball is restricting to the
  intersection of `Ω` with the open ball.
* `MeasureTheory.Measure.mul_measureReal_ball_le_measureReal_ball_inter_iff`: a lower density
  bound for a set holds in an open ball exactly when it holds in the closed ball of the same
  radius.
* `MeasureTheory.Measure.ae_eq_closedBall_iff_measure_eq`: a set inside a closed ball agrees with
  it up to a null set exactly when it has the measure of a closed ball of the same radius.
* `MeasureTheory.Measure.addHaar_ball_lt_addHaar_ball_iff`: concentric balls are ordered by
  measure as by radius.
* `MeasureTheory.Measure.exists_nonneg_addHaar_ball_eq`: every finite nonnegative value is the
  measure of a centered ball in a nontrivial space.
* `MeasureTheory.Measure.setOf_addHaar_ball_norm_lt_addHaar_ball`: the points whose centered
  norm-radius ball has measure below that of the radius-`r` ball form exactly the radius-`r` ball.
* `MeasureTheory.Measure.addHaar_setOf_addHaar_ball_norm_lt`: in a nontrivial space, the set where
  the centered ball has measure below `m` has measure `m`.
* `MeasureTheory.Measure.addHaar_real_closedBall_div_le`: a closed ball of radius `R ≤ c r` has
  at most `cⁿ` times the measure of a closed ball of radius `r`.
* `MeasureTheory.Measure.addHaar_real_restrict_closedBall_div_le`,
  `MeasureTheory.Measure.ofReal_mul_rpow_mul_le_addHaar_restrict_closedBall`: for the restriction
  of the measure to a set `s` with density at least `c > 0` in a closed ball, the ratio of the
  measures of nearby balls is at most `2ⁿ / c`, and the measure of a ball of radius `r` is at
  least `c rⁿ` times that of the unit ball.
* `MeasureTheory.Measure.addHaar_real_closedBall_mul_eq_pow_mul_addHaar_real_ball`: the closed ball
  of radius `c r` has `cⁿ` times the measure of the open ball of radius `r`.
* `MeasureTheory.Measure.addHaar_real_closedBall_sdiff_ball`: the shell between the open ball of
  radius `r > 0` and the concentric closed ball of radius `s ≥ r` has measure `(sⁿ - rⁿ)` times
  that of the unit ball.
* `MeasureTheory.Measure.addHaar_real_ball_sdiff_closedBall`: the open annulus between the closed
  ball of radius `r ≥ 0` and the concentric open ball of radius `s ≥ r` has measure `(sⁿ - rⁿ)`
  times that of the unit ball.
* `MeasureTheory.Measure.addHaar_real_ball_sdiff_ball_le`: the part of a ball outside a ball of the
  same radius `s` whose centre is at distance `d` is no larger than a spherical shell of radii `s`
  and `s + d`.
* `MeasureTheory.Measure.addHaar_image_add_smul_div_addHaar_closedBall`: the measure of
  `y + r • S` relative to a closed ball of radius `r > 0` is the measure of `S` relative to the
  unit ball.
* `MeasureTheory.Measure.map_addHaar_homothety`: a homothety of nonzero ratio `r` pushes an
  additive Haar measure to its multiple by `|r ^ n|⁻¹`.
* `MeasureTheory.Measure.map_affine_addHaar_eq_smul`: an invertible affine map `x ↦ c + A x` pushes
  an additive Haar measure to its multiple by `|det A|⁻¹`.
* `MeasureTheory.lintegral_comp_linearMap`: for an invertible real linear map `f : E →ₗ[ℝ] E`,
  `∫⁻ x, g (f x) ∂μ = ENNReal.ofReal |(LinearMap.det f)⁻¹| * ∫⁻ x, g x ∂μ`.
* `MeasureTheory.Measure.eLpNorm_ball_le_mul_rpow`: Hölder's inequality on a ball, with the volume
  of a ball of radius `R > 0` written through that of the unit ball (for `R ≤ 0` the ball is
  empty).
* `MeasureTheory.Measure.rpow_neg_mul_toReal_eLpNorm_ball_le`: the same in scale-invariant form,
  `R^(-n/p₀) ‖f‖_{L^{p₀}(B(x₀, R))} ≤ |B(0, 1)|^(1/p₀ - 1/p) R^(-n/p) ‖f‖_{L^p(B(x₀, R))}`.
* `MeasureTheory.Measure.rpow_sub_mul_toReal_eLpNorm_ball_le_of_ae_norm_le`: a function bounded by
  `B` almost everywhere on `B(x₀, R)` has `R^(s - n/p) ‖f‖_{L^p(B(x₀, R))} ≤ |B(0, 1)|^(1/p) R^s B`
  for every exponent `s`; for `s = 0` this is the scale-invariant `L^p` norm.
* `MeasureTheory.MemLp.setIntegral_ball_norm_sq_le_eLpNorm_sq_mul_rpow`: Hölder's inequality
  bounding the integral of `‖g‖²` over a ball `B(x, r) ⊆ t` by
  `‖g‖²_{L^q(t)} |B(0, 1)|^{1 - 2/q} r^{n (1 - 2/q)}` in dimension `n`, `2 ≤ q`.
* `ContinuousAffineMap.measurePreserving_iff_abs_det_eq_one`: a continuous affine self-map
  preserves an additive Haar measure exactly when its linear part has `|det| = 1`.
* `ContinuousLinearEquiv.measurePreserving_map_symm`: a continuous linear equivalence `e` carries
  `μ.map e.symm` to `μ`.
* `ContinuousLinearEquiv.quasiMeasurePreserving_restrict`: a continuous linear automorphism mapping
  `s` into `t` is quasi measure preserving between the restrictions of an additive Haar measure to
  `s` and to `t`.
* `LinearIsometryEquiv.measurePreserving_addHaar`, `LinearIsometryEquiv.map_addHaar`: a linear
  isometry self-equivalence of a finite-dimensional real normed space preserves every additive Haar
  measure.
* `AffineIsometryEquiv.measurePreserving_addHaar`: so does an affine isometry self-equivalence.
* `AffineIsometryEquiv.addHaar_image`: an affine isometry self-equivalence preserves the additive
  Haar measure of the image of every set.
* `AffineIsometryEquiv.addHaar_image_add_closedBall_zero`,
  `AffineIsometryEquiv.addHaar_real_image_add_closedBall_zero`: it preserves the measure of every
  outer parallel set `s + closedBall 0 r`.
* `MeasureTheory.Measure.ae_prodMk_preimage_image_eq_zero_of_addHaar_eq_zero`,
  `MeasureTheory.Measure.addHaar_eq_zero_iff_ae_prodMk_preimage_image_eq_zero`: for a continuous
  linear equivalence `e` onto a product, almost every slice of the image under `e` of a null set
  is null, and a null-measurable set is null exactly when almost every slice of its image is.
* `MeasureTheory.Measure.finiteDimensional_of_isCompact_measure_ne_zero`: a compact set of
  nonzero measure for a left-invariant measure finite on compact sets forces a normed space over a
  complete nontrivially normed field to be finite-dimensional.
* `TauCeti.integral_norm_le_mul_rpow_add_of_eq_zero_off_closedBall`: a function bounded by
  `K s ^ μ` on the closed ball of radius `s r` about the origin and vanishing off it has
  `∫ ‖f‖ ≤ K rⁿ |B(0, 1)| s ^ (μ + n)` in dimension `n`.
* `TauCeti.mem_superlevel_of_norm_le`: the superlevel sets of a radially decreasing weight are
  closed under passing to vectors of smaller norm.
* `TauCeti.bddAbove_norm_image_of_measure_ne_top`: a set of finite measure closed under passing to
  vectors of smaller norm is bounded.
* `TauCeti.ae_eq_eball_sSup`: a set closed under passing to vectors of smaller norm is almost
  everywhere the largest open ball about `0` inside it.
* `TauCeti.exists_ae_eq_ball_zero`: a bounded set closed under passing to vectors of smaller norm
  is almost everywhere an open ball about `0`.
* `TauCeti.integral_comp_rescale_eq`: integrals of functions of the rescaled coordinate are the
  target integrals scaled by `c |t|ⁿ`, when the equivalence carries the measure to `c` times a
  Haar measure of the target, and `TauCeti.integral_comp_apply_sub_eq`, its unscaled case `t = 1`.
* `TauCeti.addHaar_inv_measureReal_rpow_smul_eq_one`: rescaling a set `s` of positive finite
  measure by `(μ.real s ^ (n : ℝ)⁻¹)⁻¹` gives measure one in positive dimension `n`.
-/

public section

open MeasureTheory MeasureTheory.Measure Metric Module TauCeti

namespace MeasureTheory.Measure

/-- The real measure of a ball of positive radius is the corresponding power of the radius times
the real measure of the unit ball. -/
theorem addHaar_real_ball_of_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {r : ℝ} (hr : 0 < r) :
    mu.real (ball x r) = r ^ finrank ℝ E * mu.real (ball 0 1) := by
  rw [measureReal_def, mu.addHaar_ball_of_pos x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← measureReal_def]

/-- In a nontrivial space, the real measure of a ball of nonnegative radius is the corresponding
power of the radius times the real measure of the unit ball. -/
theorem addHaar_real_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {r : ℝ} (hr : 0 ≤ r) :
    mu.real (ball x r) = r ^ finrank ℝ E * mu.real (ball 0 1) := by
  rw [measureReal_def, mu.addHaar_ball x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← measureReal_def]

/-- The ratio of the real measures of two balls of positive radii is the ratio of the radii raised
to the dimension, whatever their centres. -/
theorem addHaar_real_ball_div_addHaar_real_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x y : E) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    mu.real (ball y s) / mu.real (ball x r) = (s / r) ^ finrank ℝ E := by
  rw [mu.addHaar_real_ball_of_pos y hs, mu.addHaar_real_ball_of_pos x hr,
    mul_div_mul_right _ _ (Metric.measureReal_ball_pos mu 0 one_pos).ne', div_pow]

open Filter in
open scoped ENNReal NNReal Topology in
/-- A fixed radius shift `B` becomes negligible for large radii. For nonnegative coefficients
`m < c`, the weighted mass of `ball x (R + B)` with coefficient `m` is eventually smaller
than the mass of `ball x R` with coefficient `c`. -/
theorem eventually_mul_addHaar_ball_add_lt_mul_addHaar_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (x : E) {m c : ℝ≥0} (hm : m < c) (B : ℝ) :
    ∀ᶠ R in atTop, (m : ℝ≥0∞) * μ (ball x (R + B)) < c * μ (ball x R) := by
  have hlim : Tendsto (fun R : ℝ ↦ (m : ℝ) * ((R + B) / R) ^ finrank ℝ E) atTop (𝓝 (m : ℝ)) := by
    simpa only [add_zero, one_pow, mul_one] using
      ((TauCeti.tendsto_add_div_add_atTop B (0 : ℝ)).pow (finrank ℝ E)).const_mul (m : ℝ)
  filter_upwards [eventually_gt_atTop (max 0 (-B)),
    hlim.eventually_lt_const (NNReal.coe_lt_coe.mpr hm)] with R hR hsmall
  have hR₀ : 0 < R := (le_max_left 0 (-B)).trans_lt hR
  have hRB : 0 < R + B := by linarith [(le_max_right 0 (-B)).trans_lt hR]
  have hlt : (m : ℝ) * μ.real (ball x (R + B)) < (c : ℝ) * μ.real (ball x R) := by
    apply (div_lt_iff₀ (Metric.measureReal_ball_pos μ x hR₀)).mp
    rw [mul_div_assoc, μ.addHaar_real_ball_div_addHaar_real_ball x x hR₀ hRB]
    exact hsmall
  refine (ENNReal.toReal_lt_toReal ?_ ?_).mp ?_
  · exact ENNReal.mul_ne_top ENNReal.coe_ne_top measure_ball_lt_top.ne
  · exact ENNReal.mul_ne_top ENNReal.coe_ne_top measure_ball_lt_top.ne
  · simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def] using hlt

/-- Doubling the radius of a ball multiplies its measure by `2ⁿ`, in dimension `n`:
`μ (B(x, 2r)) = 2ⁿ μ (B(x, r))`, for every radius `r`. -/
theorem addHaar_ball_two_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure] (x : E) (r : ℝ) :
    mu (ball x (2 * r)) = 2 ^ finrank ℝ E * mu (ball x r) := by
  rw [mu.addHaar_ball_mul_of_pos x two_pos, mu.addHaar_ball_center x,
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]

/-- The average of a function, integrable and almost everywhere nonnegative on a ball `B(y, s)`,
over a ball `B(x, r)` of radius `r ≥ 0` contained in `B(y, s)` is at most `(s / r)ⁿ` times its
average over `B(y, s)`, in dimension `n`. -/
theorem setAverage_ball_le_div_pow_mul_setAverage_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    {f : E → ℝ} {x y : E} {r s : ℝ} (hf0 : ∀ᵐ z ∂mu.restrict (ball y s), 0 ≤ f z) (hr : 0 ≤ r)
    (hsub : ball x r ⊆ ball y s) (hf : IntegrableOn f (ball y s) mu) :
    ⨍ z in ball x r, f z ∂mu ≤ (s / r) ^ finrank ℝ E * ⨍ z in ball y s, f z ∂mu := by
  obtain rfl | hr := hr.eq_or_lt
  · -- The average over the empty ball vanishes, and the right-hand side is nonnegative.
    rw [ball_zero, Measure.restrict_empty, average_zero_measure]
    exact mul_nonneg (pow_nonneg (by simp) _) (average_nonneg_of_ae hf0)
  have hs : 0 < s := dist_nonneg.trans_lt (mem_ball.1 (hsub (mem_ball_self hr)))
  have hmr : 0 < mu.real (ball x r) := measureReal_ball_pos mu x hr
  have hms : 0 < mu.real (ball y s) := measureReal_ball_pos mu y hs
  have hint : ∫ z in ball x r, f z ∂mu ≤ ∫ z in ball y s, f z ∂mu :=
    setIntegral_mono_set hf hf0 (Filter.Eventually.of_forall hsub)
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
    ← mu.addHaar_real_ball_div_addHaar_real_ball x y hr hs]
  calc (mu.real (ball x r))⁻¹ * ∫ z in ball x r, f z ∂mu
      ≤ (mu.real (ball x r))⁻¹ * ∫ z in ball y s, f z ∂mu := by gcongr
    _ = mu.real (ball y s) / mu.real (ball x r) *
          ((mu.real (ball y s))⁻¹ * ∫ z in ball y s, f z ∂mu) := by
        field_simp

/-- **Doubling on concentric balls.** The average of a nonnegative function over `B(x, R / k)`,
`R > 0`, `k ≥ 1`, is at most `kⁿ` times its average over `B(x, R)`, in dimension `n`. -/
theorem setAverage_ball_div_le_pow_mul_setAverage_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    {f : E → ℝ} {x : E} {R k : ℝ} (hf0 : ∀ᵐ z ∂mu.restrict (ball x R), 0 ≤ f z) (hR : 0 < R)
    (hk : 1 ≤ k) (hf : IntegrableOn f (ball x R) mu) :
    ⨍ z in ball x (R / k), f z ∂mu ≤ k ^ finrank ℝ E * ⨍ z in ball x R, f z ∂mu := by
  have h := mu.setAverage_ball_le_div_pow_mul_setAverage_ball hf0 (div_pos hR (by linarith)).le
    (ball_subset_ball (div_le_self hR.le hk)) hf
  rwa [div_div_cancel₀ hR.ne'] at h

/-- A nonnegative power of the average of a function, integrable and almost everywhere nonnegative
on a ball `B(y, s)`, over a ball `B(x, r)` of radius `r ≥ 0` contained in `B(y, s)` is at most the
same power of `(s / r)ⁿ` times that of its average over `B(y, s)`, in dimension `n`. -/
theorem rpow_setAverage_ball_le_div_pow_rpow_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    {f : E → ℝ} {x y : E} {r s e : ℝ} (hf0 : ∀ᵐ z ∂mu.restrict (ball y s), 0 ≤ f z) (hr : 0 ≤ r)
    (hsub : ball x r ⊆ ball y s) (hf : IntegrableOn f (ball y s) mu) (he : 0 ≤ e) :
    (⨍ z in ball x r, f z ∂mu) ^ e ≤
      ((s / r) ^ finrank ℝ E) ^ e * (⨍ z in ball y s, f z ∂mu) ^ e := by
  have hsr : 0 ≤ s / r := by
    obtain rfl | hr := hr.eq_or_lt
    · simp
    · exact div_nonneg (dist_nonneg.trans (mem_ball.1 (hsub (mem_ball_self hr))).le) hr.le
  rw [← Real.mul_rpow (pow_nonneg hsr _) (average_nonneg_of_ae hf0)]
  exact Real.rpow_le_rpow (average_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset hsub hf0))
    (mu.setAverage_ball_le_div_pow_mul_setAverage_ball hf0 hr hsub hf) he

/-- The square root of the real measure of a ball of radius `R` is `R ^ (n / 2)` times that of the
unit ball, where `n` is the dimension. -/
theorem _root_.MeasureTheory.Measure.sqrt_addHaar_real_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {R : ℝ} (hR : 0 < R) :
    √(mu.real (ball x R)) = R ^ ((finrank ℝ E : ℝ) / 2) * √(mu.real (ball 0 1)) := by
  rw [addHaar_real_ball_of_pos _ _ hR, ← Real.rpow_natCast, Real.sqrt_mul (by positivity),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hR.le]
  ring_nf

/-- A real power of the real measure of a ball of radius `r > 0` is `r ^ (n e)` times the same power
of the real measure of the unit ball, where `n` is the dimension. -/
theorem addHaar_real_ball_rpow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {r : ℝ} (hr : 0 < r) (e : ℝ) :
    mu.real (ball x r) ^ e = r ^ ((finrank ℝ E : ℝ) * e) * mu.real (ball 0 1) ^ e := by
  rw [addHaar_real_ball_of_pos _ _ hr, Real.mul_rpow (by positivity) measureReal_nonneg,
    ← Real.rpow_natCast, ← Real.rpow_mul hr.le]

/-- A real power `e` of the real measure of a ball of radius `r > 0` is `r ^ s` times the same
power of the real measure of the unit ball, for the exponent `s = n e`, where `n` is the
dimension. -/
theorem addHaar_real_ball_rpow_of_finrank_mul_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {r : ℝ} (hr : 0 < r) {e s : ℝ} (hs : (finrank ℝ E : ℝ) * e = s) :
    mu.real (ball x r) ^ e = r ^ s * mu.real (ball 0 1) ^ e := by
  rw [addHaar_real_ball_rpow _ _ hr, hs]

/-- A real power `e` of the measure of a ball of radius `r > 0` is the extended nonnegative number
`r ^ s μ(B(0, 1)) ^ e`, for the exponent `s = n e`, where `n` is the dimension. -/
theorem addHaar_ball_rpow_of_finrank_mul_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {r : ℝ} (hr : 0 < r) {e s : ℝ} (hs : (finrank ℝ E : ℝ) * e = s) :
    mu (ball x r) ^ e = ENNReal.ofReal (r ^ s * mu.real (ball 0 1) ^ e) := by
  rw [← ofReal_measureReal measure_ball_lt_top.ne,
    ENNReal.ofReal_rpow_of_pos (Metric.measureReal_ball_pos mu x hr),
    addHaar_real_ball_rpow_of_finrank_mul_eq mu x hr hs]

/-- The factor `r μ (ball x r) ^ (-1 / q)` scales as `r ^ (1 - n / q)`, where `n` is the
dimension. -/
theorem ofReal_mul_addHaar_ball_rpow_neg_inv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {r : ℝ} (hr : 0 < r) (q : ℝ) :
    ENNReal.ofReal r * mu (ball x r) ^ (-q⁻¹) =
      mu (ball 0 1) ^ (-q⁻¹) * ENNReal.ofReal (r ^ (1 - finrank ℝ E / q)) := by
  have hexp : r ^ (1 - finrank ℝ E / q) = r * (r ^ finrank ℝ E) ^ (-q⁻¹) := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one, div_eq_mul_inv, neg_mul_eq_mul_neg,
      Real.rpow_mul hr.le, Real.rpow_natCast]
  rw [addHaar_ball_of_pos mu x hr, hexp, ENNReal.ofReal_mul hr.le,
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne,
    ENNReal.ofReal_rpow_of_pos (by positivity)]
  ring

/-- Every real power, of either sign, of the measure of a ball of positive radius is finite. -/
theorem addHaar_ball_rpow_ne_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] (mu : Measure E) [mu.IsAddHaarMeasure] (x : E) {r : ℝ} (hr : 0 < r)
    (q : ℝ) : mu (ball x r) ^ q ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_ne_zero (measure_ball_pos mu x hr).ne' measure_ball_lt_top.ne

/-- Shrinking the radius of a ball by a factor `κ ≥ 1` divides its real measure by `κⁿ`, where `n`
is the dimension, so `μ (ball y (R / κ)) ^ e ≤ κⁿ μ (ball x R) ^ e` for every exponent `e ≥ -1`,
whatever the centres `x` and `y`. -/
theorem addHaar_real_ball_div_rpow_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x y : E) {R κ : ℝ} (hR : 0 < R) (hκ : 1 ≤ κ) {e : ℝ} (he : -1 ≤ e) :
    mu.real (ball y (R / κ)) ^ e ≤ κ ^ finrank ℝ E * mu.real (ball x R) ^ e := by
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hμR : 0 < mu.real (ball x R) := Metric.measureReal_ball_pos mu x hR
  have h := mu.addHaar_real_ball_div_addHaar_real_ball x y hR (div_pos hR hκ0)
  rw [div_div_cancel_left₀ hR.ne', inv_pow, div_eq_iff hμR.ne'] at h
  rw [h, Real.mul_rpow (by positivity) hμR.le, Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity)]
  gcongr
  calc (κ ^ finrank ℝ E) ^ (-e) ≤ (κ ^ finrank ℝ E) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hκ) (by linarith)
    _ = κ ^ finrank ℝ E := Real.rpow_one _

/-- Halving the radius of a ball divides its real measure by `2ⁿ`, where `n` is the dimension, so
`μ (ball x (R / 2)) ^ e ≤ 2ⁿ μ (ball x R) ^ e` for every exponent `e ≥ -1`. -/
theorem addHaar_real_ball_half_rpow_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {R : ℝ} (hR : 0 < R) {e : ℝ} (he : -1 ≤ e) :
    mu.real (ball x (R / 2)) ^ e ≤ 2 ^ finrank ℝ E * mu.real (ball x R) ^ e :=
  mu.addHaar_real_ball_div_rpow_le x x hR one_le_two he

/-- Shrinking the radius of a ball by a factor `κ ≥ 1` divides its measure by `κⁿ`, where `n` is
the dimension, so `μ (ball y (R / κ)) ^ e ≤ κⁿ μ (ball x R) ^ e` for every exponent `e ≥ -1`,
whatever the centres `x` and `y`. -/
theorem addHaar_ball_div_rpow_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x y : E) {R κ : ℝ} (hR : 0 < R) (hκ : 1 ≤ κ) {e : ℝ} (he : -1 ≤ e) :
    mu (ball y (R / κ)) ^ e ≤ ENNReal.ofReal κ ^ finrank ℝ E * mu (ball x R) ^ e := by
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hpos (z : E) (r : ℝ) (hr : 0 < r) : 0 < mu.real (ball z r) :=
    Metric.measureReal_ball_pos mu z hr
  have hofReal (z : E) (r : ℝ) : mu (ball z r) = ENNReal.ofReal (mu.real (ball z r)) := by
    rw [measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  rw [hofReal, hofReal, ENNReal.ofReal_rpow_of_pos (hpos y _ (div_pos hR hκ0)),
    ENNReal.ofReal_rpow_of_pos (hpos x R hR), ← ENNReal.ofReal_pow hκ0.le,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mu.addHaar_real_ball_div_rpow_le x y hR hκ he)

/-- For `R / 2 ≤ ρ` and a nonpositive exponent `e ≥ -1`, `μ (ball x ρ) ^ e ≤ 2ⁿ μ (ball x R) ^ e`,
where `n` is the dimension. -/
theorem addHaar_ball_rpow_le_of_half_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {R ρ : ℝ} (hR : 0 < R) (hρ : R / 2 ≤ ρ) {e : ℝ} (he : -1 ≤ e) (he0 : e ≤ 0) :
    mu (ball x ρ) ^ e ≤ 2 ^ finrank ℝ E * mu (ball x R) ^ e :=
  (ENNReal.rpow_le_rpow_of_nonpos (measure_mono (ball_subset_ball hρ)) he0).trans
    (by simpa only [ENNReal.ofReal_ofNat] using mu.addHaar_ball_div_rpow_le x x hR one_le_two he)

/-- Hölder's inequality on a ball: for `p₀ ≤ p`, the `L^{p₀}` norm on `B(x₀, R)` is at most the
`L^p` norm times `(Rⁿ |B(0, 1)|)^{1/p₀ - 1/p}`, where `n` is the dimension. For `R > 0` this
factor is `|B(x₀, R)|^{1/p₀ - 1/p}`; for `R ≤ 0` the ball is empty, so the inequality holds
trivially and the factor need not be the volume. -/
theorem eLpNorm_ball_le_mul_rpow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] {f : E → F} {p₀ p R : ℝ} {x₀ : E}
    (hp₀0 : 0 < p₀) (hp₀p : p₀ ≤ p) (hf : AEStronglyMeasurable f (mu.restrict (ball x₀ R))) :
    eLpNorm f (ENNReal.ofReal p₀) (mu.restrict (ball x₀ R)) ≤
      eLpNorm f (ENNReal.ofReal p) (mu.restrict (ball x₀ R)) *
        ENNReal.ofReal ((R ^ finrank ℝ E * mu.real (ball (0 : E) 1)) ^ (1 / p₀ - 1 / p)) := by
  rcases le_or_gt R 0 with hR | hR
  · simp [Metric.ball_eq_empty.2 hR]
  have he : 0 ≤ 1 / p₀ - 1 / p := sub_nonneg.2 (one_div_le_one_div_of_le hp₀0 hp₀p)
  have hV : mu (ball (0 : E) 1) = ENNReal.ofReal (mu.real (ball (0 : E) 1)) :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hvol : mu.restrict (ball x₀ R) Set.univ =
      ENNReal.ofReal (R ^ finrank ℝ E * mu.real (ball (0 : E) 1)) := by
    rw [Measure.restrict_apply_univ, Measure.addHaar_ball_of_pos mu x₀ hR, hV,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hp₀p) hf
  rwa [hvol, ENNReal.toReal_ofReal hp₀0.le, ENNReal.toReal_ofReal (hp₀0.le.trans hp₀p),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) he] at h

/-- The `L^q` norm of a constant `c` on a ball of radius `r > 0` is `‖c‖ |B(x, r)|^{1/q}`, that is
`‖c‖ (rⁿ |B(0, 1)|)^{1/q}`, where `n` is the dimension. For `q = ∞` the factor is `1`. -/
theorem toReal_eLpNorm_const_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] (c : F) {q : ENNReal} (hq : q ≠ 0) (x : E) {r : ℝ}
    (hr : 0 < r) :
    (eLpNorm (fun _ : E => c) q (mu.restrict (ball x r))).toReal =
      ‖c‖ * (r ^ finrank ℝ E * mu.real (ball (0 : E) 1)) ^ (1 / q.toReal) := by
  rw [eLpNorm_const _ hq (Measure.restrict_eq_zero.not.2 (measure_ball_pos mu x hr).ne'),
    ENNReal.toReal_mul, Measure.restrict_apply_univ, ← ENNReal.toReal_rpow, ← measureReal_def,
    mu.addHaar_real_ball_of_pos x hr, toReal_eNorm]

/-- On a ball `B(z, r)` of radius `r > 0`, the `Lᵖ` norm, `p > 0`, of an almost everywhere
nonnegative function `f` with `f ^ p` integrable is
`r^(n/p) |B(0, 1)|^(1/p) (⨍_{B(z, r)} f^p)^(1/p)`, where `n` is the dimension: the integral form
`MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm`, with the measure of the ball scaled out. -/
theorem eLpNorm_ball_eq_ofReal_rpow_mul_setAverage_rpow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    {f : E → ℝ} {p r : ℝ} {z : E} (hp : 0 < p) (hr : 0 < r)
    (hmeas : AEStronglyMeasurable f (mu.restrict (ball z r)))
    (hnonneg : ∀ᵐ x ∂mu.restrict (ball z r), 0 ≤ f x)
    (hint : IntegrableOn (fun x ↦ f x ^ p) (ball z r) mu) :
    eLpNorm f (ENNReal.ofReal p) (mu.restrict (ball z r)) =
      ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / p) * mu.real (ball (0 : E) 1) ^ p⁻¹ *
        (⨍ x in ball z r, f x ^ p ∂mu) ^ p⁻¹) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hnorm : (fun x ↦ ‖f x‖ ^ p) =ᵐ[mu.restrict (ball z r)] fun x ↦ f x ^ p := by
    filter_upwards [hnonneg] with x hx
    rw [Real.norm_of_nonneg hx]
  have hmem : MemLp f (ENNReal.ofReal p) (mu.restrict (ball z r)) := by
    refine (integrable_norm_rpow_iff hmeas hp0 ENNReal.ofReal_ne_top).1 ?_
    rw [ENNReal.toReal_ofReal hp.le]
    exact hint.congr hnorm.symm
  -- The `Lᵖ` norm is the `p`-th root of `∫_{B(z, r)} f^p`.
  rw [hmem.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le,
    integral_congr_ae hnorm]
  congr 1
  -- That integral is `|B(z, r)| ⨍_{B(z, r)} f^p`, and `|B(z, r)|^(1/p) = r^(n/p) |B(0, 1)|^(1/p)`.
  have havg : 0 ≤ ⨍ x in ball z r, f x ^ p ∂mu := by
    rw [setAverage_eq]
    exact smul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg_of_ae (hnonneg.mono fun x hx ↦ Real.rpow_nonneg hx p))
  rw [← measure_smul_setAverage _ measure_ball_lt_top.ne, smul_eq_mul,
    Real.mul_rpow measureReal_nonneg havg,
    mu.addHaar_real_ball_rpow_of_finrank_mul_eq z hr (div_eq_mul_inv _ p).symm]

/-- Hölder's inequality on a ball, in scale-invariant form: for `0 < p₀ ≤ p`, `R > 0` and `f` in
`L^p` on `B = B(x₀, R)` in dimension `n`, `R^(-n/p₀) ‖f‖_{L^{p₀}(B)}` is at most
`|B(0, 1)|^(1/p₀ - 1/p) R^(-n/p) ‖f‖_{L^p(B)}`. -/
theorem rpow_neg_mul_toReal_eLpNorm_ball_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] {f : E → F} {p₀ p R : ℝ} {x₀ : E} (hR : 0 < R)
    (hp₀0 : 0 < p₀) (hp₀p : p₀ ≤ p) (hf : MemLp f (ENNReal.ofReal p) (mu.restrict (ball x₀ R))) :
    R ^ (-((finrank ℝ E : ℝ) / p₀)) *
        (eLpNorm f (ENNReal.ofReal p₀) (mu.restrict (ball x₀ R))).toReal ≤
      mu.real (ball (0 : E) 1) ^ (1 / p₀ - 1 / p) *
        (R ^ (-((finrank ℝ E : ℝ) / p)) *
          (eLpNorm f (ENNReal.ofReal p) (mu.restrict (ball x₀ R))).toReal) := by
  have hω : 0 ≤ mu.real (ball (0 : E) 1) := measureReal_nonneg
  have hV : 0 ≤ (R ^ finrank ℝ E * mu.real (ball (0 : E) 1)) ^ (1 / p₀ - 1 / p) :=
    Real.rpow_nonneg (mul_nonneg (by positivity) hω) _
  have hhol := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top ENNReal.ofReal_ne_top)
    (eLpNorm_ball_le_mul_rpow mu (x₀ := x₀) hp₀0 hp₀p hf.aestronglyMeasurable)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hV] at hhol
  -- `R^(-n/p₀) (Rⁿ |B(0, 1)|)^(1/p₀ - 1/p) = |B(0, 1)|^(1/p₀ - 1/p) R^(-n/p)`.
  have hRpow : R ^ (-((finrank ℝ E : ℝ) / p₀)) *
      (R ^ finrank ℝ E * mu.real (ball (0 : E) 1)) ^ (1 / p₀ - 1 / p) =
        mu.real (ball (0 : E) 1) ^ (1 / p₀ - 1 / p) * R ^ (-((finrank ℝ E : ℝ) / p)) := by
    rw [Real.mul_rpow (by positivity) hω, ← Real.rpow_natCast, ← Real.rpow_mul hR.le,
      ← mul_assoc, ← Real.rpow_add hR, mul_comm]
    congr 2
    field_simp
    ring
  calc R ^ (-((finrank ℝ E : ℝ) / p₀)) *
        (eLpNorm f (ENNReal.ofReal p₀) (mu.restrict (ball x₀ R))).toReal
      ≤ R ^ (-((finrank ℝ E : ℝ) / p₀)) *
          ((eLpNorm f (ENNReal.ofReal p) (mu.restrict (ball x₀ R))).toReal *
            (R ^ finrank ℝ E * mu.real (ball (0 : E) 1)) ^ (1 / p₀ - 1 / p)) := by
        gcongr
    _ = _ := by rw [mul_left_comm, hRpow]; ring

/-- A function bounded by `B` almost everywhere on the ball `B(x₀, R)` of radius `R > 0`, in
dimension `n`, has `L^p` norm there at most a constant times `R^(n/p) B`: for every exponent `s`,
`R^(s - n/p) ‖f‖_{L^p(B(x₀, R))} ≤ |B(0, 1)|^(1/p) R^s B`. For `s = 0` the left side is the
scale-invariant `L^p` norm; for `s = 2` and `p > n/2` it is the Morrey gain of a bounded
right-hand side of a second-order equation. For `p ≤ 0` the `L^p` norm vanishes. -/
theorem rpow_sub_mul_toReal_eLpNorm_ball_le_of_ae_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] {f : E → F} {p R B : ℝ} {x₀ : E} (s : ℝ) (hR : 0 < R)
    (hf : AEStronglyMeasurable f (mu.restrict (ball x₀ R)))
    (hfB : ∀ᵐ x ∂mu.restrict (ball x₀ R), ‖f x‖ ≤ B) :
    R ^ (s - (finrank ℝ E : ℝ) / p) *
        (eLpNorm f (ENNReal.ofReal p) (mu.restrict (ball x₀ R))).toReal ≤
      mu.real (ball (0 : E) 1) ^ (1 / p) * (R ^ s * B) := by
  suffices h : R ^ (-((finrank ℝ E : ℝ) / p)) *
      (eLpNorm f (ENNReal.ofReal p) (mu.restrict (ball x₀ R))).toReal ≤
        mu.real (ball (0 : E) 1) ^ (1 / p) * B by
    rw [sub_eq_add_neg, Real.rpow_add hR, mul_assoc, mul_left_comm _ (R ^ s)]
    exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hR.le s)
  have hne : mu.restrict (ball x₀ R) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    exact (measure_ball_pos mu x₀ hR).ne'
  have hB : 0 ≤ B := by
    have := ae_neBot.2 hne
    obtain ⟨x, hx⟩ := hfB.exists
    exact (norm_nonneg _).trans hx
  have hω : 0 ≤ mu.real (ball (0 : E) 1) := measureReal_nonneg
  rcases le_or_gt p 0 with hp | hp
  · rw [ENNReal.ofReal_of_nonpos hp, eLpNorm_exponent_zero hf]
    simpa using mul_nonneg (Real.rpow_nonneg hω _) hB
  have hle := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal p) hf hfB
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hp.le] at hle
  have hnorm : (eLpNorm f (ENNReal.ofReal p) (mu.restrict (ball x₀ R))).toReal ≤
      mu.real (ball x₀ R) ^ p⁻¹ * B := by
    refine (ENNReal.toReal_mono (by finiteness) hle).trans_eq ?_
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hB, measureReal_def]
  calc R ^ (-((finrank ℝ E : ℝ) / p)) *
        (eLpNorm f (ENNReal.ofReal p) (mu.restrict (ball x₀ R))).toReal
      ≤ R ^ (-((finrank ℝ E : ℝ) / p)) * (mu.real (ball x₀ R) ^ p⁻¹ * B) := by gcongr
    _ = _ := by
        rw [addHaar_real_ball_rpow _ _ hR, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hR,
          one_div]
        congr 1
        rw [← div_eq_mul_inv, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Hölder's inequality for the `L²` mass on a ball: for `2 ≤ q` and a function `g` in `L^q(t)`,
the integral of `‖g‖²` over a ball `B(x, r) ⊆ t` of radius `r > 0` is at most
`‖g‖²_{L^q(t)} |B(0, 1)|^{1 - 2/q} r^{n (1 - 2/q)}`, where `n` is the dimension. -/
theorem _root_.MeasureTheory.MemLp.setIntegral_ball_norm_sq_le_eLpNorm_sq_mul_rpow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] {g : E → F} {t : Set E} {q : ENNReal}
    (hg : MemLp g q (mu.restrict t)) (hq : 2 ≤ q) {x : E} {r : ℝ} (hr : 0 < r)
    (hsub : ball x r ⊆ t) :
    ∫ y in ball x r, ‖g y‖ ^ 2 ∂mu ≤ (eLpNorm g q (mu.restrict t)).toReal ^ 2 *
      (mu.real (ball (0 : E) 1) ^ (1 - 2 / q.toReal) *
        r ^ ((finrank ℝ E : ℝ) * (1 - 2 / q.toReal))) := by
  have h := hg.setIntegral_norm_sq_le_eLpNorm_sq_mul_measureReal_rpow hq hsub
    measure_ball_lt_top.ne
  rwa [addHaar_real_ball_of_pos mu x hr, Real.mul_rpow (by positivity) measureReal_nonneg,
    ← Real.rpow_natCast r, ← Real.rpow_mul hr.le, mul_comm (r ^ _)] at h

/-- For a ball of radius `r > 0` in dimension `n`, `n / r` times its real measure is
`n rⁿ⁻¹` times the real measure of the unit ball, the derivative in `r` of its measure. -/
theorem finrank_div_mul_addHaar_real_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {r : ℝ} (hr : 0 < r) :
    finrank ℝ E / r * mu.real (ball x r) =
      finrank ℝ E * r ^ (finrank ℝ E - 1) * mu.real (ball 0 1) := by
  rcases (finrank ℝ E).eq_zero_or_pos with h0 | hpos
  · simp [h0]
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos hpos
  rw [mu.addHaar_real_ball_of_pos x hr]
  cases hn : finrank ℝ E with
  | zero => simp
  | succ k =>
    simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
    field_simp
    ring

/-- The real measure of the ball of radius `ρ` about `x`, as a function of `ρ`, has derivative
`n rⁿ⁻¹` times the real measure of the unit ball at every `r > 0`, where `n` is the dimension. -/
theorem hasDerivAt_measureReal_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun ρ => mu.real (ball x ρ))
      (finrank ℝ E * r ^ (finrank ℝ E - 1) * mu.real (ball 0 1)) r := by
  refine ((hasDerivAt_pow (finrank ℝ E) r).mul_const (mu.real (ball 0 1))).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with ρ hρ
  exact mu.addHaar_real_ball_of_pos x hρ

/-- For a ball of radius `r > 0` in dimension `n`, the ratio
`μ (ball 0 1) * (diam (ball x r)) ^ (n + 1) / μ (ball x r)` of real measures is at most
`2 ^ (n + 1) * r`. This is the constant of the Poincaré–Wirtinger inequality on a convex domain,
evaluated on a ball. -/
theorem addHaar_real_ball_mul_diam_ball_pow_div_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {r : ℝ} (hr : 0 < r) :
    mu.real (ball 0 1) * diam (ball x r) ^ (finrank ℝ E + 1) / mu.real (ball x r) ≤
      2 ^ (finrank ℝ E + 1) * r := by
  have homega : 0 < mu.real (ball (0 : E) 1) :=
    Metric.measureReal_ball_pos mu 0 one_pos
  rw [mu.addHaar_real_ball_of_pos x hr, div_le_iff₀ (by positivity)]
  calc mu.real (ball (0 : E) 1) * diam (ball x r) ^ (finrank ℝ E + 1)
      ≤ mu.real (ball (0 : E) 1) * (2 * r) ^ (finrank ℝ E + 1) := by
        gcongr
        exact diam_ball hr.le
    _ = 2 ^ (finrank ℝ E + 1) * r * (r ^ finrank ℝ E * mu.real (ball (0 : E) 1)) := by ring

/-- For a ball of radius `r > 0` in dimension `n`, the ratio
`μ (ball 0 1) ^ (1 - 1/n) * (diam (ball x r)) ^ n / μ (ball x r)` of real measures is at most
`2 ^ n / μ (ball 0 1) ^ (1/n)`, whatever the radius. This is the constant of the localized
Poincaré–Wirtinger inequality on a convex domain, evaluated on a ball. -/
theorem addHaar_real_ball_rpow_mul_diam_ball_pow_div_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {r : ℝ} (hr : 0 < r) :
    mu.real (ball 0 1) ^ (1 - (finrank ℝ E : ℝ)⁻¹) * diam (ball x r) ^ finrank ℝ E /
        mu.real (ball x r) ≤
      2 ^ finrank ℝ E / mu.real (ball 0 1) ^ (finrank ℝ E : ℝ)⁻¹ := by
  set n := finrank ℝ E
  set ω := mu.real (ball (0 : E) 1)
  have homega : 0 < ω :=
    Metric.measureReal_ball_pos mu 0 one_pos
  rw [mu.addHaar_real_ball_of_pos x hr]
  calc ω ^ (1 - (n : ℝ)⁻¹) * diam (ball x r) ^ n / (r ^ n * ω)
      ≤ ω ^ (1 - (n : ℝ)⁻¹) * (2 * r) ^ n / (r ^ n * ω) := by
        gcongr
        exact diam_ball hr.le
    _ = 2 ^ n / ω ^ (n : ℝ)⁻¹ := by
        rw [Real.rpow_sub homega, Real.rpow_one]
        field_simp
        ring

/-- Closed and open balls agree up to a null set in a nontrivial finite-dimensional space. -/
theorem addHaar_closedBall_ae_eq_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (x : E) (r : ℝ) :
    closedBall x r =ᵐ[mu] ball x r :=
  (ae_eq_of_subset_of_measure_ge ball_subset_closedBall
    (mu.addHaar_closedBall_eq_addHaar_ball x r).le
    measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne).symm

/-- At nonzero radius, closed and open balls agree up to a null set even in a trivial space. -/
theorem addHaar_closedBall_ae_eq_ball_of_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (x : E) (r : ℝ) (hr : r ≠ 0) :
    closedBall x r =ᵐ[mu] ball x r := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · apply Filter.EventuallyEqSet.of_eq
    ext y
    simp [mem_closedBall, mem_ball, Subsingleton.elim y x, le_iff_lt_or_eq, Ne.symm hr]
  · exact mu.addHaar_closedBall_ae_eq_ball x r

/-- Closed and open annuli with the same center and radii agree up to a Haar-null set. -/
theorem addHaar_setOf_le_norm_sub_le_ae_eq_setOf_lt_norm_sub_lt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (c : E) (a b : ℝ) :
    {z : E | a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ b} =ᵐ[mu] {z : E | a < ‖z - c‖ ∧ ‖z - c‖ < b} := by
  have hclosed : {z : E | a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ b} = closedBall c b \ ball c a := by
    ext x
    simp [dist_eq_norm, and_comm]
  have hopen : {z : E | a < ‖z - c‖ ∧ ‖z - c‖ < b} = ball c b \ closedBall c a := by
    ext x
    simp [dist_eq_norm, and_comm]
  rw [hclosed, hopen]
  exact (mu.addHaar_closedBall_ae_eq_ball c b).diff (mu.addHaar_closedBall_ae_eq_ball c a).symm

/-- A closed annulus and its interior agree up to an additive Haar null set. -/
theorem addHaar_setOf_le_norm_sub_le_ae_eq_interior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure] (c : E) (a b : ℝ) :
    {z : E | a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ b} =ᵐ[mu]
      interior {z : E | a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ b} := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact Filter.EventuallyEqSet.of_eq (isOpen_discrete _).interior_eq.symm
  · let U := {z : E | a < ‖z - c‖ ∧ ‖z - c‖ < b}
    have hn : Continuous fun z : E ↦ ‖z - c‖ := (continuous_id.sub continuous_const).norm
    have hopen : IsOpen U := (isOpen_lt continuous_const hn).inter (isOpen_lt hn continuous_const)
    have hsub : U ⊆ interior {z : E | a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ b} :=
      interior_maximal (fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩) hopen
    filter_upwards [mu.addHaar_setOf_le_norm_sub_le_ae_eq_setOf_lt_norm_sub_lt c a b] with z hz
    exact ⟨fun h ↦ hsub (hz.mp h), fun h ↦ interior_subset h⟩

/-- In a nontrivial finite-dimensional space, restricting an additive Haar measure to a closed
ball or to the open ball of the same radius gives the same measure. -/
theorem _root_.MeasureTheory.Measure.restrict_closedBall_eq_restrict_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (x : E) (r : ℝ) :
    mu.restrict (closedBall x r) = mu.restrict (ball x r) :=
  Measure.restrict_congr_set (mu.addHaar_closedBall_ae_eq_ball x r)

/-- At nonzero radius, restricting an additive Haar measure to a closed ball or to the open ball
of the same radius gives the same measure, even in a trivial space. -/
theorem _root_.MeasureTheory.Measure.restrict_closedBall_eq_restrict_ball_of_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (x : E) {r : ℝ} (hr : r ≠ 0) :
    mu.restrict (closedBall x r) = mu.restrict (ball x r) :=
  Measure.restrict_congr_set (mu.addHaar_closedBall_ae_eq_ball_of_ne_zero x r hr)

/-- In a nontrivial finite-dimensional space, the part of a set `s` in a closed ball has the
measure of its part in the open ball of the same radius, since spheres are null. -/
theorem addHaar_inter_closedBall_eq_addHaar_inter_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (s : Set E) (x : E) (r : ℝ) :
    mu (s ∩ closedBall x r) = mu (s ∩ ball x r) :=
  measure_congr (Filter.EventuallyEqSet.rfl.inter (mu.addHaar_closedBall_ae_eq_ball x r))

/-- At nonzero radius, the part of a set `s` in a closed ball has the measure of its part in the
open ball of the same radius, even in a trivial space. -/
theorem addHaar_inter_closedBall_eq_addHaar_inter_ball_of_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (s : Set E) (x : E) {r : ℝ} (hr : r ≠ 0) :
    mu (s ∩ closedBall x r) = mu (s ∩ ball x r) :=
  measure_congr
    (Filter.EventuallyEqSet.rfl.inter (mu.addHaar_closedBall_ae_eq_ball_of_ne_zero x r hr))

/-- In a nontrivial finite-dimensional space, restricting the restriction of an additive Haar
measure to a set `Ω` further to a closed ball is restricting it to the intersection of `Ω` with
the open ball of the same radius, since spheres are null. So the averages over closed balls for
`mu.restrict Ω` are the averages over `ball x r ∩ Ω`. -/
theorem _root_.MeasureTheory.Measure.restrict_restrict_closedBall_eq_restrict_ball_inter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (Ω : Set E) (x : E) (r : ℝ) :
    (mu.restrict Ω).restrict (closedBall x r) = mu.restrict (ball x r ∩ Ω) := by
  rw [Measure.restrict_restrict measurableSet_closedBall]
  exact Measure.restrict_congr_set
    ((mu.addHaar_closedBall_ae_eq_ball x r).inter Filter.EventuallyEqSet.rfl)

/-- A set `Ω` has density at least `c` in an open ball for an additive Haar measure, that is
`c μ(ball x r) ≤ μ(ball x r ∩ Ω)`, if and only if it has density at least `c` in the closed ball
of the same radius, since closed and open balls differ by a null set. -/
theorem mul_measureReal_ball_le_measureReal_ball_inter_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] {Ω : Set E} {x : E} {r : ℝ} {c : NNReal} :
    (c : ℝ) * mu.real (ball x r) ≤ mu.real (ball x r ∩ Ω) ↔
      (c : ENNReal) * mu (closedBall x r) ≤ mu (closedBall x r ∩ Ω) := by
  rw [mu.addHaar_closedBall_eq_addHaar_ball, measure_congr
    ((mu.addHaar_closedBall_ae_eq_ball x r).inter Filter.EventuallyEqSet.rfl),
    ← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.coe_ne_top measure_ball_lt_top.ne)
      measure_ball_inter_ne_top]
  simp [measureReal_def]

/-- A null-measurable set inside a closed ball of radius `r` agrees up to a null set with this
closed ball if and only if it has the measure of some closed ball of radius `r`. -/
theorem ae_eq_closedBall_iff_measure_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure] {s : Set E}
    (hsm : NullMeasurableSet s mu) {c x : E} {r : ℝ} (hc : s ⊆ closedBall c r) :
    s =ᵐ[mu] closedBall c r ↔ mu s = mu (closedBall x r) := by
  rw [mu.addHaar_closedBall_center x, ← mu.addHaar_closedBall_center c]
  exact ⟨measure_congr,
    fun h ↦ ae_eq_of_subset_of_measure_ge hc h.ge hsm measure_closedBall_lt_top.ne⟩

/-- In a nontrivial finite-dimensional space, comparing the measures of two concentric balls is
comparing their radii, as long as the first radius is nonnegative. -/
theorem addHaar_ball_lt_addHaar_ball_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {a b : ℝ} (ha : 0 ≤ a) :
    mu (ball x a) < mu (ball x b) ↔ a < b := by
  refine ⟨fun h ↦ lt_of_not_ge fun hba ↦ h.not_ge (measure_mono (ball_subset_ball hba)),
    fun hab ↦ ?_⟩
  rw [mu.addHaar_ball x ha, mu.addHaar_ball x (ha.trans hab.le)]
  exact ENNReal.mul_lt_mul_left (measure_ball_pos mu 0 one_pos).ne' measure_ball_lt_top.ne
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2
      (pow_lt_pow_left₀ hab ha finrank_pos.ne'))

/-- Every finite nonnegative value is the measure of a centered ball in a nontrivial
finite-dimensional real normed space. -/
theorem exists_nonneg_addHaar_ball_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    {m : ENNReal} (hm : m ≠ ⊤) : ∃ r : ℝ, 0 ≤ r ∧ mu (ball (0 : E) r) = m := by
  have hω0 : mu (ball (0 : E) 1) ≠ 0 := (measure_ball_pos mu 0 one_pos).ne'
  refine ⟨(m / mu (ball (0 : E) 1)).toReal ^ (finrank ℝ E : ℝ)⁻¹, by positivity, ?_⟩
  rw [mu.addHaar_ball 0 (by positivity),
    Real.rpow_inv_natCast_pow ENNReal.toReal_nonneg finrank_pos.ne',
    ENNReal.ofReal_toReal (ENNReal.div_ne_top hm hω0),
    ENNReal.div_mul_cancel hω0 measure_ball_lt_top.ne]

/-- In a finite-dimensional real normed space, the points whose centered norm-radius
ball has measure strictly below that of the centered radius-`r` ball form exactly that ball.
No sign condition on `r` is needed. -/
theorem setOf_addHaar_ball_norm_lt_addHaar_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (r : ℝ) :
    {x : E | mu (ball (0 : E) ‖x‖) < mu (ball 0 r)} = ball 0 r := by
  ext x
  rcases subsingleton_or_nontrivial E with hE | hE
  · obtain rfl : x = 0 := Subsingleton.elim _ _
    rcases le_or_gt r 0 with hr | hr
    · simp [Metric.ball_eq_empty.2 hr]
    · simp [measure_ball_pos mu 0 hr, hr]
  rw [Set.mem_ofPred_eq, mu.addHaar_ball_lt_addHaar_ball_iff 0 (norm_nonneg x),
    mem_ball_zero_iff]

/-- In a nontrivial finite-dimensional space, `{x | μ (ball 0 ‖x‖) < m}` is the centered open ball
of `μ`-measure `m` when `m` is finite, and the whole space when `m = ∞`; in both cases its
measure is `m`. -/
theorem addHaar_setOf_addHaar_ball_norm_lt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (m : ENNReal) :
    mu {x | mu (ball (0 : E) ‖x‖) < m} = m := by
  rcases eq_or_ne m ⊤ with rfl | hm
  · simp [measure_ball_lt_top, measure_univ_of_isAddLeftInvariant]
  -- For finite `m`, pick the radius `r` of the centered ball of measure `m`.
  obtain ⟨r, _, hr⟩ := mu.exists_nonneg_addHaar_ball_eq hm
  rw [← hr, mu.setOf_addHaar_ball_norm_lt_addHaar_ball]

/-- A closed ball of radius `R ≤ c r` has at most `cⁿ` times the real measure of a closed ball of
radius `r > 0`, whatever their centres, where `n` is the dimension. -/
theorem addHaar_real_closedBall_div_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x y : E) {c r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hRr : R ≤ c * r) :
    mu.real (closedBall x R) / mu.real (closedBall y r) ≤ c ^ finrank ℝ E := by
  have hball : 0 < mu.real (ball (0 : E) 1) :=
    Metric.measureReal_ball_pos mu 0 one_pos
  rw [mu.addHaar_real_closedBall x hR, mu.addHaar_real_closedBall y hr.le,
    mul_div_mul_right _ _ hball.ne', div_le_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ hR hRr _

/-- If a set `s` has density at least `c > 0` in `closedBall y ε`, in the sense that
`c μ(closedBall y ε) ≤ μ(closedBall y ε ∩ s)`, then for `0 ≤ r ≤ 2 ε` a closed ball of radius `r`
has at most `2ⁿ / c` times the `μ.restrict s`-measure of `closedBall y ε`, whatever its centre,
where `n` is the dimension. -/
theorem addHaar_real_restrict_closedBall_div_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x y : E) {s : Set E} {c : NNReal} {ε r : ℝ} (hc : 0 < c) (hε : 0 < ε) (hr : 0 ≤ r)
    (hrε : r ≤ 2 * ε) (hd : (c : ENNReal) * mu (closedBall y ε) ≤ mu (closedBall y ε ∩ s)) :
    (mu.restrict s).real (closedBall x r) / (mu.restrict s).real (closedBall y ε) ≤
      2 ^ finrank ℝ E / c := by
  have hy : 0 < mu.real (closedBall y ε) :=
    ENNReal.toReal_pos (measure_closedBall_pos mu y hε).ne' measure_closedBall_lt_top.ne
  have hden : c * mu.real (closedBall y ε) ≤ (mu.restrict s).real (closedBall y ε) := by
    rw [measureReal_restrict_apply measurableSet_closedBall, measureReal_def, measureReal_def,
      ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      ((measure_mono Set.inter_subset_left).trans_lt measure_closedBall_lt_top).ne hd
  have hnum : (mu.restrict s).real (closedBall x r) ≤ mu.real (closedBall x r) :=
    ENNReal.toReal_mono measure_closedBall_lt_top.ne (Measure.restrict_apply_le _ _)
  calc (mu.restrict s).real (closedBall x r) / (mu.restrict s).real (closedBall y ε)
      ≤ mu.real (closedBall x r) / (c * mu.real (closedBall y ε)) :=
        div_le_div₀ measureReal_nonneg hnum (mul_pos (NNReal.coe_pos.2 hc) hy) hden
    _ = mu.real (closedBall x r) / mu.real (closedBall y ε) / c := by rw [mul_comm, div_div]
    _ ≤ 2 ^ finrank ℝ E / c := by
        gcongr
        exact mu.addHaar_real_closedBall_div_le x y hε hr hrε

/-- If a set `s` has density at least `c` in `closedBall x r`, `r > 0`, in the sense that
`c μ(closedBall x r) ≤ μ(closedBall x r ∩ s)`, then the `μ.restrict s`-measure of the ball is at
least `c rⁿ μ(closedBall 0 1)`, where `n` is the dimension. -/
theorem ofReal_mul_rpow_mul_le_addHaar_restrict_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {s : Set E} {c : NNReal} {r : ℝ} (hr : 0 < r)
    (hd : (c : ENNReal) * mu (closedBall x r) ≤ mu (closedBall x r ∩ s)) :
    ENNReal.ofReal (c * r ^ (finrank ℝ E : ℝ) * mu.real (closedBall 0 1)) ≤
      mu.restrict s (closedBall x r) := by
  rw [Measure.restrict_apply measurableSet_closedBall]
  refine le_trans (le_of_eq ?_) hd
  rw [mu.addHaar_closedBall' x hr.le, ← Real.rpow_natCast, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal, mul_assoc, measureReal_def,
    ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]

/-- The closed ball of radius `c r`, for `c ≥ 0` and `r > 0`, has `cⁿ` times the real measure of
the open ball of radius `r` with the same centre, where `n` is the dimension. -/
theorem addHaar_real_closedBall_mul_eq_pow_mul_addHaar_real_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) :
    mu.real (closedBall x (c * r)) = c ^ finrank ℝ E * mu.real (ball x r) := by
  rw [mu.addHaar_real_closedBall x (by positivity), mu.addHaar_real_ball_of_pos x hr, mul_pow]
  ring

/-- A quadratic pointwise bound on a closed ball gives a squared-norm integral bound
with radius exponent equal to the dimension plus four. The dimension enters through the
closed-ball scaling formula `MeasureTheory.Measure.addHaar_closedBall`. -/
theorem setLIntegral_norm_sq_le_of_norm_le_mul_norm_sub_sq
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    [SeminormedAddGroup F] {g : E → F} {c : E} {r M : ℝ}
    (hg : ∀ x ∈ closedBall c r, ‖g x‖ ≤ M * ‖x - c‖ ^ 2) :
    (∫⁻ x in closedBall c r, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (M ^ 2 * r ^ (finrank ℝ E + 4)) * μ (ball 0 1) := by
  rcases lt_or_ge r 0 with hneg | hr
  · simp [closedBall_eq_empty.mpr hneg]
  calc
    _ ≤ ∫⁻ _ in closedBall c r, ENNReal.ofReal ((|M| * r ^ 2) ^ 2) ∂μ := by
      apply setLIntegral_mono' measurableSet_closedBall
      intro x hx
      have hxr : ‖x - c‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hx
      have h := (hg x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg _))
      have hr' := pow_le_pow_left₀ (norm_nonneg _) hxr 2
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        (h.trans (mul_le_mul_of_nonneg_left hr' (abs_nonneg _))) 2)
    _ = _ := by
      rw [setLIntegral_const, μ.addHaar_closedBall c hr, ← mul_assoc,
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 2
      rw [pow_add, mul_pow, sq_abs]
      ring

/-- The shell between the open ball of radius `r > 0` and the concentric closed ball of radius
`s ≥ r` has real measure `(sⁿ - rⁿ)` times the real measure of the unit ball, where `n` is the
dimension. -/
theorem addHaar_real_closedBall_sdiff_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    mu.real (closedBall x s \ ball x r) =
      (s ^ finrank ℝ E - r ^ finrank ℝ E) * mu.real (ball 0 1) := by
  rw [measureReal_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall hrs))
    measurableSet_ball measure_closedBall_lt_top.ne, mu.addHaar_real_closedBall x (hr.le.trans hrs),
    mu.addHaar_real_ball_of_pos x hr, sub_mul]

/-- The open annulus between the closed ball of radius `r ≥ 0` and the concentric open ball of
radius `s ≥ r` has real measure `(sⁿ - rⁿ)` times the real measure of the unit ball, where `n` is
the dimension. -/
theorem addHaar_real_ball_sdiff_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    mu.real (ball x s \ closedBall x r) =
      (s ^ finrank ℝ E - r ^ finrank ℝ E) * mu.real (ball 0 1) := by
  rcases hrs.eq_or_lt with rfl | hrs
  · rw [Set.sdiff_eq_empty.2 ball_subset_closedBall, measureReal_empty, sub_self, zero_mul]
  rw [measureReal_sdiff (closedBall_subset_ball hrs) measurableSet_closedBall
    measure_ball_lt_top.ne, mu.addHaar_real_ball_of_pos x (hr.trans_lt hrs),
    mu.addHaar_real_closedBall x hr, sub_mul]

/-- The part of the ball `ball y s` outside the ball `ball z s` of the same radius `s > 0` has
measure at most `((s + dist y z)ⁿ - sⁿ)` times the measure of the unit ball, the measure of the
shell between the spheres of radii `s` and `s + dist y z` about `z`. Here `n` is the dimension. -/
theorem addHaar_real_ball_sdiff_ball_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (y z : E) {s : ℝ} (hs : 0 < s) :
    mu.real (ball y s \ ball z s) ≤
      ((s + dist y z) ^ finrank ℝ E - s ^ finrank ℝ E) * mu.real (ball 0 1) := by
  have hsub : ball y s \ ball z s ⊆ ball z (s + dist y z) \ ball z s := by
    refine Set.sdiff_subset_sdiff_left fun x hx ↦ ?_
    rw [mem_ball] at hx ⊢
    linarith [dist_triangle x y z]
  have hss : ball z s ⊆ ball z (s + dist y z) :=
    ball_subset_ball (by linarith [dist_nonneg (x := y) (y := z)])
  calc mu.real (ball y s \ ball z s) ≤ mu.real (ball z (s + dist y z) \ ball z s) :=
        measureReal_mono hsub (measure_ne_top_of_subset Set.sdiff_subset measure_ball_lt_top.ne)
    _ = _ := by
        rw [measureReal_sdiff hss measurableSet_ball measure_ball_lt_top.ne,
          mu.addHaar_real_ball_of_pos z (by positivity), mu.addHaar_real_ball_of_pos z hs]
        ring

open scoped Pointwise in
/-- The measure of `y + r • S`, relative to that of a closed ball of radius `r > 0`, is the measure
of `S` relative to that of the closed unit ball. -/
theorem addHaar_image_add_smul_div_addHaar_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x y : E) {r : ℝ} (hr : 0 < r) (S : Set E) :
    mu ((fun w => y + r • w) '' S) / mu (closedBall x r) = mu S / mu (closedBall 0 1) := by
  have himage : (fun w => y + r • w) '' S = y +ᵥ r • S := by
    rw [← Set.image_smul, ← Set.image_vadd, Set.image_image]
    rfl
  rw [himage, measure_vadd, addHaar_smul, addHaar_closedBall' mu x hr.le,
    abs_of_pos (pow_pos hr _)]
  exact ENNReal.mul_div_mul_left _ _ (by simpa using pow_pos hr _) ENNReal.ofReal_ne_top

/-- A homothety of nonzero ratio `r` pushes an additive Haar measure to its multiple by
`|r ^ n|⁻¹`, where `n` is the dimension. -/
theorem map_addHaar_homothety
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (x : E) {r : ℝ} (hr : r ≠ 0) :
    mu.map (AffineMap.homothety x r) = ENNReal.ofReal |(r ^ finrank ℝ E)⁻¹| • mu := by
  have hfun : ⇑(AffineMap.homothety x r) = (x - r • x + ·) ∘ (r • ·) := by
    ext y
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, Function.comp_apply, smul_sub]
    abel
  rw [hfun, ← Measure.map_map (measurable_const_add _) (measurable_const_smul _),
    map_addHaar_smul mu hr, Measure.map_smul _ (measurable_const_add _).aemeasurable,
    map_add_left_eq_self]

/-- **Image of an additive Haar measure under an invertible affine map.** The image of `μ` under
`x ↦ c + A x` is `μ` scaled by the reciprocal absolute determinant `|det A|⁻¹`. -/
theorem map_affine_addHaar_eq_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (A : E ≃L[ℝ] E) (c : E) :
    μ.map (fun x => c + A x) =
      ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| • μ := by
  have hdet : LinearMap.det (A : E →ₗ[ℝ] E) ≠ 0 := ((A : E ≃ₗ[ℝ] E).isUnit_det').ne_zero
  have hmapA : μ.map A = ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| • μ :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
  calc
    μ.map (fun x ↦ c + A x) = (μ.map A).map (fun y : E ↦ c + y) :=
      (Measure.map_map (by fun_prop) (by fun_prop)).symm
    _ = (ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| • μ).map (fun y : E ↦ c + y) := by
      rw [hmapA]
    _ = ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| • μ := by
      rw [Measure.map_smul _ ((by fun_prop : Measurable fun y : E ↦ c + y).aemeasurable),
        map_add_left_eq_self]

end MeasureTheory.Measure

namespace ContinuousAffineMap

/-- A continuous affine self-map of a finite-dimensional real space preserves an additive Haar
measure if and only if its linear part has determinant of absolute value `1`. -/
theorem measurePreserving_iff_abs_det_eq_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (T : E →ᴬ[ℝ] E) :
    MeasurePreserving T μ μ ↔ |T.contLinear.det| = 1 := by
  have hT0 : (T : E → E) = (fun y ↦ y + T 0) ∘ T.contLinear := T.decomp
  rcases eq_or_ne T.contLinear.det 0 with hdet | hdet
  · -- A singular linear part maps the whole space into a null set, which `T` cannot preserve.
    have hdet' : LinearMap.det (T.contLinear : E →ₗ[ℝ] E) = 0 := hdet
    have h0 : μ (Set.range T) = 0 := by
      rw [← Set.image_univ, hT0, Set.image_comp, Set.image_add_right, measure_preimage_add_right,
        Measure.addHaar_image_continuousLinearMap, hdet']
      simp
    simp only [hdet, abs_zero, zero_ne_one, iff_false]
    intro hmp
    have h := hmp.measure_preimage (NullMeasurableSet.of_null h0)
    rw [Set.preimage_range, h0, Measure.measure_univ_eq_zero] at h
    exact NeZero.ne μ h
  -- Otherwise `T` pushes `μ` forward to `|det|⁻¹ • μ`.
  have hmap : μ.map T = ENNReal.ofReal |T.contLinear.det|⁻¹ • μ := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
    rw [ContinuousLinearMap.coe_coe, abs_inv] at h
    rw [hT0, ← Measure.map_map (measurable_add_const _) T.contLinear.continuous.measurable, h,
      Measure.map_smul, map_add_right_eq_self]
    exact (measurable_add_const _).aemeasurable
  refine ⟨fun hmp ↦ ?_, fun habs ↦ ⟨T.continuous.measurable, by simp [hmap, habs]⟩⟩
  -- Compare the measures of the unit ball, which is positive and finite.
  have h := congrArg (fun ν : Measure E ↦ ν (ball 0 1)) (hmap.symm.trans hmp.map_eq)
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h
  rwa [ENNReal.mul_eq_right (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne,
    ENNReal.ofReal_eq_one, inv_eq_one] at h

end ContinuousAffineMap

namespace ContinuousLinearEquiv

/-- A continuous linear equivalence `e` carries the pushforward `μ.map e.symm` back to `μ`, so it
transports integrals for `μ.map e.symm` to integrals for `μ` without a Jacobian. -/
theorem measurePreserving_map_symm {R E F : Type*} [Semiring R] [TopologicalSpace E]
    [AddCommMonoid E] [Module R E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F]
    [AddCommMonoid F] [Module R F] [MeasurableSpace F] [BorelSpace F] (e : E ≃L[R] F)
    (μ : Measure F) : MeasurePreserving e (μ.map e.symm) μ := by
  simpa using e.symm.toHomeomorph.toMeasurableEquiv.measurePreserving_symm μ

/-- A continuous linear automorphism `e` of a finite-dimensional real normed space that maps `s`
into `t` is quasi measure preserving between the restrictions of an additive Haar measure to `s`
and to `t`. In particular almost-everywhere statements on `t` pull back along `e` to `e ⁻¹' t`. -/
theorem quasiMeasurePreserving_restrict
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (e : E ≃L[ℝ] E) (μ : Measure E) [μ.IsAddHaarMeasure]
    {s t : Set E} (hst : Set.MapsTo e s t) :
    QuasiMeasurePreserving e (μ.restrict s) (μ.restrict t) :=
  (Measure.ContinuousLinearMap.quasiMeasurePreserving μ (e : E →L[ℝ] E)
    (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero).restrict hst

end ContinuousLinearEquiv

namespace LinearIsometryEquiv

/-- Every linear isometry self-equivalence of a finite-dimensional real normed space preserves
every additive Haar measure on that space. -/
theorem measurePreserving_addHaar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (f : E ≃ₗᵢ[ℝ] E) (μ : Measure E) [μ.IsAddHaarMeasure] :
    MeasurePreserving f μ μ := by
  have hle : ∀ g : E ≃ₗᵢ[ℝ] E, |g.toContinuousLinearMap.det| ≤ 1 := fun g ↦ by
    have hnorm : ‖g.toContinuousLinearMap‖ ≤ 1 :=
      g.toContinuousLinearMap.opNorm_le_bound zero_le_one fun x ↦ by simp
    rw [← Real.norm_eq_abs]
    exact g.toContinuousLinearMap.norm_det_le_opNorm_pow.trans
      (by simpa using pow_le_pow_left₀ (norm_nonneg _) hnorm _)
  have hmul : |f.toContinuousLinearMap.det| * |f.symm.toContinuousLinearMap.det| = 1 := by
    rw [← abs_mul, ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp,
      show (f.toContinuousLinearMap : E →ₗ[ℝ] E) ∘ₗ (f.symm.toContinuousLinearMap : E →ₗ[ℝ] E) =
        LinearMap.id from LinearMap.ext fun x ↦ f.apply_symm_apply x,
      LinearMap.det_id, abs_one]
  have habs : |f.toContinuousLinearMap.det| = 1 := le_antisymm (hle f) (by
    nlinarith [abs_nonneg f.toContinuousLinearMap.det,
      abs_nonneg f.symm.toContinuousLinearMap.det, hle f.symm])
  simpa using (ContinuousAffineMap.measurePreserving_iff_abs_det_eq_one μ
    f.toContinuousLinearMap.toContinuousAffineMap).2 (by simpa using habs)

/-- Every linear isometry self-equivalence of a finite-dimensional real normed space pushes every
additive Haar measure forward to itself. -/
theorem map_addHaar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (f : E ≃ₗᵢ[ℝ] E) (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ.map f = μ :=
  (f.measurePreserving_addHaar μ).map_eq

end LinearIsometryEquiv

namespace AffineIsometryEquiv

/-- Every affine isometry self-equivalence of a finite-dimensional real normed space preserves
every additive Haar measure on that space. -/
theorem measurePreserving_addHaar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (f : E ≃ᵃⁱ[ℝ] E) (μ : Measure E) [μ.IsAddHaarMeasure] :
    MeasurePreserving f μ μ := by
  have hf : ⇑f = fun x ↦ f.linearIsometryEquiv x + f 0 := funext fun x ↦ by
    simpa using f.map_vadd 0 x
  rw [hf]
  exact (measurePreserving_add_right μ (f 0)).comp
    (f.linearIsometryEquiv.measurePreserving_addHaar μ)

section Image

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- An affine isometry self-equivalence of a finite-dimensional real normed space preserves the
additive Haar measure of the image of every set, measurable or not. -/
@[simp]
theorem addHaar_image (f : E ≃ᵃⁱ[ℝ] E) (μ : Measure E) [μ.IsAddHaarMeasure] (s : Set E) :
    μ (f '' s) = μ s := by
  rw [← (f.measurePreserving_addHaar μ).measure_preimage_emb f.toHomeomorph.measurableEmbedding,
    Set.preimage_image_eq _ f.injective]

open scoped Pointwise in
/-- An affine isometry self-equivalence of a finite-dimensional real normed space preserves the
additive Haar measure of every outer parallel set `s + closedBall 0 r`. -/
@[simp]
theorem addHaar_image_add_closedBall_zero (f : E ≃ᵃⁱ[ℝ] E) (μ : Measure E) [μ.IsAddHaarMeasure]
    (s : Set E) (r : ℝ) : μ (f '' s + closedBall 0 r) = μ (s + closedBall 0 r) := by
  rw [← f.image_add_closedBall_zero, f.addHaar_image]

open scoped Pointwise in
/-- An affine isometry self-equivalence of a finite-dimensional real normed space preserves the
real additive Haar measure of every outer parallel set `s + closedBall 0 r`. -/
@[simp]
theorem addHaar_real_image_add_closedBall_zero (f : E ≃ᵃⁱ[ℝ] E) (μ : Measure E)
    [μ.IsAddHaarMeasure] (s : Set E) (r : ℝ) :
    μ.real (f '' s + closedBall 0 r) = μ.real (s + closedBall 0 r) := by
  rw [measureReal_def, measureReal_def, f.addHaar_image_add_closedBall_zero]

end Image

end AffineIsometryEquiv

namespace MeasureTheory.Measure

section Fubini

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] (ν : Measure F) [IsAddHaarMeasure ν]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]

variable {ν} in
/-- Fubini for a null set in a split space: for `e : F ≃L[ℝ] H × G`, if a set `S` is null for an
additive Haar measure `ν` of `F`, then almost every slice `{y | (t, y) ∈ e S}` of its image is
null for an additive Haar measure `μG` of `G`, for almost every `t` for an additive Haar measure
`μH` of `H`. No measurability of `S` is needed. -/
theorem ae_prodMk_preimage_image_eq_zero_of_addHaar_eq_zero (μH : Measure H)
    [IsAddHaarMeasure μH] (μG : Measure G) [IsAddHaarMeasure μG] (e : F ≃L[ℝ] H × G) {S : Set F}
    (h : ν S = 0) : ∀ᵐ t ∂μH, μG (Prod.mk t ⁻¹' (e '' S)) = 0 := by
  have : FiniteDimensional ℝ F := e.symm.toLinearEquiv.finiteDimensional
  have hprod : (μH.prod μG) (e '' S) = 0 := by
    rw [e.image_eq_preimage_symm]
    exact (e.symm.toContinuousAddEquiv.quasiMeasurePreserving_addHaar (μH.prod μG)
      ν).preimage_null h
  simpa only [Filter.EventuallyEq, Pi.zero_apply] using measure_ae_null_of_prod_null hprod

/-- Fubini for a null-measurable set in a split space: for `e : F ≃L[ℝ] H × G`, a set `S`,
null-measurable for an additive Haar measure `ν` of `F`, is `ν`-null if and only if almost every
slice `{y | (t, y) ∈ e S}` of its image is null for an additive Haar measure `μG` of `G`, for
almost every `t` for an additive Haar measure `μH` of `H`. The forward implication,
`MeasureTheory.Measure.ae_prodMk_preimage_image_eq_zero_of_addHaar_eq_zero`, holds for every
set. -/
theorem addHaar_eq_zero_iff_ae_prodMk_preimage_image_eq_zero (μH : Measure H)
    [IsAddHaarMeasure μH] (μG : Measure G) [IsAddHaarMeasure μG] (e : F ≃L[ℝ] H × G) {S : Set F}
    (hS : NullMeasurableSet S ν) :
    ν S = 0 ↔ ∀ᵐ t ∂μH, μG (Prod.mk t ⁻¹' (e '' S)) = 0 := by
  refine ⟨ae_prodMk_preimage_image_eq_zero_of_addHaar_eq_zero μH μG e, fun h ↦ ?_⟩
  -- A null-measurable set contains a measurable set `T` a.e. equal to it. The slices of `e '' T`
  -- lie in those of `e '' S`, so the measurable set `e '' T` is null for the product measure, and
  -- `e` pulls null sets of the product measure back to null sets of `ν`.
  obtain ⟨T, hTS, hT, hTS'⟩ := hS.exists_measurable_subset_ae_eq
  have hm : MeasurableSet (e '' T) := e.toHomeomorph.measurableEmbedding.measurableSet_image.2 hT
  have hprod : (μH.prod μG) (e '' T) = 0 := by
    rw [measure_prod_null hm]
    filter_upwards [h] with t ht
    exact measure_mono_null (Set.preimage_mono (Set.image_mono hTS)) ht
  have := (e.toContinuousAddEquiv.quasiMeasurePreserving_addHaar ν (μH.prod μG)).preimage_null hprod
  rwa [ContinuousLinearEquiv.toContinuousAddEquiv_coe, Set.preimage_image_eq _ e.injective,
    measure_congr hTS'] at this

end Fubini

/-- In a normed vector space over a complete nontrivially normed field `𝕜`, a compact set of
nonzero measure for a left-invariant measure finite on compact sets forces the space to be
finite-dimensional over `𝕜`. -/
theorem finiteDimensional_of_isCompact_measure_ne_zero
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableAdd E] (μ : Measure E) [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (𝕜 : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedSpace 𝕜 E]
    {K : Set E} (hK : IsCompact K) (hμ : μ K ≠ 0) :
    FiniteDimensional 𝕜 E :=
  have := hK.locallyCompactSpace_of_measure_ne_zero_of_addGroup hμ
  .of_locallyCompactSpace 𝕜

end MeasureTheory.Measure

namespace MeasureTheory

/-- Change of variables for an invertible real linear map on a finite-dimensional real normed space
with an additive Haar measure `μ`. -/
theorem lintegral_comp_linearMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E →ₗ[ℝ] E} (hf : LinearMap.det f ≠ 0) (g : E → ENNReal) :
    ∫⁻ x, g (f x) ∂μ = ENNReal.ofReal |(LinearMap.det f)⁻¹| * ∫⁻ x, g x ∂μ := by
  have h_emb : MeasurableEmbedding f :=
    (f.equivOfDetNeZero hf).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  rw [← h_emb.lintegral_map g, Measure.map_linearMap_addHaar_eq_smul_addHaar μ hf,
    lintegral_smul_measure, smul_eq_mul]

end MeasureTheory

namespace TauCeti

/-- **Integrals at scale `s`.** A function on a finite-dimensional real space with an additive
Haar measure, bounded by `K s ^ μ` on the closed ball of radius `s r` about the origin and
vanishing off it, has `∫ ‖f‖ ≤ K rᵈ |B(0, 1)| s ^ (μ + d)` with `d` the dimension: the ball has
measure `(s r)ᵈ |B(0, 1)|`. -/
theorem integral_norm_le_mul_rpow_add_of_eq_zero_off_closedBall {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
    [BorelSpace X] {mu : Measure X} [mu.IsAddHaarMeasure] [SeminormedAddCommGroup E] {f : X → E}
    {s r K μ : ℝ} (hs : 0 < s) (hr : 0 ≤ r) (hfK : ∀ ξ ∈ closedBall 0 (s * r), ‖f ξ‖ ≤ K * s ^ μ)
    (hf0 : ∀ ξ ∉ closedBall 0 (s * r), f ξ = 0) :
    ∫ ξ, ‖f ξ‖ ∂mu ≤ K * r ^ finrank ℝ X * mu.real (ball 0 1) * s ^ (μ + finrank ℝ X) := by
  refine (integral_norm_le_of_forall_compl_eq_zero measure_closedBall_lt_top hfK hf0).trans_eq ?_
  rw [Measure.addHaar_real_closedBall _ _ (by positivity), Real.rpow_add hs, Real.rpow_natCast,
    mul_pow]
  ring

open scoped ENNReal in
/-- The superlevel sets `{y | t ≤ ρ ‖y‖}` of a radially decreasing weight are closed under passing
to vectors of smaller norm. -/
theorem mem_superlevel_of_norm_le {E : Type*} [SeminormedAddGroup E] {ρ : ℝ → ℝ≥0∞}
    (hρ : AntitoneOn ρ (Set.Ici 0)) (t : ℝ) :
    ∀ y ∈ {y : E | ENNReal.ofReal t ≤ ρ ‖y‖}, ∀ z, ‖z‖ ≤ ‖y‖ →
      z ∈ {y : E | ENNReal.ofReal t ≤ ρ ‖y‖} := fun y hy z hzy =>
  le_trans hy (hρ (Set.mem_Ici.2 (norm_nonneg z)) (Set.mem_Ici.2 (norm_nonneg y)) hzy)

open scoped ENNReal in
/-- For an additive Haar measure, a set of finite measure that is closed under passing to vectors
of smaller norm has bounded norms: otherwise it is the whole space. -/
theorem bddAbove_norm_image_of_measure_ne_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {A : Set E} (hA : ∀ y ∈ A, ∀ z, ‖z‖ ≤ ‖y‖ → z ∈ A) (hμA : μ A ≠ ∞) :
    BddAbove (norm '' A) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨0, Set.forall_mem_image.2 fun y _ => by simp [Subsingleton.elim y 0]⟩
  by_contra hnb
  -- An unbounded such set is the whole space, which has infinite measure.
  have huniv : A = Set.univ := Set.eq_univ_of_forall fun z => by
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := not_bddAbove_iff.1 hnb ‖z‖
    exact hA y hy z hlt.le
  exact hμA (by rw [huniv, measure_univ_of_isAddLeftInvariant])

open scoped ENNReal in
/-- For an additive Haar measure, a set that is closed under passing to vectors of smaller norm is
almost everywhere equal to the largest open ball about `0` that it contains. The radius of that ball
lies in `[0, ∞]`. -/
theorem ae_eq_eball_sSup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {A : Set E} (hA : ∀ y ∈ A, ∀ z, ‖z‖ ≤ ‖y‖ → z ∈ A) :
    A =ᵐ[μ] eball (0 : E) (sSup {s : ℝ≥0∞ | eball (0 : E) s ⊆ A}) := by
  set r : ℝ≥0∞ := sSup {s : ℝ≥0∞ | eball (0 : E) s ⊆ A}
  have hsub : eball 0 r ⊆ A := fun y hy => by
    obtain ⟨s, hs, hys⟩ := lt_sSup_iff.1 (mem_eball.1 hy)
    exact hs (mem_eball.2 hys)
  have hle (y : E) (hy : y ∈ A) : edist y 0 ≤ r := le_sSup fun z hz => hA y hy z (by
    simpa only [mem_eball, edist_zero_right, eNorm_le_iff_norm_le] using (mem_eball.1 hz).le)
  -- The difference lies in the sphere of radius `r`, which is null unless `E` is trivial.
  refine ae_eq_set.2 ⟨?_, by rw [Set.sdiff_eq_empty.2 hsub, measure_empty]⟩
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hempty : A \ eball 0 r = ∅ := by
      refine Set.sdiff_eq_empty.2 fun y hy => ?_
      have htop : r = ∞ := top_le_iff.1 (le_sSup fun z _ => Subsingleton.elim y z ▸ hy)
      rw [htop, eball_top]
      exact Set.mem_univ y
    rw [hempty, measure_empty]
  · refine measure_mono_null (fun y hy => ?_) (Measure.addHaar_sphere μ 0 r.toReal)
    have hyr : edist y 0 = r := (hle y hy.1).antisymm (not_lt.1 hy.2)
    rw [mem_sphere, dist_edist, hyr]

/-- For an additive Haar measure, a set that is closed under passing to vectors of smaller norm
and has bounded norms is almost everywhere equal to an open ball about `0`. -/
theorem exists_ae_eq_ball_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {A : Set E} (hA : ∀ y ∈ A, ∀ z, ‖z‖ ≤ ‖y‖ → z ∈ A)
    (hAb : BddAbove (norm '' A)) : ∃ r : ℝ, A =ᵐ[μ] ball (0 : E) r := by
  obtain ⟨C, hC⟩ := hAb
  have hAC : A ⊆ ball 0 (C + 1) := fun y hy =>
    mem_ball_zero_iff.2 ((hC (Set.mem_image_of_mem _ hy)).trans_lt (lt_add_one C))
  -- Intersecting the largest open ball about `0` inside `A` with `B(0, C + 1)` makes its radius
  -- finite.
  set R := sSup {s | eball (0 : E) s ⊆ A}
  have hfin : min R (ENNReal.ofReal (C + 1)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  have hball : eball (0 : E) R ∩ ball 0 (C + 1) =
      ball 0 (min R (ENNReal.ofReal (C + 1))).toReal := by
    rw [← eball_ofReal, ← eball_ofReal, ENNReal.ofReal_toReal hfin]
    ext y
    simp only [Set.mem_inter_iff, mem_eball, lt_min_iff]
  have h : A ∩ ball 0 (C + 1) =ᵐ[μ] eball (0 : E) R ∩ ball 0 (C + 1) :=
    ae_eq_set_inter (ae_eq_eball_sSup hA) .rfl
  rw [Set.inter_eq_left.2 hAC, hball] at h
  exact ⟨_, h⟩

section Rescale

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Integrals of functions of the rescaled coordinate `Ψ y = t⁻¹ • L (y - x)` are integrals over
the target scaled by `c |t| ^ n`, when `L` carries the measure `μ` to `c` times a Haar measure `ν`
of the target (here `n` is the dimension of the target). The integrand may take values in any
real normed space. -/
theorem integral_comp_rescale_eq [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F] {μ : Measure E} {ν : Measure F} [ν.IsAddHaarMeasure]
    {c : NNReal} {t : ℝ} (L : E ≃L[ℝ] F) (hmap : Measure.map L μ = c • ν) (x : E) {Ψ : E → F}
    (hΨ : Ψ = fun y ↦ t⁻¹ • L (y - x)) (k : F → G) :
    ∫ y, k (Ψ y) ∂μ = ((c : ℝ) * |t| ^ finrank ℝ F) • ∫ z, k z ∂ν := by
  subst hΨ
  have h := integral_map_equiv L.toHomeomorph.toMeasurableEquiv (μ := μ)
    fun z ↦ k (t⁻¹ • (z - L x))
  simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph] at h
  calc ∫ y, k (t⁻¹ • L (y - x)) ∂μ
      = ∫ z, k (t⁻¹ • (z - L x)) ∂Measure.map L μ := by simp only [h, map_sub]
    _ = (c : ℝ) • ∫ z, k (t⁻¹ • z) ∂ν := by
        rw [hmap, integral_smul_nnreal_measure,
          integral_sub_right_eq_self (fun z ↦ k (t⁻¹ • z)), NNReal.smul_def]
    _ = ((c : ℝ) * |t| ^ finrank ℝ F) • ∫ z, k z ∂ν := by
        rw [Measure.integral_comp_inv_smul, smul_smul, abs_pow]

/-- The unscaled case `t = 1` of `integral_comp_rescale_eq`: integrals of functions of the
coordinate `L (y - x)` are integrals over the target scaled by `c`, when `L` carries the measure
`μ` to `c` times a Haar measure `ν` of the target. -/
theorem integral_comp_apply_sub_eq [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F] {μ : Measure E} {ν : Measure F} [ν.IsAddHaarMeasure]
    {c : NNReal} (L : E ≃L[ℝ] F) (hmap : Measure.map L μ = c • ν) (x : E) (k : F → G) :
    ∫ y, k (L (y - x)) ∂μ = (c : ℝ) • ∫ z, k z ∂ν := by
  simpa using integral_comp_rescale_eq (t := 1) L hmap x rfl k

open scoped Pointwise in
/-- Rescaling a set `s` of positive finite measure by the inverse of the `n`-th root of its
measure, where `n ≠ 0` is the dimension, gives a set of measure one. -/
theorem addHaar_inv_measureReal_rpow_smul_eq_one [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {s : Set E} (hn : finrank ℝ E ≠ 0)
    (hs : 0 < μ.real s) :
    μ ((μ.real s ^ (finrank ℝ E : ℝ)⁻¹)⁻¹ • s) = 1 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hn)
  rw [addHaar_smul_of_nonneg _ (inv_nonneg.2 (Real.rpow_nonneg hs.le _)),
    ← ofReal_measureReal (ENNReal.toReal_pos_iff.1 hs).2.ne, ← ENNReal.ofReal_mul (by positivity),
    inv_pow, Real.rpow_inv_natCast_pow hs.le hn, inv_mul_cancel₀ hs.ne', ENNReal.ofReal_one]

end Rescale

end TauCeti

end
