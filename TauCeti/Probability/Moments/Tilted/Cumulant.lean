/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Moments.Tilted

/-!
# Third and fourth cumulants as derivatives of the cumulant-generating function

Let `K = cgf X μ` and let `t` lie in the interior of the exponential-integrability domain of `X`.
Mathlib identifies the first derivative `deriv K t` with the mean and the second derivative
`iteratedDeriv 2 K t` with the variance of `X` under the tilted
measure `μ.tilted (t * X ·)` (`ProbabilityTheory.integral_tilted_mul_self`,
`ProbabilityTheory.variance_tilted_mul`). This file computes the next two derivatives: with `Y`
the statistic `X` centred at its tilted mean and `v` its tilted variance,

* `iteratedDeriv 3 K t = E[Y³]`, the third central moment of the tilt;
* `iteratedDeriv 4 K t = E[Y⁴] - 3 v²`, its fourth central moment minus three times the squared
  variance.

These are the third and fourth cumulants of the tilted law. At `t = 0` the tilt of a probability
measure is the measure itself, so the third and fourth derivatives of `K` at `0` are the third and
fourth cumulants of `X`.
In the theory of exponential dispersion models these identities turn a differential equation for
the cumulant-generating function into equations between moments, as in the exclusion of the power
variance functions `V(μ) = μ^p` with `0 < p < 1`.

The computation differentiates the raw moments of the tilt: the moment of order `n` has derivative
`m (n + 1) - m n * m 1` in the tilting parameter (`TauCeti.hasDerivAt_integral_pow_tilted_mul`).

## Main results

* `TauCeti.hasDerivAt_integral_pow_tilted_mul`: the derivative of the raw tilted moments in the
  tilting parameter.
* `TauCeti.iteratedDeriv_three_cgf`, `TauCeti.iteratedDeriv_four_cgf`: the third and fourth
  derivatives of the cumulant-generating function in terms of the central moments of the tilt.
* `TauCeti.iteratedDeriv_three_cgf_zero`, `TauCeti.iteratedDeriv_four_cgf_zero`: the same at the
  origin, for a probability measure, in terms of the central moments of `X` itself.

## References

* P. K. Dunn and G. K. Smyth, *Series evaluation of Tweedie exponential dispersion model
  densities*, Statistics and Computing 15 (2005), 267–280, §2 (cumulants as derivatives of the
  cumulant function).
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped Topology

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {t : ℝ}

/-- A raw moment of the tilt `μ.tilted (u * X ·)` as a ratio of integrals against `μ`. -/
private lemma integral_pow_tilted_mul_eq_div (u : ℝ) (n : ℕ) :
    ∫ ω, X ω ^ n ∂(μ.tilted (u * X ·)) = μ[fun ω ↦ X ω ^ n * exp (u * X ω)] / mgf X μ u := by
  simp_rw [integral_tilted_mul_eq_mgf, smul_eq_mul, ← integral_div]
  congr with ω
  ring

/-- **Derivative of the moments of an exponential tilt.** On the interior of the
exponential-integrability domain, the moment of order `n` of `X` under `μ.tilted (u * X ·)` has
derivative `m (n + 1) - m n * m 1` in the parameter `u`, where `m k` denotes the moment of
order `k` of the tilt at `t`. -/
theorem hasDerivAt_integral_pow_tilted_mul (ht : t ∈ interior (integrableExpSet X μ)) (n : ℕ) :
    HasDerivAt (fun u ↦ ∫ ω, X ω ^ n ∂(μ.tilted (u * X ·)))
      ((∫ ω, X ω ^ (n + 1) ∂(μ.tilted (t * X ·))) -
        (∫ ω, X ω ^ n ∂(μ.tilted (t * X ·))) * ∫ ω, X ω ∂(μ.tilted (t * X ·))) t := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simpa using hasDerivAt_const t (0 : ℝ)
  have hM : mgf X μ t ≠ 0 :=
    (mgf_pos' (NeZero.ne μ) (interior_subset (s := integrableExpSet X μ) ht)).ne'
  simp_rw [integral_pow_tilted_mul_eq_div]
  have h1 := integral_pow_tilted_mul_eq_div (μ := μ) (X := X) t 1
  simp only [pow_one] at h1
  rw [h1]
  convert (hasDerivAt_integral_pow_mul_exp_real ht n).div (hasDerivAt_mgf ht) hM using 1
  field_simp

/-- The `n`-th raw moment of the tilt `μ.tilted (u * X ·)`, as a function of `u`. -/
private noncomputable def tiltedMoment (X : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (u : ℝ) : ℝ :=
  ∫ ω, X ω ^ n ∂(μ.tilted (u * X ·))

/-- `TauCeti.hasDerivAt_integral_pow_tilted_mul` in terms of `tiltedMoment`. -/
private lemma hasDerivAt_tiltedMoment (ht : t ∈ interior (integrableExpSet X μ)) (n : ℕ) :
    HasDerivAt (tiltedMoment X μ n)
      (tiltedMoment X μ (n + 1) t - tiltedMoment X μ n t * tiltedMoment X μ 1 t) t := by
  refine (hasDerivAt_integral_pow_tilted_mul ht n).congr_deriv ?_
  simp [tiltedMoment]

/-- The first derivative of the cumulant-generating function is the first tilted moment. -/
private lemma deriv_cgf_eq_tiltedMoment (ht : t ∈ interior (integrableExpSet X μ)) :
    deriv (cgf X μ) t = tiltedMoment X μ 1 t := by
  simp [tiltedMoment, integral_tilted_mul_self ht]

/-- The second derivative of the cumulant-generating function in terms of tilted moments. -/
private lemma iteratedDeriv_two_cgf_eq_tiltedMoment (ht : t ∈ interior (integrableExpSet X μ)) :
    iteratedDeriv 2 (cgf X μ) t = tiltedMoment X μ 2 t - tiltedMoment X μ 1 t ^ 2 := by
  rw [iteratedDeriv_two_cgf ht, deriv_cgf_eq_tiltedMoment ht]
  simp only [tiltedMoment, integral_pow_tilted_mul_eq_div]

/-- The third derivative of the cumulant-generating function in terms of tilted moments. -/
private lemma iteratedDeriv_three_cgf_eq_tiltedMoment
    (ht : t ∈ interior (integrableExpSet X μ)) :
    iteratedDeriv 3 (cgf X μ) t = tiltedMoment X μ 3 t -
      3 * tiltedMoment X μ 1 t * tiltedMoment X μ 2 t + 2 * tiltedMoment X μ 1 t ^ 3 := by
  have h2 : iteratedDeriv 2 (cgf X μ) =ᶠ[𝓝 t]
      fun u ↦ tiltedMoment X μ 2 u - tiltedMoment X μ 1 u ^ 2 := by
    filter_upwards [isOpen_interior.mem_nhds ht] with u hu
    exact iteratedDeriv_two_cgf_eq_tiltedMoment hu
  rw [iteratedDeriv_succ, h2.deriv_eq]
  refine ((hasDerivAt_tiltedMoment ht 2).sub ((hasDerivAt_tiltedMoment ht 1).pow 2)).deriv.trans ?_
  push_cast
  ring

/-- The fourth derivative of the cumulant-generating function in terms of tilted moments. -/
private lemma iteratedDeriv_four_cgf_eq_tiltedMoment
    (ht : t ∈ interior (integrableExpSet X μ)) :
    iteratedDeriv 4 (cgf X μ) t = tiltedMoment X μ 4 t -
      4 * tiltedMoment X μ 1 t * tiltedMoment X μ 3 t - 3 * tiltedMoment X μ 2 t ^ 2 +
      12 * tiltedMoment X μ 1 t ^ 2 * tiltedMoment X μ 2 t - 6 * tiltedMoment X μ 1 t ^ 4 := by
  have h3 : iteratedDeriv 3 (cgf X μ) =ᶠ[𝓝 t]
      fun u ↦ tiltedMoment X μ 3 u - 3 * tiltedMoment X μ 1 u * tiltedMoment X μ 2 u +
        2 * tiltedMoment X μ 1 u ^ 3 := by
    filter_upwards [isOpen_interior.mem_nhds ht] with u hu
    exact iteratedDeriv_three_cgf_eq_tiltedMoment hu
  have d1 := hasDerivAt_tiltedMoment ht 1
  have d2 := hasDerivAt_tiltedMoment ht 2
  have d3 := hasDerivAt_tiltedMoment ht 3
  rw [iteratedDeriv_succ, h3.deriv_eq]
  refine (((d3.sub ((d1.const_mul 3).mul d2)).add ((d1.pow 3).const_mul 2)).deriv).trans ?_
  push_cast
  ring

/-- Expand a centred moment of a tilt into its raw moments. -/
private lemma integral_sub_pow_tilted_mul (ht : t ∈ interior (integrableExpSet X μ)) (c : ℝ)
    (n : ℕ) :
    ∫ ω, (X ω - c) ^ n ∂(μ.tilted (t * X ·)) =
      ∑ k ∈ range (n + 1), tiltedMoment X μ k t * (-c) ^ (n - k) * (n.choose k : ℝ) := by
  have hint (k : ℕ) : Integrable (fun ω ↦ X ω ^ k) (μ.tilted (t * X ·)) := by
    rw [integrable_tilted_iff (interior_subset (s := integrableExpSet X μ) ht)]
    simpa only [smul_eq_mul, mul_comm] using
      integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht k
  simp_rw [sub_eq_add_neg, add_pow]
  rw [integral_finsetSum _ fun k _ ↦ ((hint k).mul_const _).mul_const _]
  simp_rw [integral_mul_const, tiltedMoment]

/-- The raw moment of order zero of a nonzero tilt is one. -/
private lemma tiltedMoment_zero [NeZero μ] (ht : t ∈ interior (integrableExpSet X μ)) :
    tiltedMoment X μ 0 t = 1 := by
  have := isProbabilityMeasure_tilted (interior_subset (s := integrableExpSet X μ) ht)
  simp [tiltedMoment]

/-- **The third cumulant as a derivative.** On the interior of the exponential-integrability
domain, the third derivative of the cumulant-generating function of `X` is the third central
moment of `X` under the tilted measure `μ.tilted (t * X ·)`. -/
theorem iteratedDeriv_three_cgf (ht : t ∈ interior (integrableExpSet X μ)) :
    iteratedDeriv 3 (cgf X μ) t = centralMoment X 3 (μ.tilted (t * X ·)) := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp
  rw [iteratedDeriv_three_cgf_eq_tiltedMoment ht, centralMoment]
  simp only [Pi.sub_apply, Pi.pow_apply, integral_sub_pow_tilted_mul ht]
  simp only [sum_range_succ, range_zero, sum_empty, tiltedMoment_zero ht]
  simp only [tiltedMoment, pow_one]
  norm_num [Nat.choose]
  ring

/-- **The fourth cumulant as a derivative.** On the interior of the exponential-integrability
domain, the fourth derivative of the cumulant-generating function of `X` is the fourth central
moment of `X` under the tilted measure `μ.tilted (t * X ·)` minus three times the square of the
tilted variance. -/
theorem iteratedDeriv_four_cgf (ht : t ∈ interior (integrableExpSet X μ)) :
    iteratedDeriv 4 (cgf X μ) t =
      centralMoment X 4 (μ.tilted (t * X ·)) - 3 * Var[X; μ.tilted (t * X ·)] ^ 2 := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp
  rw [variance_tilted_mul ht, iteratedDeriv_two_cgf_eq_tiltedMoment ht,
    iteratedDeriv_four_cgf_eq_tiltedMoment ht, centralMoment]
  simp only [Pi.sub_apply, Pi.pow_apply, integral_sub_pow_tilted_mul ht]
  simp only [sum_range_succ, range_zero, sum_empty, tiltedMoment_zero ht]
  simp only [tiltedMoment, pow_one]
  norm_num [Nat.choose]
  ring

/-- **The third cumulant at the origin.** For a probability measure with exponential moments near
zero, the third derivative at zero of the cumulant-generating function of `X` is the third central
moment of `X`. Both sides vanish for the zero measure. -/
theorem iteratedDeriv_three_cgf_zero [IsZeroOrProbabilityMeasure μ]
    (h : 0 ∈ interior (integrableExpSet X μ)) :
    iteratedDeriv 3 (cgf X μ) 0 = centralMoment X 3 μ := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp
  simpa using iteratedDeriv_three_cgf h

/-- **The fourth cumulant at the origin.** For a probability measure with exponential moments near
zero, the fourth derivative at zero of the cumulant-generating function of `X` is the fourth
central moment of `X` minus three times the square of its variance. Both sides vanish for the zero
measure. -/
theorem iteratedDeriv_four_cgf_zero [IsZeroOrProbabilityMeasure μ]
    (h : 0 ∈ interior (integrableExpSet X μ)) :
    iteratedDeriv 4 (cgf X μ) 0 = centralMoment X 4 μ - 3 * Var[X; μ] ^ 2 := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp
  simpa using iteratedDeriv_four_cgf h

end TauCeti
