/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Moments.Tilted
public import TauCeti.Probability.Moments.Cumulant
import TauCeti.Combinatorics.Enumerative.ExponentialFormula.Cumulant.Recursion
import TauCeti.Probability.Moments.Basic

/-!
# Cumulants as derivatives of the cumulant-generating function

Let `K = cgf X μ` and let `t` lie in the interior of the exponential-integrability domain of `X`.
Mathlib identifies the first derivative `deriv K t` with the mean and the second derivative
`iteratedDeriv 2 K t` with the variance of `X` under the tilted
measure `μ.tilted (t * X ·)` (`ProbabilityTheory.integral_tilted_mul_self`,
`ProbabilityTheory.variance_tilted_mul`). This file computes all higher derivatives: for `n ≠ 0`,
`iteratedDeriv n K t` is the `n`-th cumulant `TauCeti.cumulantSeq` of the moments of the tilt.
For the third and fourth derivatives, with `Y` the statistic `X` centred at its tilted mean and
`v` its tilted variance,

* `iteratedDeriv 3 K t = E[Y³]`, the third central moment of the tilt;
* `iteratedDeriv 4 K t = E[Y⁴] - 3 v²`, its fourth central moment minus three times the squared
  variance.

At `t = 0` the tilt of a probability measure is the measure itself, so the third and fourth
derivatives of `K` at `0` are the third and fourth cumulants of `X`.
In the theory of exponential dispersion models these identities turn a differential equation for
the cumulant-generating function into equations between moments, as in the exclusion of the power
variance functions `V(μ) = μ^p` with `0 < p < 1`.

The proof differentiates `M' = K' M`, for `M = mgf X μ`, by the Leibniz rule and divides by `M t`:
the derivatives of `K` satisfy the recursion `TauCeti.cumulantSeq_succ` of the cumulants.

## Main results

* `TauCeti.hasDerivAt_moment_tilted_mul`: the derivative of the raw tilted moments in the
  tilting parameter.
* `TauCeti.iteratedDeriv_cgf_eq_cumulantSeq`: the derivatives of the cumulant-generating function
  are the cumulants of the tilt; `TauCeti.iteratedDeriv_cgf_id_eq_cumulant` states this for a
  measure on `ℝ` with `MeasureTheory.Measure.cumulant`.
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
private lemma moment_tilted_mul_eq_div (u : ℝ) (n : ℕ) :
    moment X n (μ.tilted (u * X ·)) = μ[fun ω ↦ X ω ^ n * exp (u * X ω)] / mgf X μ u := by
  simp_rw [moment_def, Pi.pow_apply, integral_tilted_mul_eq_mgf, smul_eq_mul, ← integral_div]
  congr with ω
  ring

/-- **Derivative of the moments of an exponential tilt.** On the interior of the
exponential-integrability domain, the moment of order `n` of `X` under `μ.tilted (u * X ·)` has
derivative `m (n + 1) - m n * m 1` in the parameter `u`, where `m k` denotes the moment of
order `k` of the tilt at `t`. -/
theorem hasDerivAt_moment_tilted_mul (ht : t ∈ interior (integrableExpSet X μ)) (n : ℕ) :
    HasDerivAt (fun u ↦ moment X n (μ.tilted (u * X ·)))
      (moment X (n + 1) (μ.tilted (t * X ·)) -
        moment X n (μ.tilted (t * X ·)) * moment X 1 (μ.tilted (t * X ·))) t := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simpa using hasDerivAt_const t (0 : ℝ)
  have hM : mgf X μ t ≠ 0 :=
    (mgf_pos' (NeZero.ne μ) (interior_subset (s := integrableExpSet X μ) ht)).ne'
  simp_rw [moment_tilted_mul_eq_div]
  simp only [pow_one]
  convert (hasDerivAt_integral_pow_mul_exp_real ht n).div (hasDerivAt_mgf ht) hM using 1
  field_simp

/-- The recursion satisfied by the derivatives of the cumulant-generating function: it is the
recursion `TauCeti.cumulantSeq_succ` for the moments of the tilt. -/
private lemma iteratedDeriv_succ_cgf (ht : t ∈ interior (integrableExpSet X μ)) (n : ℕ) :
    iteratedDeriv (n + 1) (cgf X μ) t = moment X (n + 1) (μ.tilted (t * X ·)) -
      ∑ k ∈ range n, (n.choose k : ℝ) * iteratedDeriv (k + 1) (cgf X μ) t *
        moment X (n - k) (μ.tilted (t * X ·)) := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp
  have hpos {u : ℝ} (hu : u ∈ interior (integrableExpSet X μ)) : 0 < mgf X μ u :=
    mgf_pos' (NeZero.ne μ) (interior_subset (s := integrableExpSet X μ) hu)
  -- `M' = K' * M` near `t`, so the Leibniz rule expands the derivatives of `M`.
  have hderiv : deriv (mgf X μ) =ᶠ[𝓝 t] deriv (cgf X μ) * mgf X μ := by
    filter_upwards [isOpen_interior.mem_nhds ht] with u hu
    rw [Pi.mul_apply, deriv_mgf hu, deriv_cgf hu, div_mul_cancel₀ _ (hpos hu).ne']
  have hL := (hderiv.iteratedDeriv n).eq_of_nhds
  rw [← iteratedDeriv_succ', iteratedDeriv_mul (analyticAt_cgf ht).deriv.contDiffAt
    (analyticAt_mgf ht).contDiffAt, sum_range_succ] at hL
  simp only [← iteratedDeriv_succ', Nat.choose_self, Nat.sub_self, iteratedDeriv_zero,
    Nat.cast_one, one_mul] at hL
  have hm (k : ℕ) :
      moment X k (μ.tilted (t * X ·)) = iteratedDeriv k (mgf X μ) t / mgf X μ t := by
    rw [moment_tilted_mul_eq_div, iteratedDeriv_mgf ht]
  simp_rw [hm]
  rw [hL, add_div, mul_div_cancel_right₀ _ (hpos ht).ne', sum_div]
  simp_rw [mul_div_assoc]
  ring

/-- **Cumulants as derivatives.** On the interior of the exponential-integrability domain, the
`n`-th derivative of the cumulant-generating function of `X`, for `n ≠ 0`, is the `n`-th cumulant
of the moments of `X` under the tilted measure `μ.tilted (t * X ·)`. -/
theorem iteratedDeriv_cgf_eq_cumulantSeq (ht : t ∈ interior (integrableExpSet X μ)) {n : ℕ}
    (hn : n ≠ 0) :
    iteratedDeriv n (cgf X μ) t = cumulantSeq (fun k ↦ moment X k (μ.tilted (t * X ·))) n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [iteratedDeriv_succ_cgf ht, cumulantSeq_succ]
    refine congrArg _ (sum_congr rfl fun k hk ↦ ?_)
    rw [ih k (mem_range.1 hk) k.succ_ne_zero]

/-- **Cumulants of a law on `ℝ` as derivatives.** On the interior of the exponential-integrability
domain, the `n`-th derivative of the cumulant-generating function of a measure `P` on `ℝ`, for
`n ≠ 0`, is the `n`-th cumulant of the tilted measure `P.tilted (t * ·)`. -/
theorem iteratedDeriv_cgf_id_eq_cumulant {P : Measure ℝ}
    (ht : t ∈ interior (integrableExpSet id P)) {n : ℕ} (hn : n ≠ 0) :
    iteratedDeriv n (cgf id P) t = (P.tilted (t * ·)).cumulant n := by
  rw [iteratedDeriv_cgf_eq_cumulantSeq ht hn, Measure.cumulant_def]
  simp [moment_def]

/-- The powers of `X` are integrable under a tilt by a parameter in the interior of the
exponential-integrability domain. -/
private lemma integrable_pow_tilted_mul (ht : t ∈ interior (integrableExpSet X μ)) (k : ℕ) :
    Integrable (fun ω ↦ X ω ^ k) (μ.tilted (t * X ·)) := by
  rw [integrable_tilted_iff (interior_subset (s := integrableExpSet X μ) ht)]
  simpa only [smul_eq_mul, mul_comm] using
    integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht k

/-- **The third cumulant as a derivative.** On the interior of the exponential-integrability
domain, the third derivative of the cumulant-generating function of `X` is the third central
moment of `X` under the tilted measure `μ.tilted (t * X ·)`. -/
theorem iteratedDeriv_three_cgf (ht : t ∈ interior (integrableExpSet X μ)) :
    iteratedDeriv 3 (cgf X μ) t = centralMoment X 3 (μ.tilted (t * X ·)) := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp
  have := isProbabilityMeasure_tilted (interior_subset (s := integrableExpSet X μ) ht)
  rw [iteratedDeriv_cgf_eq_cumulantSeq ht three_ne_zero, cumulantSeq_three,
    centralMoment_eq_integral_sub_pow (moment_one X _).symm,
    integral_sub_pow_eq_sum_moment fun k _ ↦ integrable_pow_tilted_mul ht k]
  simp [sum_range_succ, moment_def, Nat.choose]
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
  have := isProbabilityMeasure_tilted (interior_subset (s := integrableExpSet X μ) ht)
  rw [variance_tilted_mul ht, iteratedDeriv_cgf_eq_cumulantSeq ht two_ne_zero,
    iteratedDeriv_cgf_eq_cumulantSeq ht four_ne_zero, cumulantSeq_two, cumulantSeq_four,
    centralMoment_eq_integral_sub_pow (moment_one X _).symm,
    integral_sub_pow_eq_sum_moment fun k _ ↦ integrable_pow_tilted_mul ht k]
  simp [sum_range_succ, moment_def, Nat.choose]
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
