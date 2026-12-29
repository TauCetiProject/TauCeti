/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomField.Stationary
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.Limit
import TauCeti.Probability.Distributions.Gaussian.PathDerivative

/-!
# The derivative of a stationary Gaussian process on the line

Let `X` be a Gaussian process on `ℝ`, almost every path of which is differentiable at the points
under consideration. The value and the derivative of `X` at a point are jointly Gaussian. If the
increments of `X` are stationary, the derivative is centred and its variance does not depend on
the point. If `X` itself is second-order stationary, its value and its derivative at one point are
independent, since the covariance of `X` is an even function of the lag.

The exceptional null set may depend on the point, and no regularity of the derivative is needed.

## Main results

* `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_prodMk_deriv`: the value and the derivative
  are jointly Gaussian.
* `ProbabilityTheory.IsGaussianProcess.integral_deriv_eq_zero`: the derivative is centred.
* `ProbabilityTheory.IsGaussianProcess.variance_deriv_eq`: its variance is constant.
* `ProbabilityTheory.IsGaussianProcess.indepFun_deriv`: the derivative is independent of the value.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer Monographs in Mathematics,
  Springer, 2007, §5.6.
-/

public section

open MeasureTheory Filter Topology TauCeti

namespace ProbabilityTheory.IsGaussianProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ → Ω → ℝ}

/-- **A Gaussian process on the line and its derivative.** If almost every path of a Gaussian
process `X` is differentiable at `t`, the value and the derivative of `X` at `t` are jointly
Gaussian. -/
theorem hasGaussianLaw_prodMk_deriv (hX : IsGaussianProcess X P) {t : ℝ}
    (hd : ∀ᵐ ω ∂P, DifferentiableAt ℝ (X · ω) t) :
    HasGaussianLaw (fun ω ↦ (X t ω, deriv (X · ω) t)) P := by
  simpa using (hX.hasGaussianLaw_prodMk_fderiv hd).map_fun
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ →L[ℝ] ℝ)).prod
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ →L[ℝ] ℝ))))

/-- The moments of the difference quotients of a Gaussian process converge to those of the
derivative. -/
private theorem tendsto_integral_pow_slope (hX : IsGaussianProcess X P) {t : ℝ}
    (hd : ∀ᵐ ω ∂P, DifferentiableAt ℝ (X · ω) t) (k : ℕ) :
    Tendsto (fun h : ℝ ↦ h⁻¹ ^ k * ∫ ω, (X (t + h) ω - X t ω) ^ k ∂P) (𝓝[≠] 0)
      (𝓝 (∫ ω, deriv (X · ω) t ^ k ∂P)) := by
  have hq (h : ℝ) : HasGaussianLaw (fun ω ↦ h⁻¹ * (X (t + h) ω - X t ω)) P := by
    simpa using (hX.hasGaussianLaw_sub (s := t + h) (t := t)).map_fun
      (h⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  have hlim := tendsto_integral_comp_of_ae_tendsto (l := 𝓝[≠] (0 : ℝ)) hq
    (hd.mono fun ω hω ↦ by simpa using hasDerivAt_iff_tendsto_slope_zero.1 hω.hasDerivAt)
    (g := fun x ↦ x ^ k) (by fun_prop) (C := 1) (k := k) fun x ↦ by
      rw [norm_pow, one_mul]
      gcongr
      linarith
  simpa only [mul_pow, integral_const_mul] using hlim

/-- The derivative of an intrinsically stationary Gaussian process is centred. -/
theorem integral_deriv_eq_zero (hX : IsGaussianProcess X P) (hs : IsIntrinsicallyStationary X P)
    {t : ℝ} (hd : ∀ᵐ ω ∂P, DifferentiableAt ℝ (X · ω) t) : ∫ ω, deriv (X · ω) t ∂P = 0 := by
  have h := hX.tendsto_integral_pow_slope hd 1
  simp only [pow_one, hs.integral_sub_eq_zero, mul_zero] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- The derivative of an intrinsically stationary Gaussian process has the same variance at all
points at which almost every path is differentiable. -/
theorem variance_deriv_eq (hX : IsGaussianProcess X P) (hs : IsIntrinsicallyStationary X P)
    {s t : ℝ} (hds : ∀ᵐ ω ∂P, DifferentiableAt ℝ (X · ω) s)
    (hdt : ∀ᵐ ω ∂P, DifferentiableAt ℝ (X · ω) t) :
    Var[fun ω ↦ deriv (X · ω) s; P] = Var[fun ω ↦ deriv (X · ω) t; P] := by
  have hsq (r h : ℝ) : ∫ ω, (X (r + h) ω - X r ω) ^ 2 ∂P = 2 * semivariogram X P h := by
    simpa using hs.integral_sq_sub (r + h) r
  have h₁ := hX.tendsto_integral_pow_slope hds 2
  have h₂ := hX.tendsto_integral_pow_slope hdt 2
  simp only [hsq] at h₁ h₂
  rw [variance_of_integral_eq_zero (hX.hasGaussianLaw_prodMk_deriv hds).snd.aemeasurable
      (hX.integral_deriv_eq_zero hs hds),
    variance_of_integral_eq_zero (hX.hasGaussianLaw_prodMk_deriv hdt).snd.aemeasurable
      (hX.integral_deriv_eq_zero hs hdt)]
  exact tendsto_nhds_unique h₁ h₂

/-- **The value and the derivative of a stationary Gaussian process are independent** at every
point at which almost every path is differentiable. -/
theorem indepFun_deriv (hX : IsGaussianProcess X P) (hs : IsSecondOrderStationary X P)
    {t : ℝ} (hd : ∀ᵐ ω ∂P, DifferentiableAt ℝ (X · ω) t) :
    IndepFun (fun ω ↦ deriv (X · ω) t) (X t) P := by
  have hXt : IsGaussianProcess (fun s ω ↦ (X s ω, X t ω)) P := by
    classical
    exact hX.of_isGaussianProcess fun s ↦ ⟨{s, t},
      { toFun x := (x ⟨s, by simp⟩, x ⟨t, by simp⟩)
        map_add' := by simp
        map_smul' := by simp },
      by simp⟩
  obtain ⟨C, hC, hCd⟩ := hXt.exists_hasFDerivAt_covariance
    (hd.mono fun ω hω ↦ hω.hasFDerivAt)
  have hone : C 1 = cov[fun ω ↦ deriv (X · ω) t, X t; P] := by simpa using hC 1
  -- The covariance `cov (X s, X t)` is a differentiable even function of `s - t`.
  have hder : HasDerivAt (stationaryCov X P) (C 1) 0 := by
    have h := hCd.hasDerivAt
    simp only [hs.covariance_eq] at h
    refine (HasDerivAt.comp_add_const 0 t (by simpa using h)).congr_of_eventuallyEq
      (.of_forall fun x ↦ ?_)
    exact congrArg (stationaryCov X P) (add_sub_cancel_right x t).symm
  have hneg : HasDerivAt (stationaryCov X P) (-C 1) 0 := by
    simpa [hs.stationaryCov_neg] using
      HasDerivAt.comp_const_sub (f := stationaryCov X P) 0 0 (by simpa using hder)
  have h0 : C 1 = 0 := by linarith [hder.unique hneg]
  refine ((hX.hasGaussianLaw_prodMk_deriv hd).indepFun_of_covariance_eq_zero ?_).symm
  rw [covariance_comm, ← hone, h0]

end ProbabilityTheory.IsGaussianProcess
