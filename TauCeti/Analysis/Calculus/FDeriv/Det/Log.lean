/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# The logarithm of the determinant near the identity

For an endomorphism `A` of a finite-dimensional real normed space, `det (1 + h A)` is close to
`1` for small `h`, and Jacobi's formula at the identity gives

`log |det (1 + h A)| = h tr A + o(h)`

(`ContinuousLinearMap.hasDerivAt_log_abs_det_one_add_smul`). This file records this expansion and
its integrated form: for a finite measure `μ` and an essentially bounded family `A x`, the function
`h ↦ ∫ log |det (1 + h A x)| dμ(x)` has derivative `∫ tr (A x) dμ(x)` at `0`
(`TauCeti.hasDerivAt_integral_log_abs_det_one_add_smul`). It also shows that an endomorphism
within operator-norm distance `1` of the identity has nonzero determinant
(`ContinuousLinearMap.det_one_add_ne_zero`), so the logarithm is smooth there.

The integrated expansion is the linearization of the Jacobian of a perturbation `x ↦ x + h v(x)`
of the identity by a vector field with bounded derivative `A = Dv`: by the change of variables
formula, such a map changes the entropy of a measure by `-∫ log |det (1 + h Dv)|`, and the
derivative at `h = 0` is minus the integral of the divergence `tr Dv`.

## Main results

* `ContinuousLinearMap.det_one_add_ne_zero`: `det (1 + T) ≠ 0` when `‖T‖ < 1`.
* `ContinuousLinearMap.hasDerivAt_log_abs_det_one_add_smul`: the derivative of
  `h ↦ log |det (1 + h A)|` at `0` is `tr A`.
* `TauCeti.hasDerivAt_integral_log_abs_det_one_add_smul`: the integrated form, for a finite
  measure and an essentially bounded family of endomorphisms.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace ContinuousLinearMap

section NormLtOne

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- An endomorphism within operator-norm distance `1` of the identity has nonzero determinant: if
`‖T‖ < 1`, then `1 + T` is injective, since `x + T x = 0` forces `‖x‖ ≤ ‖T‖ ‖x‖`. -/
theorem det_one_add_ne_zero {T : E →L[𝕜] E} (hT : ‖T‖ < 1) : (1 + T).det ≠ 0 := by
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot']
  intro x hx
  have hTx : T x = -x := eq_neg_of_add_eq_zero_right (by simpa using hx)
  by_contra hne
  have h := T.le_opNorm x
  rw [hTx, norm_neg] at h
  exact (h.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.2 hne) hT)).false

end NormLtOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Jacobi's formula for `log det` at the identity.** For an endomorphism `A` of a
finite-dimensional real normed space, `h ↦ log |det (1 + h A)|` has derivative `tr A` at `0`. -/
theorem hasDerivAt_log_abs_det_one_add_smul (A : E →L[ℝ] E) :
    HasDerivAt (fun h : ℝ ↦ Real.log |(1 + h • A).det|) (LinearMap.trace ℝ E (A : E →ₗ[ℝ] E))
      0 := by
  have hline : HasDerivAt (fun h : ℝ ↦ (1 : E →L[ℝ] E) + h • A) A 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const A).const_add 1
  have hdet := hasFDerivAt_det_one (𝕜 := ℝ) (E := E)
  rw [show (1 : E →L[ℝ] E) = 1 + (0 : ℝ) • A by simp] at hdet
  have h1 : ((1 : E →L[ℝ] E) + (0 : ℝ) • A).det = 1 := by
    simp [ContinuousLinearMap.det, Module.End.one_eq_id, LinearMap.det_id]
  have h := (hdet.comp_hasDerivAt (0 : ℝ) hline).log (by simp only [Function.comp_def, h1]; simp)
  simp only [Function.comp_def, h1, div_one, TauCeti.traceCLM_apply] at h
  simpa only [Real.log_abs] using h

end ContinuousLinearMap

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The case of `TauCeti.hasDerivAt_integral_log_abs_det_one_add_smul` for a finite measure `ν` on
the endomorphisms themselves, concentrated on a ball of radius `L`: on that compact ball and for
`|h| < 1 / (|L| + 1)` the integrand `(h, B) ↦ log det (1 + h B)` is jointly `C¹`. -/
private theorem hasDerivAt_integral_log_abs_det_one_add_smul_of_ae_norm_le
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)] {ν : Measure (E →L[ℝ] E)}
    [IsFiniteMeasure ν] {L : ℝ} (hL : ∀ᵐ B ∂ν, ‖B‖ ≤ L) :
    HasDerivAt (fun h : ℝ ↦ ∫ B, Real.log |(1 + h • B).det| ∂ν)
      (∫ B, LinearMap.trace ℝ E (B : E →ₗ[ℝ] E) ∂ν) 0 := by
  set k := Metric.closedBall (0 : E →L[ℝ] E) |L|
  have hk : IsCompact k := isCompact_closedBall _ _
  have hνk : ν.restrict k = ν := Measure.restrict_eq_self_of_ae_mem <| hL.mono fun B hB ↦ by
    simpa [k] using hB.trans (le_abs_self L)
  set F : ℝ → (E →L[ℝ] E) → ℝ := fun h B ↦ Real.log (1 + h • B).det
  set ε : ℝ := 1 / (|L| + 1)
  have hε : 0 < ε := by positivity
  have hdet : ∀ p ∈ Metric.ball (0 : ℝ) ε ×ˢ k, (1 + p.1 • p.2).det ≠ 0 := by
    rintro ⟨h, B⟩ ⟨hh, hB⟩
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [Metric.mem_closedBall, dist_zero_right] at hB
    refine ContinuousLinearMap.det_one_add_ne_zero ?_
    calc ‖h • B‖ = ‖h‖ * ‖B‖ := norm_smul h B
      _ ≤ ε * |L| := mul_le_mul hh.le hB (norm_nonneg _) hε.le
      _ < 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
        linarith
  have hC : ContDiffOn ℝ 1 (Function.uncurry F) (Metric.ball (0 : ℝ) ε ×ˢ k) := fun p hp ↦
    ((Real.contDiffAt_log.2 (hdet p hp)).comp p
      (ContinuousLinearMap.contDiff_det.comp
        (contDiff_const.add (contDiff_fst.smul contDiff_snd))).contDiffAt).contDiffWithinAt
  have hD := hasFDerivAt_integral_of_contDiffOn (μ := ν) (Metric.ball_mem_nhds 0 hε) hk
    (measure_ne_top ν k) subset_rfl hC
  -- The derivative of the integrand at `h = 0` is the trace.
  have hfd : ∀ B : E →L[ℝ] E, fderiv ℝ (F · B) 0 =
      (1 : ℝ →L[ℝ] ℝ).smulRight (LinearMap.trace ℝ E (B : E →ₗ[ℝ] E)) := fun B ↦ by
    have hpt := ContinuousLinearMap.hasDerivAt_log_abs_det_one_add_smul B
    simp only [Real.log_abs] at hpt
    exact hpt.hasFDerivAt.fderiv
  simp only [hfd, hνk] at hD
  have hint : Integrable (fun B : E →L[ℝ] E ↦
      (1 : ℝ →L[ℝ] ℝ).smulRight (LinearMap.trace ℝ E (B : E →ₗ[ℝ] E))) ν :=
    hνk ▸ (((StrongDual.smulRightL ℝ ℝ ℝ).continuous₂.comp
      (continuous_const.prodMk continuous_trace) :
        Continuous fun B : E →L[ℝ] E ↦
          (1 : ℝ →L[ℝ] ℝ).smulRight (LinearMap.trace ℝ E (B : E →ₗ[ℝ] E))).continuousOn
      ).integrableOn_compact hk
  have h := hD.hasDerivAt
  rw [ContinuousLinearMap.integral_apply hint] at h
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] at h
  simpa only [F, Real.log_abs] using h

/-- **Differentiating `∫ log |det (1 + h A x)|`.** For a finite measure `μ` and an essentially
bounded strongly measurable family `A x` of endomorphisms of `E`, the function
`h ↦ ∫ log |det (1 + h A x)| dμ(x)` has derivative `∫ tr (A x) dμ(x)` at `0`. -/
theorem hasDerivAt_integral_log_abs_det_one_add_smul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {A : α → E →L[ℝ] E} (hA : AEStronglyMeasurable A μ)
    {L : ℝ} (hL : ∀ᵐ x ∂μ, ‖A x‖ ≤ L) :
    HasDerivAt (fun h : ℝ ↦ ∫ x, Real.log |(1 + h • A x).det| ∂μ)
      (∫ x, LinearMap.trace ℝ E (A x : E →ₗ[ℝ] E) ∂μ) 0 := by
  borelize (E →L[ℝ] E)
  -- Push `μ` forward to the endomorphisms.
  have hAm : AEMeasurable A μ := hA.aemeasurable
  have h := hasDerivAt_integral_log_abs_det_one_add_smul_of_ae_norm_le (ν := μ.map A) (L := L)
    ((ae_map_iff hAm (measurableSet_le measurable_norm measurable_const :
      MeasurableSet {B : E →L[ℝ] E | ‖B‖ ≤ L})).2 hL)
  rw [integral_map hAm (continuous_trace (𝕜 := ℝ) (V := E)).aestronglyMeasurable] at h
  refine h.congr_of_eventuallyEq (.of_forall fun h ↦ ?_)
  have hc : Continuous fun B : E →L[ℝ] E ↦ |(1 + h • B).det| :=
    (ContinuousLinearMap.continuous_det.comp (continuous_const.add (continuous_const_smul h))).abs
  exact (integral_map hAm (Real.measurable_log.comp hc.measurable).aestronglyMeasurable).symm

end TauCeti
