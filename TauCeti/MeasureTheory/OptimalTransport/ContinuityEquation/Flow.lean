/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Interval
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Measure.Measurability

/-!
# Laws transported by a flow solve the continuity equation

Let `v : ℝ → E → E` be a time-dependent field on a finite-dimensional real normed space which is
continuous in time and uniformly `K`-Lipschitz in space on `[a, b]`, and let `φ` be a flow of `v`
on `[a, b]` in the sense of `TauCeti.IsFlowOn`. If `μ` is a finite measure with finite first
moment `∫⁻ ‖x‖ₑ ∂μ`, the pushforwards `μ.map (φ t)` solve the continuity equation
`∂ₜ μₜ + div (vₜ μₜ) = 0` with velocity `v` on `(a, b)`
(`TauCeti.IsFlowOn.isContinuityEquation_map`).

This is the Lagrangian description of the transport of a law by the flow of a Lipschitz field.
Each trajectory `t ↦ φ t x` has speed `‖v t (φ t x)‖` at most `A + B * ‖x‖` on `[a, b]`, for
constants `A` and `B` independent of `x`: the speed at the origin is bounded on the compact time
interval, and the flow spreads points apart at most by the factor `exp (K * (t - a))`
(`TauCeti.IsFlowOn.exists_nnNorm_le_add_mul`). So every
trajectory is Lipschitz, hence absolutely continuous, on `[a, b]`, and its expected length is
finite as soon as `μ` has a finite first moment. The theorem
`TauCeti.isContinuityEquation_map` for laws on curves then applies.

The first moment is needed when `K > 0`: for `v t x = x` on `ℝ` and the Cauchy law `μ`,
`∫ ‖vₜ‖ d(μ.map (φ t)) = ∞`, so the integrability required of a solution fails.
-/

public section

open MeasureTheory Set Function
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v φ : ℝ → E → E} {a b : ℝ}
  {K : ℝ≥0}

namespace IsFlowOn

/-- **Pushforwards by a flow solve the continuity equation.** Let `v` be a jointly measurable
field which is continuous in time and uniformly `K`-Lipschitz in space on `[a, b]`, and let `φ`
be a jointly measurable flow of `v` on `[a, b]`. For every finite measure `μ` with finite first
moment `∫⁻ ‖x‖ₑ ∂μ`, the laws `μ.map (φ t)` solve the continuity equation with velocity `v` on
`(a, b)`. -/
theorem isContinuityEquation_map [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hφ : IsFlowOn v φ a b) (hcont : ∀ x, ContinuousOn (v · x) (Icc a b))
    (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s)) (hv : Measurable (uncurry v))
    (hφm : Measurable (uncurry φ)) (μ : Measure E) [IsFiniteMeasure μ]
    (hμ : ∫⁻ x, ‖x‖ₑ ∂μ < ∞) :
    IsContinuityEquation (fun t ↦ μ.map (φ t)) v a b := by
  rcases le_or_gt b a with hba | hab
  · -- on an empty time interval only the measurability conditions remain
    have hI := Ioo_eq_empty_of_le hba
    exact ⟨MeasureTheory.measurable_map_of_measurable_uncurry hφm, hv, by simp [hI],
      by simp [hI], fun _ _ _ _ ↦ by simp [hI]⟩
  obtain ⟨A, B, hAB⟩ := hφ.exists_nnNorm_le_add_mul hcont hLip
  refine TauCeti.isContinuityEquation_map μ (γ := fun x t ↦ φ t x) (hφm.comp measurable_swap) hv
    (.of_forall fun x ↦ ?_) (.of_forall fun x ↦ .of_forall fun t ht ↦ ?_) ?_
  · -- each trajectory is Lipschitz on `[a, b]`, hence absolutely continuous there
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := A + B * ‖x‖₊) ?_
    rw [uIcc_of_le hab.le]
    exact (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (hφ.isIntegralCurveOn x) fun t ht ↦ hAB t ht x
  · exact (hφ.isIntegralCurveOn x t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  · -- the expected length is at most `(A * μ univ + B * ∫⁻ ‖x‖ₑ ∂μ) * (b - a)`
    have hbound (x : E) : ∫⁻ t in Ioo a b, ‖v t (φ t x)‖ₑ ≤
        (A + B * ‖x‖ₑ) * volume (Ioo a b) := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
      simpa only [← eNorm_eq_nnNorm, ENNReal.coe_add, ENNReal.coe_mul] using
        ENNReal.coe_le_coe.mpr (hAB t (Ioo_subset_Icc_self ht) x)
    calc ∫⁻ x, (∫⁻ t in Ioo a b, ‖v t (φ t x)‖ₑ) ∂μ
        ≤ ∫⁻ x, (A + B * ‖x‖ₑ) * volume (Ioo a b) ∂μ := lintegral_mono hbound
      _ = (A * μ univ + B * ∫⁻ x, ‖x‖ₑ ∂μ) * volume (Ioo a b) := by
        simp (disch := fun_prop) [lintegral_mul_const]
      _ < ∞ := by
        have := hμ.ne
        rw [Real.volume_Ioo]
        finiteness

end IsFlowOn

end TauCeti

end
