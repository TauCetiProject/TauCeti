/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Adjoint
public import TauCeti.MeasureTheory.Measure.Doubling

/-!
# Adjoint kernels on doubling spaces

The Calderón–Zygmund size bound controls a kernel by the reciprocal of the measure of
`B(x, dist x y)`. Even for points a fixed distance apart this need not give a global bound.
On a bounded set of centres, doubling gives a uniform lower bound for the ball measures
when the measure is nonzero and the radii are bounded below by a positive constant.

* `ContinuousLinearMap.ae_adjoint_apply_eq_integral_of_isDoubling` identifies the kernel of
  the adjoint outside bounded closed supports under the size estimate alone, without a
  smoothness assumption. This permits duality arguments for singular integrals on spaces
  of homogeneous type.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ContinuousLinearMap

variable {X 𝕜 H K : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [IsLocallyFiniteMeasure μ] {D : ℝ≥0} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [NormedSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K] [NormedSpace ℝ K]

/-- On a doubling space, the adjoint of an `L²` operator represented off bounded closed
supports by a kernel satisfying the Calderón–Zygmund size estimate is represented there
by the transposed adjoint kernel. -/
theorem ae_adjoint_apply_eq_integral_of_isDoubling [OpensMeasurableSpace X]
    (T : Lp H 2 μ →L[𝕜] Lp K 2 μ) (hD : TauCeti.IsDoubling μ D)
    {k : X → X → H →L[𝕜] K} (hkm : StronglyMeasurable (Function.uncurry k))
    {C : ℝ≥0} (hk : ∀ x y, 0 < dist x y → ‖k x y‖ₑ * μ (ball x (dist x y)) ≤ C)
    (hrep : ∀ (f : Lp H 2 μ) (t : Set X), IsClosed t → Bornology.IsBounded t →
      (∀ᵐ x ∂μ, x ∉ t → f x = 0) → ∀ᵐ x ∂μ, x ∉ t → T f x = ∫ z, k x z (f z) ∂μ)
    (g : Lp K 2 μ) {s : Set X} (hs : IsClosed s) (hb : Bornology.IsBounded s)
    (hg : ∀ᵐ x ∂μ, x ∉ s → g x = 0) :
    ∀ᵐ x ∂μ, x ∉ s → adjoint T g x = ∫ z, adjoint (k z x) (g z) ∂μ := by
  by_cases hμ : μ = 0
  · simp [hμ]
  have := hD.isOpenPosMeasure hμ
  obtain ⟨o, -⟩ := nonempty_of_measure_ne_zero (Measure.measure_univ_ne_zero.2 hμ)
  have hfin (t : Set X) (ht : Bornology.IsBounded t) : μ t ≠ ∞ := by
    obtain ⟨R, hR⟩ := ht.subset_ball o
    exact measure_ne_top_of_subset hR (hD.measure_ball_ne_top o R)
  refine T.ae_adjoint_apply_eq_integral hfin hkm hrep g hs (hfin _ hb) ?_ hg
  intro r hr
  obtain ⟨R, hR, hsub⟩ := hb.subset_ball_lt r o
  let A := ENNReal.ofReal (D ^ 2 * (R / r) ^ Real.logb 2 D)
  have hpos := measure_ball_pos μ o (hr.trans hR)
  refine ⟨((A * C) / μ (ball o R)).toReal, fun x hx y hxy ↦ ?_⟩
  have hvol : μ (ball o R) ≤ A * μ (ball x (dist x y)) :=
    (hD.measure_ball_le_sq_mul_div_rpow_logb_mul_of_mem_closedBall hr hR.le
      (ball_subset_closedBall (hsub hx))).trans
      (mul_le_mul_right (measure_mono (ball_subset_ball hxy)) _)
  have hbound : ‖k x y‖ₑ ≤ A * C / μ (ball o R) := by
    rw [ENNReal.le_div_iff_mul_le (.inl hpos.ne') (.inl (hD.measure_ball_ne_top _ _))]
    calc
      _ ≤ ‖k x y‖ₑ * (A * μ (ball x (dist x y))) := mul_le_mul_right hvol _
      _ = A * (‖k x y‖ₑ * μ (ball x (dist x y))) := mul_left_comm _ _ _
      _ ≤ A * C := mul_le_mul_right (hk x y (hr.trans_le hxy)) _
  simpa only [toReal_eNorm] using ENNReal.toReal_mono
    (ENNReal.div_ne_top (by unfold A; finiteness) hpos.ne') hbound

end ContinuousLinearMap
