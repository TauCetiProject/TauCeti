/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Adjoint
public import TauCeti.MeasureTheory.Measure.Doubling
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Adjoint kernels on doubling spaces

The Calderón–Zygmund size bound controls a kernel by the reciprocal of the measure of
`B(x, dist x y)`. Even for points a fixed distance apart this need not give a global bound.
On a bounded set of centres, doubling gives a uniform lower bound for the ball measures
when the measure is nonzero and the radii are bounded below by a positive constant.

* `TauCeti.IsDoubling.exists_kernel_norm_le_of_le_dist` bounds the kernel uniformly
  away from the diagonal when the first variable ranges over a bounded set.
* `TauCeti.IsDoubling.integrable_adjoint_apply` gives absolute convergence
  outside bounded closed supports at each point with an a.e. strongly measurable kernel section.
* `ContinuousLinearMap.ae_adjoint_apply_eq_integral_of_isDoubling` identifies the kernel of
  the adjoint outside bounded closed supports under the size estimate alone, without a
  smoothness assumption. This permits duality arguments for singular integrals on spaces
  of homogeneous type.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

variable {X 𝕜 H K : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [IsLocallyFiniteMeasure μ] {D : ℝ≥0} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [NormedSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K] [NormedSpace ℝ K]

namespace TauCeti.IsDoubling

open ContinuousLinearMap (adjoint)

omit [IsLocallyFiniteMeasure μ] in
/-- For a nonzero doubling measure, the Calderón–Zygmund size estimate gives a uniform
kernel bound when the first variable lies in a bounded set and the points are at least
`r > 0` apart. -/
theorem exists_kernel_norm_le_of_le_dist (hD : TauCeti.IsDoubling μ D) (hμ : μ ≠ 0)
    {E : Type*} [SeminormedAddGroup E] {k : X → X → E} {C : ℝ≥0}
    (hk : ∀ x y, 0 < dist x y → ‖k x y‖ₑ * μ (ball x (dist x y)) ≤ C)
    {s : Set X} (hb : Bornology.IsBounded s) (r : ℝ) (hr : 0 < r) :
    ∃ M, ∀ x ∈ s, ∀ y, r ≤ dist x y → ‖k x y‖ ≤ M := by
  obtain ⟨o, -⟩ := nonempty_of_measure_ne_zero (Measure.measure_univ_ne_zero.2 hμ)
  have := hD.isOpenPosMeasure hμ
  obtain ⟨R, hR, hsub⟩ := hb.subset_ball_lt r o
  let A := ENNReal.ofReal (D ^ 2 * (R / r) ^ Real.logb 2 D)
  have hAC : A * C ≠ ∞ := by unfold A; finiteness
  have hpos := measure_ball_pos μ o (hr.trans hR)
  refine ⟨((A * C) / μ (ball o R)).toReal, fun x hx y hxy ↦ ?_⟩
  have hvol : μ (ball o R) ≤ A * μ (ball x (dist x y)) :=
    (hD.measure_ball_le_sq_mul_div_rpow_logb_mul_of_mem_closedBall hr hR.le
      (ball_subset_closedBall (hsub hx))).trans
      (mul_le_mul_right (measure_mono (ball_subset_ball hxy)) _)
  have hbound : ‖k x y‖ₑ ≤ A * C / μ (ball o R) := by
    rw [ENNReal.le_div_iff_mul_le (.inl hpos.ne') (.inr hAC)]
    calc
      _ ≤ ‖k x y‖ₑ * (A * μ (ball x (dist x y))) := mul_le_mul_right hvol _
      _ = A * (‖k x y‖ₑ * μ (ball x (dist x y))) := mul_left_comm _ _ _
      _ ≤ A * C := mul_le_mul_right (hk x y (hr.trans_le hxy)) _
  simpa only [toReal_eNorm] using ENNReal.toReal_mono
    (ENNReal.div_ne_top hAC hpos.ne') hbound

omit [NormedSpace ℝ H] [NormedSpace ℝ K] in
/-- The transposed adjoint kernel integral converges absolutely off a bounded closed support
of an `Lᵖ` input for `p ≥ 1`. Only the section at the given point needs to be a.e. strongly
measurable. -/
theorem integrable_adjoint_apply (hD : TauCeti.IsDoubling μ D)
    {k : X → X → H →L[𝕜] K} {C : ℝ≥0}
    (hk : ∀ x y, 0 < dist x y → ‖k x y‖ₑ * μ (ball x (dist x y)) ≤ C)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g : X → K} (hg : MemLp g p μ)
    {s : Set X} (hs : IsClosed s) (hb : Bornology.IsBounded s)
    (hgs : ∀ᵐ z ∂μ, z ∉ s → g z = 0) {x : X} (hx : x ∉ s)
    (hkm : AEStronglyMeasurable (fun z ↦ k z x) μ) :
    Integrable (fun z ↦ adjoint (k z x) (g z)) μ := by
  by_cases hμ : μ = 0
  · simp [hμ]
  obtain ⟨R, hR⟩ := hb.subset_ball x
  have hfin := measure_ne_top_of_subset hR (hD.measure_ball_ne_top x R)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hs.isOpen_compl x hx
  obtain ⟨M, hM⟩ := hD.exists_kernel_norm_le_of_le_dist hμ hk hb r hr
  refine (hg.integrable_of_ae_notMem_eq_zero hp hfin hgs).apply_of_norm_le
    ((adjoint : (H →L[𝕜] K) ≃ₗᵢ⋆[𝕜] (K →L[𝕜] H)).continuous.comp_aestronglyMeasurable hkm)
    (M := M) (fun z hz ↦ ?_) hgs
  exact (LinearIsometryEquiv.norm_map _ _).trans_le
    (hM z hz x (not_lt.1 fun hlt ↦ hball (mem_ball.2 hlt) hz))

end TauCeti.IsDoubling

namespace ContinuousLinearMap

/-- On a doubling space, the adjoint of an `L²` operator represented off bounded closed
supports by a kernel satisfying the Calderón–Zygmund size estimate is represented there
by the transposed adjoint kernel. -/
theorem ae_adjoint_apply_eq_integral_of_isDoubling [OpensMeasurableSpace X]
    (T : Lp H 2 μ →L[𝕜] Lp K 2 μ) (hD : TauCeti.IsDoubling μ D)
    {k : X → X → H →L[𝕜] K} (hkm : AEStronglyMeasurable (Function.uncurry k) (μ.prod μ))
    {C : ℝ≥0} (hk : ∀ x y, 0 < dist x y → ‖k x y‖ₑ * μ (ball x (dist x y)) ≤ C)
    (hrep : ∀ (f : Lp H 2 μ) (t : Set X), IsClosed t → Bornology.IsBounded t →
      (∀ᵐ x ∂μ, x ∉ t → f x = 0) → ∀ᵐ x ∂μ, x ∉ t → T f x = ∫ z, k x z (f z) ∂μ)
    (g : Lp K 2 μ) {s : Set X} (hs : IsClosed s) (hb : Bornology.IsBounded s)
    (hg : ∀ᵐ x ∂μ, x ∉ s → g x = 0) :
    ∀ᵐ x ∂μ, x ∉ s → adjoint T g x = ∫ z, adjoint (k z x) (g z) ∂μ := by
  by_cases hμ : μ = 0
  · simp [hμ]
  obtain ⟨o, -⟩ := nonempty_of_measure_ne_zero (Measure.measure_univ_ne_zero.2 hμ)
  have hfin (t : Set X) (ht : Bornology.IsBounded t) : μ t ≠ ∞ := by
    obtain ⟨R, hR⟩ := ht.subset_ball o
    exact measure_ne_top_of_subset hR (hD.measure_ball_ne_top o R)
  refine T.ae_adjoint_apply_eq_integral hfin hkm hrep g hs (hfin _ hb) ?_ hg
  intro r hr t _
  obtain ⟨M, hM⟩ := hD.exists_kernel_norm_le_of_le_dist hμ hk hb r hr
  exact ⟨M, fun x hx y _ ↦ hM x hx y⟩

end ContinuousLinearMap
