/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.DeGiorgi
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Plane
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.BoundedVariation.Dilation
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.Analysis.Convex.Cone.InfDist
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# The approximate tangent of the reduced boundary

At every reduced-boundary point in ambient dimension at least two, the reduced boundary has
density zero outside every cone about the hyperplane orthogonal to the measured outer normal.
The proof compares the perimeter in the cone after rescaling with the perimeter in the unit ball.

## References

* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Chapter 15.
-/

public noncomputable section

namespace TauCeti

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {Ω : Opens E} {s : Set E} {x : E}

private def tangentWindow (P : Submodule ℝ E) (ε : ℝ) (x : E) (r : ℝ) : Opens E :=
  ⟨ball x r ∩ {y | infDist (y - x) (P : Set E) < ε * ‖y - x‖},
    isOpen_ball.inter (isOpen_lt
      ((continuous_infDist_pt _).comp (continuous_id.sub continuous_const))
      (continuous_const.mul (continuous_id.sub continuous_const).norm))⟩

private theorem perimeter_blowup_tangentWindow {P : Submodule ℝ E} {ε r : ℝ} (hr : 0 < r)
    (hn : 1 ≤ finrank ℝ E) :
    perimeter volume (tangentWindow P ε 0 1) ((fun y ↦ x + r • y) ⁻¹' s) =
      perimeter volume (tangentWindow P ε x r) s / ENNReal.ofReal (r ^ (finrank ℝ E - 1)) := by
  have hw : Opens.comap ⟨fun y ↦ x + r • y, by fun_prop⟩ (tangentWindow P ε x r) =
      tangentWindow P ε 0 1 := by
    ext y
    change (dist (x + r • y) x < r ∧ infDist (x + r • y - x) (P : Set E) <
      ε * ‖x + r • y - x‖) ↔ dist y 0 < 1 ∧ infDist (y - 0) (P : Set E) < ε * ‖y - 0‖
    rw [dist_eq_norm, add_sub_cancel_left, dist_zero_right, sub_zero, norm_smul,
      Real.norm_of_nonneg hr.le, infDist_smul_of_smul_mem (fun t _ v hv ↦ P.smul_mem t hv) hr,
      mul_left_comm ε, mul_lt_mul_iff_right₀ hr]
    exact and_congr_left' (by simpa using (mul_lt_mul_iff_right₀ (a := r) hr (b := ‖y‖) (c := 1)))
  rw [← hw, perimeter_comap_add_smul, ENNReal.div_eq_inv_mul, abs_of_pos hr,
    ← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 2
  obtain ⟨d, hd⟩ : ∃ d, finrank ℝ E = d + 1 := ⟨_, (Nat.sub_add_cancel hn).symm⟩
  rw [hd, Nat.add_sub_cancel, pow_succ]
  field_simp

private theorem perimeter_tangentWindow_halfSpace {ν : E} (hν : ‖ν‖ = 1)
    {ε : ℝ} (hε : 0 < ε) (hn : 2 ≤ finrank ℝ E) :
    perimeter volume (tangentWindow (ℝ ∙ ν)ᗮ ε 0 1) {y | ⟪y, ν⟫_ℝ < 0} =
      perimeter volume ⟨ball 0 1, isOpen_ball⟩ {y | ⟪y, ν⟫_ℝ < 0} := by
  rw [perimeter_setOf_inner_lt hν, perimeter_setOf_inner_lt hν]
  let S := ball (0 : E) 1 ∩ {y | ⟪y, ν⟫_ℝ = 0}
  have heq : (tangentWindow (ℝ ∙ ν)ᗮ ε 0 1 : Set E) ∩ {y | ⟪y, ν⟫_ℝ = 0} = S \ {0} := by
    ext y
    change ((dist y 0 < 1 ∧ infDist (y - 0) ((ℝ ∙ ν)ᗮ : Set E) < ε * ‖y - 0‖) ∧
      ⟪y, ν⟫_ℝ = 0) ↔ (dist y 0 < 1 ∧ ⟪y, ν⟫_ℝ = 0) ∧ y ∉ ({0} : Set E)
    simp only [sub_zero, mem_singleton_iff]
    constructor
    · rintro ⟨⟨hy, hlt⟩, hperp⟩
      refine ⟨⟨hy, hperp⟩, fun h ↦ ?_⟩
      subst y
      exact (not_lt_of_ge infDist_nonneg) (by simpa using hlt)
    · rintro ⟨⟨hy, hperp⟩, hne⟩
      refine ⟨⟨hy, ?_⟩, hperp⟩
      rw [infDist_zero_of_mem (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hperp :
        y ∈ (ℝ ∙ ν)ᗮ)]
      exact mul_pos hε (norm_pos_iff.mpr hne)
  have hzero : μHE[finrank ℝ E - 1] ({0} : Set E) = 0 := by
    have := Measure.nullSingletonClass_hausdorff (X := E)
      (Nat.cast_pos.2 (by omega : 0 < finrank ℝ E - 1))
    exact Measure.euclideanHausdorffMeasure_eq_zero_iff.mpr (measure_singleton _)
  rw [heq, measure_sdiff_null hzero]
  rfl

private theorem reducedBoundary_restrict_apply (hn : 2 ≤ finrank ℝ E) {A : Set E}
    (hA : MeasurableSet A) :
    (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s)) A =
      variationMeasure volume Ω (s.indicator 1) (((↑) : Ω → E) ⁻¹' A) := by
  have e : MeasurableEmbedding ((↑) : Ω → E) :=
    MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet
  rw [variationMeasure_eq_comap_restrict_reducedBoundary hn, e.comap_apply,
    image_preimage_eq_inter_range, Subtype.range_coe, Measure.restrict_apply hA,
    Measure.restrict_apply (hA.inter Ω.isOpen.measurableSet)]
  congr 1
  ext y
  exact ⟨fun h ↦ ⟨⟨h.1, reducedBoundary_subset h.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩

private theorem tendsto_reducedBoundary_tangentWindow_div {ε : ℝ} (hε : 0 < ε)
    (hn : 2 ≤ finrank ℝ E) (hx : x ∈ reducedBoundary volume Ω s) :
    Tendsto (fun r ↦
      (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s))
        (tangentWindow (ℝ ∙ outerNormal volume Ω s x)ᗮ ε x r : Set E) /
        ENNReal.ofReal (r ^ (finrank ℝ E - 1))) (𝓝[>] 0)
      (𝓝 (perimeter volume ⟨ball 0 1, isOpen_ball⟩ {y | ⟪y, outerNormal volume Ω s x⟫_ℝ < 0})) := by
  let ν := outerNormal volume Ω s x
  let P := (ℝ ∙ ν)ᗮ
  let W := tangentWindow P ε
  obtain ⟨δ, hδ, hδΩ⟩ := Metric.mem_nhds_iff.mp (Ω.isOpen.mem_nhds (reducedBoundary_subset hx))
  obtain ⟨hint, hfin⟩ := locallyIntegrableOn_and_totalVariationOn_ne_top_of_mem_reducedBoundary hx
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · have hl := perimeter_setOf_inner_lt_le_liminf (μ := volume) hn hx
        (V := W 0 1) (isBounded_ball.subset (fun _ hz ↦ hz.1))
    rw [perimeter_tangentWindow_halfSpace (norm_outerNormal hx) hε hn] at hl
    refine hl.trans_eq (liminf_congr ?_)
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have hw : W x r ≤ Ω := fun y hy ↦ hδΩ ((ball_subset_ball hr.2.le) hy.1)
    rw [perimeter_blowup_tangentWindow hr.1 (by omega), reducedBoundary_restrict_apply hn
      (W x r).isOpen.measurableSet, variationMeasure_preimage_coe hint hfin hw, perimeter_def]
  · refine (limsup_le_limsup (Eventually.of_forall fun r ↦ ?_)).trans
        (tendsto_variationMeasure_closedBall_div hn hx).limsup_eq.le
    rw [reducedBoundary_restrict_apply hn (W x r).isOpen.measurableSet]
    have hsub : (W x r : Set E) ⊆ closedBall x r := fun _ hy ↦ ball_subset_closedBall hy.1
    exact ENNReal.div_le_div_right (measure_mono (preimage_mono hsub)) _

private theorem tendsto_reducedBoundary_outside_tangentWindow_div {ε : ℝ} (hε : 0 < ε)
    (hn : 2 ≤ finrank ℝ E) (hx : x ∈ reducedBoundary volume Ω s) :
    Tendsto (fun r ↦
      (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s))
        (closedBall x r \ (tangentWindow (ℝ ∙ outerNormal volume Ω s x)ᗮ ε x r : Set E)) /
        ENNReal.ofReal (r ^ (finrank ℝ E - 1))) (𝓝[>] 0) (𝓝 0) := by
  let k := finrank ℝ E - 1
  let μ := μHE[k].restrict (reducedBoundary volume Ω s)
  let W := tangentWindow (ℝ ∙ outerNormal volume Ω s x)ᗮ ε x
  let ω := perimeter volume ⟨ball 0 1, isOpen_ball⟩ {y | ⟪y, outerNormal volume Ω s x⟫_ℝ < 0}
  have hω : ω ≠ ∞ := by
    have := perimeter_ball_setOf_inner_lt (norm_outerNormal hx) (0 : E) one_pos
    simpa [ω] using this.trans_ne (by simp [measure_ball_lt_top.ne])
  have htot : Tendsto (fun r ↦ μ (closedBall x r) / ENNReal.ofReal (r ^ k)) (𝓝[>] 0) (𝓝 ω) := by
    simpa only [μ, k, reducedBoundary_restrict_apply hn isClosed_closedBall.measurableSet] using
      tendsto_variationMeasure_closedBall_div hn hx
  have hgood : Tendsto (fun r ↦ μ (W r) / ENNReal.ofReal (r ^ k)) (𝓝[>] 0) (𝓝 ω) :=
    tendsto_reducedBoundary_tangentWindow_div hε hn hx
  have h := ENNReal.Tendsto.sub htot hgood (Or.inl hω)
  rw [tsub_self] at h
  refine h.congr' ?_
  filter_upwards [hgood.eventually (gt_mem_nhds hω.lt_top), self_mem_nhdsWithin]
    with r hfinite (hr : 0 < r)
  have hc : ENNReal.ofReal (r ^ k) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hr k)).ne'
  have hW : (W r : Set E) ⊆ closedBall x r := fun _ hz ↦ ball_subset_closedBall hz.1
  have hwfin : μ (W r) ≠ ∞ := by
    intro ht
    simp [ht, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at hfinite
  change μ (closedBall x r) / _ - μ (W r) / _ = μ (closedBall x r \ (W r : Set E)) / _
  rw [measure_sdiff hW (W r).isOpen.measurableSet.nullMeasurableSet hwfin]
  simp only [div_eq_mul_inv]
  exact (ENNReal.sub_mul (fun _ _ ↦ ENNReal.inv_ne_top.mpr hc)).symm

/-- At every reduced-boundary point, the reduced boundary has density zero outside every
cone about its measured normal hyperplane. -/
theorem densityZeroOutsideCones_reducedBoundary (hn : 2 ≤ finrank ℝ E)
    (hx : x ∈ reducedBoundary volume Ω s) :
    DensityZeroOutsideCones (finrank ℝ E - 1) (reducedBoundary volume Ω s) x
      (ℝ ∙ outerNormal volume Ω s x)ᗮ := by
  rw [densityZeroOutsideCones_iff]
  intro ε hε
  let k := finrank ℝ E - 1
  let S := reducedBoundary volume Ω s
  let P := (ℝ ∙ outerNormal volume Ω s x)ᗮ
  let W := tangentWindow P ε x
  let ω := volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)
  have hω : ω ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have h := ENNReal.Tendsto.div_const (tendsto_reducedBoundary_outside_tangentWindow_div hε hn hx)
    (Or.inr hω)
  rw [ENNReal.zero_div] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hsub : {z ∈ S ∩ closedBall x r | ε * dist z x < infDist (z - x) (P : Set E)} ⊆
      (closedBall x r \ (W r : Set E)) ∩ S := by
    rintro z ⟨⟨hz, hball⟩, hbad⟩
    exact ⟨⟨hball, fun hg ↦ hbad.not_ge (by simpa only [dist_eq_norm] using hg.2.le)⟩, hz⟩
  have hmeas : MeasurableSet (closedBall x r \ (W r : Set E)) :=
    isClosed_closedBall.measurableSet.diff (W r).isOpen.measurableSet
  change μHE[k] _ / volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r) ≤
    (μHE[k].restrict S) _ / ENNReal.ofReal (r ^ k) / ω
  rw [Measure.restrict_apply hmeas, Measure.addHaar_closedBall volume _ hr.le,
    finrank_euclideanSpace_fin]
  simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inr measure_ball_lt_top.ne)
    (Or.inl ENNReal.ofReal_ne_top), mul_assoc]
  exact mul_le_mul_left (measure_mono (μ := μHE[k]) hsub) _

/-- The measured normal hyperplane is an approximate tangent plane to the reduced boundary at
each of its points in ambient dimension at least two. -/
theorem isApproximateTangentPlane_reducedBoundary (hn : 2 ≤ finrank ℝ E)
    (hx : x ∈ reducedBoundary volume Ω s) :
    IsApproximateTangentPlane (finrank ℝ E - 1) (reducedBoundary volume Ω s) x
      (ℝ ∙ outerNormal volume Ω s x)ᗮ := by
  have hν : outerNormal volume Ω s x ≠ 0 := norm_ne_zero_iff.mp
    ((norm_outerNormal hx).trans_ne one_ne_zero)
  refine ⟨Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hν, ?_,
    densityZeroOutsideCones_reducedBoundary hn hx⟩
  have hd := tendsto_variationMeasure_closedBall_div_volume_closedBall hn hx
  have heq (r : ℝ) := reducedBoundary_restrict_apply (Ω := Ω) (s := s) hn
    (isClosed_closedBall (x := x) (ε := r)).measurableSet
  simp only [Measure.restrict_apply isClosed_closedBall.measurableSet] at heq
  change 0 < limsup (fun r ↦ μHE[finrank ℝ E - 1] (reducedBoundary volume Ω s ∩ closedBall x r) /
    volume (closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) r)) (𝓝[>] 0)
  simp_rw [inter_comm (reducedBoundary volume Ω s), heq]
  rw [hd.limsup_eq]
  exact zero_lt_one

end TauCeti
