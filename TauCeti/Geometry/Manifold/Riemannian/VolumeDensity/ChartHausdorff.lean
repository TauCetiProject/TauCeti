/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
public import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Local comparison of Riemannian and tangent Hausdorff measures

On a sufficiently small chart neighborhood, normalized Hausdorff measures in any
degree are comparable with the measures in the tangent norm at the chart center.
The comparison factors are arbitrarily close to one. This uses the pairwise
Riemannian distance bounds of `MetricBridge` and Lipschitz distortion of Hausdorff
measure. See Federer, *Geometric Measure Theory*, §2.10.
-/

public noncomputable section

open Bundle Function MeasureTheory Set
open scoped Bundle ContDiff ENNReal Manifold NNReal

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]
  [MeasurableSpace M] [BorelSpace M]

omit [MeasurableSpace M] [BorelSpace M] in
private theorem exists_open_tangentChart_lipschitz_inv
    (x : M) {r : ℝ≥0} (hr : 1 < r) :
    let c : M → TangentSpace I x := fun y ↦
      (trivializationAt E (fun z : M ↦ TangentSpace I z) x).symmL ℝ x (extChartAt I x y)
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ (extChartAt I x).source ∧
      ∀ s : Set M, s ⊆ U →
        LipschitzOnWith r c s ∧ ∃ g, LeftInvOn g c s ∧ LipschitzOnWith r g (c '' s) := by
  dsimp only
  let c : M → TangentSpace I x := fun y ↦
    (trivializationAt E (fun z : M ↦ TangentSpace I z) x).symmL ℝ x (extChartAt I x y)
  obtain ⟨U, hU, hxU, hforward⟩ :=
    exists_open_lipschitzOnWith_extChartAt_tangentSpace (I := I) x hr
  obtain ⟨V, hV, hxV, hreverse⟩ :=
    exists_open_edist_le_mul_edist_extChartAt_tangentSpace (I := I) x hr
  let W := U ∩ V ∩ (extChartAt I x).source
  refine ⟨W, (hU.inter hV).inter (isOpen_extChartAt_source x),
    ⟨⟨hxU, hxV⟩, mem_extChartAt_source x⟩, inter_subset_right, ?_⟩
  intro s hs
  have hfor : LipschitzOnWith r c s := hforward.mono fun y hy ↦ (hs hy).1.1
  have hrev (y : M) (hy : y ∈ s) (z : M) (hz : z ∈ s) :
      edist y z ≤ (r : ℝ≥0∞) * edist (c y) (c z) :=
    hreverse y (hs hy).1.2 z (hs hz).1.2
  have hinj : InjOn c s := by
    intro y hy z hz h
    apply edist_eq_zero.1
    simpa only [h, edist_self, mul_zero, nonpos_iff_eq_zero] using hrev y hy z hz
  have : Nonempty M := ⟨x⟩
  have hinv : LipschitzOnWith r (invFunOn c s) (c '' s) := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    rw [hinj.leftInvOn_invFunOn hy, hinj.leftInvOn_invFunOn hz]
    exact hrev y hy z hz
  exact ⟨hfor, invFunOn c s, hinj.leftInvOn_invFunOn, hinv⟩

/-- In every degree, normalized Hausdorff measure on all subsets of a common chart
neighborhood compares to tangent Hausdorff measure with distortion at most `r ^ d`
in both directions. The target norm is the Riemannian norm at the chart center. -/
theorem exists_open_euclideanHausdorffMeasure_extChartAt_tangentSpace
    (x : M) [MeasurableSpace (TangentSpace I x)] [BorelSpace (TangentSpace I x)]
    {r : ℝ≥0} (hr : 1 < r) :
    let c : M → TangentSpace I x := fun y ↦
      (trivializationAt E (fun z : M ↦ TangentSpace I z) x).symmL ℝ x (extChartAt I x y)
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ (extChartAt I x).source ∧
      ∀ (d : ℕ) (s : Set M), s ⊆ U →
        μHE[d] (c '' s) ≤ (r : ℝ≥0∞) ^ d * μHE[d] s ∧
        μHE[d] s ≤ (r : ℝ≥0∞) ^ d * μHE[d] (c '' s) := by
  obtain ⟨U, hU, hx, hchart, h⟩ := exists_open_tangentChart_lipschitz_inv (I := I) x hr
  refine ⟨U, hU, hx, hchart, fun d s hs ↦ ?_⟩
  obtain ⟨hf, g, hgf, hg⟩ := h s hs
  have hg' := hg.euclideanHausdorffMeasure_image_le d
  rw [hgf.image_image] at hg'
  exact ⟨hf.euclideanHausdorffMeasure_image_le d, hg'⟩

/-- The chart pushforward of normalized Hausdorff measure on any measurable subset
of the neighborhood is comparable to normalized tangent Hausdorff measure on its image. -/
theorem exists_open_map_restrict_euclideanHausdorffMeasure_extChartAt_tangentSpace
    (x : M) [MeasurableSpace (TangentSpace I x)] [BorelSpace (TangentSpace I x)]
    {r : ℝ≥0} (hr : 1 < r) :
    let c : M → TangentSpace I x := fun y ↦
      (trivializationAt E (fun z : M ↦ TangentSpace I z) x).symmL ℝ x (extChartAt I x y)
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ (extChartAt I x).source ∧
      ∀ (d : ℕ) (s : Set M), s ⊆ U → MeasurableSet s →
        μHE[d].restrict (c '' s) ≤ ((r : ℝ≥0∞) ^ d) • (μHE[d].restrict s).map c ∧
        (μHE[d].restrict s).map c ≤ ((r : ℝ≥0∞) ^ d) • μHE[d].restrict (c '' s) := by
  obtain ⟨U, hU, hx, hchart, h⟩ := exists_open_tangentChart_lipschitz_inv (I := I) x hr
  refine ⟨U, hU, hx, hchart, fun d s hs hm ↦ ?_⟩
  obtain ⟨hf, g, hgf, hg⟩ := h s hs
  exact ⟨hf.restrict_euclideanHausdorffMeasure_image_le_smul_map d hm.nullMeasurableSet,
    hg.map_restrict_euclideanHausdorffMeasure_le_smul_of_leftInvOn hgf hf.continuousOn
      d hm.nullMeasurableSet⟩

end TauCeti.Manifold
