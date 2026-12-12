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
bi-Lipschitz chart estimate
`exists_open_lipschitzOnWith_extChartAt_tangentSpace_and_leftInvOn` of `MetricBridge` and
Lipschitz distortion of Hausdorff measure. See Federer, *Geometric Measure Theory*, §2.10.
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

/-- In every degree, normalized Hausdorff measure on all subsets of a common chart
neighborhood compares to tangent Hausdorff measure with distortion at most `r ^ d`
in both directions. The target norm is the Riemannian norm at the chart center. -/
theorem exists_open_euclideanHausdorffMeasure_image_le_mul_and_ge_extChartAt_tangentSpace
    (x : M) [MeasurableSpace (TangentSpace I x)] [BorelSpace (TangentSpace I x)]
    {r : ℝ≥0} (hr : 1 < r) :
    let c : M → TangentSpace I x := fun y ↦
      (trivializationAt E (fun z : M ↦ TangentSpace I z) x).symmL ℝ x (extChartAt I x y)
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ (extChartAt I x).source ∧
      ∀ (d : ℕ) (s : Set M), s ⊆ U →
        μHE[d] (c '' s) ≤ (r : ℝ≥0∞) ^ d * μHE[d] s ∧
        μHE[d] s ≤ (r : ℝ≥0∞) ^ d * μHE[d] (c '' s) := by
  obtain ⟨U, hU, hx, hchart, hf, g, hgf, hg⟩ :=
    exists_open_lipschitzOnWith_extChartAt_tangentSpace_and_leftInvOn (I := I) x hr
  refine ⟨U, hU, hx, hchart, fun d s hs ↦ ?_⟩
  have hg' := (hg.mono (image_mono hs)).euclideanHausdorffMeasure_image_le d
  rw [(hgf.mono hs).image_image] at hg'
  exact ⟨(hf.mono hs).euclideanHausdorffMeasure_image_le d, hg'⟩

/-- The chart pushforward of normalized Hausdorff measure on any subset of the neighborhood that
is null-measurable for the measure of the chosen degree is comparable to normalized tangent
Hausdorff measure on its image. -/
theorem exists_open_map_restrict_euclideanHausdorffMeasure_le_smul_and_ge_extChartAt_tangentSpace
    (x : M) [MeasurableSpace (TangentSpace I x)] [BorelSpace (TangentSpace I x)]
    {r : ℝ≥0} (hr : 1 < r) :
    let c : M → TangentSpace I x := fun y ↦
      (trivializationAt E (fun z : M ↦ TangentSpace I z) x).symmL ℝ x (extChartAt I x y)
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ (extChartAt I x).source ∧
      ∀ (d : ℕ) (s : Set M), s ⊆ U → NullMeasurableSet s μHE[d] →
        μHE[d].restrict (c '' s) ≤ ((r : ℝ≥0∞) ^ d) • (μHE[d].restrict s).map c ∧
        (μHE[d].restrict s).map c ≤ ((r : ℝ≥0∞) ^ d) • μHE[d].restrict (c '' s) := by
  obtain ⟨U, hU, hx, hchart, hf, g, hgf, hg⟩ :=
    exists_open_lipschitzOnWith_extChartAt_tangentSpace_and_leftInvOn (I := I) x hr
  refine ⟨U, hU, hx, hchart, fun d s hs hm ↦ ?_⟩
  have hfs := hf.mono hs
  exact ⟨hfs.restrict_euclideanHausdorffMeasure_image_le_smul_map d hm,
    (hg.mono (image_mono hs)).map_restrict_euclideanHausdorffMeasure_le_smul_of_leftInvOn
      (hgf.mono hs) hfs.continuousOn d hm⟩

end TauCeti.Manifold
