/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovProkhorov
public import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# The Gromov–Hausdorff–Prokhorov cost of a metric coupling

Two spaces `X` and `Y` carrying measures `μ` and `ν` are compared, for the
Gromov–Hausdorff–Prokhorov distance, after placing them in a common space. As for the
Gromov–Prokhorov distance `TauCeti.gromovProkhorovEDist`, the common space is the disjoint union
`X ⊕ Y` glued by a metric coupling `f` (`TauCeti.IsMetricCoupling`), and the **cost** of `f` is

`ghpCost hf μ ν = d_H (X, Y) + d_LP (inl_# μ, inr_# ν)`,

the Hausdorff edistance between the two *whole carriers* `range inl` and `range inr` plus the
Lévy–Prokhorov edistance between the two pushed measures, both computed for the glued pseudometric
`TauCeti.IsMetricCoupling.pseudoEMetricSpace` (Abraham–Delmas–Hoscheit, (6), p. 4). The cost is a
sum; Miermont takes the maximum, within a factor `2`. Points outside the supports of the measures
count through the Hausdorff term.

* The general formula `Metric.hausdorffEDist_range_eq_max` for the Hausdorff edistance of two
  ranges, from `TauCeti.Topology.MetricSpace.HausdorffDistance`, expresses the Hausdorff term of a
  metric coupling as `max (⨆ x, ⨅ y, f x y) (⨆ y, ⨅ x, f x y)`
  (`TauCeti.IsMetricCoupling.hausdorffEDist_range_inl_inr`).
* Isometric embeddings `T`, `S` into any common space with measurable open sets induce a metric
  coupling whose cost is at most the cost computed in that space
  (`TauCeti.ghpCost_of_isometry_le`), so allowing arbitrary common spaces would not lower the
  infimum of the costs (Abraham–Delmas–Hoscheit, Lemma 4.1).
* For the coupling of a space with itself by its own distance, the cost is the Lévy–Prokhorov
  edistance (`TauCeti.ghpCost_isMetricCoupling_edist`).

## Main definitions

* `TauCeti.ghpCost hf μ ν`: the Hausdorff edistance of the two carriers plus the Lévy–Prokhorov
  edistance of the two measures, in `X ⊕ Y` glued by the metric coupling `f`.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper no. 14,
  (6), p. 4, and Lemma 4.1, pp. 6–7.
* G. Miermont, *Tessellations of random maps of arbitrary genus*, Ann. Sci. Éc. Norm. Supér. 42
  (2009), 725–781, §6.2.
* A. Greven, P. Pfaffelhuber and A. Winter, *Convergence in distribution of random metric measure
  spaces (Λ-coalescent measure trees)*, Probab. Theory Related Fields 145 (2009), 285–322,
  Remark 5.2 (ii), for the same reduction to the disjoint union in the Gromov–Prokhorov case.
* random-trees-lean v1.0.1, `BGW/MetricMeasure/GromovHausdorffProkhorov.lean` (`ghpCosts`,
  `ghpDistance_le_of_isometries`), where the same cost is computed in arbitrary ambient metric
  spaces with real-valued distances.
-/

public section

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

universe u v w

namespace TauCeti

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- The **Gromov–Hausdorff–Prokhorov cost** of a metric coupling `f` of `X` and `Y`: in the
disjoint union `X ⊕ Y` glued by `f`, the Hausdorff edistance between the two whole carriers plus
the Lévy–Prokhorov edistance between the copies of `μ` and `ν`. -/
def ghpCost [PseudoEMetricSpace X] [MeasurableSpace X] [PseudoEMetricSpace Y] [MeasurableSpace Y]
    {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f) (μ : Measure X) (ν : Measure Y) : ℝ≥0∞ :=
  letI := hf.pseudoEMetricSpace
  hausdorffEDist (range (Sum.inl : X → X ⊕ Y)) (range Sum.inr) +
    levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr)

/-- The defining formula for `ghpCost`. -/
theorem ghpCost_def [PseudoEMetricSpace X] [MeasurableSpace X] [PseudoEMetricSpace Y]
    [MeasurableSpace Y] {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f) (μ : Measure X)
    (ν : Measure Y) :
    ghpCost hf μ ν =
      letI := hf.pseudoEMetricSpace
      hausdorffEDist (range (Sum.inl : X → X ⊕ Y)) (range Sum.inr) +
        levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr) :=
  (rfl)

/-- **The Hausdorff term of a metric coupling.** In `X ⊕ Y` glued by `f`, the Hausdorff edistance
between the two carriers is `max (⨆ x, ⨅ y, f x y) (⨆ y, ⨅ x, f x y)`. -/
theorem IsMetricCoupling.hausdorffEDist_range_inl_inr [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f) :
    letI := hf.pseudoEMetricSpace
    hausdorffEDist (range (Sum.inl : X → X ⊕ Y)) (range Sum.inr) =
      max (⨆ x, ⨅ y, f x y) (⨆ y, ⨅ x, f x y) := by
  let := hf.pseudoEMetricSpace
  rw [hausdorffEDist_range_eq_max]
  simp only [hf.pseudoEMetricSpace_edist_inl_inr]

/-- **Common isometric embeddings.** Isometric embeddings `T` and `S` into a common space whose
open sets are measurable induce a metric coupling whose cost is at most the Hausdorff edistance of
the images plus the Lévy–Prokhorov edistance of the pushed measures, for a.e.-measurable `T`
and `S`. -/
theorem ghpCost_of_isometry_le [PseudoEMetricSpace X] [MeasurableSpace X] [PseudoEMetricSpace Y]
    [MeasurableSpace Y] [PseudoEMetricSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {T : X → Z} {S : Y → Z} (hT : Isometry T) (hS : Isometry S) {μ : Measure X} {ν : Measure Y}
    (hTm : AEMeasurable T μ) (hSm : AEMeasurable S ν) :
    ghpCost (IsMetricCoupling.of_isometry hT hS) μ ν ≤
      hausdorffEDist (range T) (range S) + levyProkhorovEDist (μ.map T) (ν.map S) := by
  rw [ghpCost_def]
  refine add_le_add ?_ ?_
  · rw [IsMetricCoupling.hausdorffEDist_range_inl_inr, hausdorffEDist_range_eq_max]
  · refine le_of_forall_gt_imp_ge_of_dense fun δ hδ ↦
      levyProkhorovEDist_map_inl_inr_le_of_isMetricCoupling (IsMetricCoupling.of_isometry hT hS)
        (fun A _ ↦ measure_le_of_levyProkhorovEDist_map_lt hTm hSm hδ A) fun C _ ↦ ?_
    rw [levyProkhorovEDist_comm] at hδ
    refine (measure_le_of_levyProkhorovEDist_map_lt hSm hTm hδ C).trans
      (add_le_add_left (measure_mono ?_) _)
    rintro x ⟨y, hy, hxy⟩
    exact ⟨y, hy, edist_comm (S y) (T x) ▸ hxy⟩

/-- For the coupling of `X` with itself by its own distance, the Hausdorff term vanishes and the
cost is the Lévy–Prokhorov edistance of the two measures. -/
theorem ghpCost_isMetricCoupling_edist [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) :
    ghpCost (isMetricCoupling_edist (X := X)) μ ν = levyProkhorovEDist μ ν := by
  let := (isMetricCoupling_edist (X := X)).pseudoEMetricSpace
  rw [ghpCost_def]
  have hH : hausdorffEDist (range (Sum.inl : X → X ⊕ X)) (range Sum.inr) = 0 := by
    rw [IsMetricCoupling.hausdorffEDist_range_inl_inr]
    apply max_eq_zero.2
    constructor <;> simp only [ENNReal.iSup_eq_zero] <;> intro x
    · exact nonpos_iff_eq_zero.mp ((iInf_le _ x).trans_eq (edist_self x))
    · exact nonpos_iff_eq_zero.mp ((iInf_le _ x).trans_eq (edist_self x))
  rw [hH, zero_add]
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun δ hδ ↦ ?_
    rcases eq_or_ne δ ∞ with rfl | hδtop
    · exact le_top
    have hsub (A : Set X) : thickening δ.toReal A ⊆ {y | ∃ x ∈ A, edist y x < δ} := by
      intro y hy
      rwa [mem_thickening_iff_exists_edist_lt, ENNReal.ofReal_toReal hδtop] at hy
    refine levyProkhorovEDist_map_inl_inr_le_of_isMetricCoupling isMetricCoupling_edist
      (fun A hA ↦ ?_)
      fun C hC ↦ (right_measure_le_of_levyProkhorovEDist_lt hδ hC).trans
        (add_le_add_left (measure_mono (hsub C)) _)
    simpa only [edist_comm] using (left_measure_le_of_levyProkhorovEDist_lt hδ hA).trans
      (add_le_add_left (measure_mono (hsub A)) _)
  · refine levyProkhorovEDist_le_of_forall μ ν _ fun ε B hδε _hε hB ↦ ⟨?_, ?_⟩
    · have h := left_measure_le_of_levyProkhorovEDist_lt hδε (hB.inl_image (β := X))
      rw [MeasurableEmbedding.inl.map_apply, MeasurableEmbedding.inr.map_apply,
        Sum.inl_injective.preimage_image] at h
      refine h.trans (add_le_add_left (measure_mono ?_) _)
      intro x hx
      rw [mem_preimage, mem_thickening_iff_exists_edist_lt] at hx
      obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := hx
      rw [mem_thickening_iff_exists_edist_lt]
      refine ⟨y, hy, ?_⟩
      rw [(isMetricCoupling_edist (X := X)).pseudoEMetricSpace_edist_inr_inl] at hxy
      rwa [edist_comm]
    · have h := right_measure_le_of_levyProkhorovEDist_lt hδε (hB.inr_image (α := X))
      rw [MeasurableEmbedding.inl.map_apply, MeasurableEmbedding.inr.map_apply,
        Sum.inr_injective.preimage_image] at h
      refine h.trans (add_le_add_left (measure_mono ?_) _)
      intro x hx
      rw [mem_preimage, mem_thickening_iff_exists_edist_lt] at hx
      obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := hx
      rw [mem_thickening_iff_exists_edist_lt]
      rw [(isMetricCoupling_edist (X := X)).pseudoEMetricSpace_edist_inl_inr] at hxy
      exact ⟨y, hy, hxy⟩

end TauCeti
