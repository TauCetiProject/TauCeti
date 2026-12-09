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
* Gluing two couplings along a middle space whose open sets are measurable has cost at most the
  sum of their costs (`TauCeti.ghpCost_comp_le`).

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
  · exact levyProkhorovEDist_map_inl_inr_le_of_isometry hT hS hTm hSm

/-- For the coupling of `X` with itself by its own distance, the Hausdorff term vanishes and the
cost is the Lévy–Prokhorov edistance of the two measures. -/
@[simp]
theorem ghpCost_isMetricCoupling_edist [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) :
    ghpCost (isMetricCoupling_edist (X := X)) μ ν = levyProkhorovEDist μ ν := by
  let := (isMetricCoupling_edist (X := X)).pseudoEMetricSpace
  rw [ghpCost_def]
  have hH : hausdorffEDist (range (Sum.inl : X → X ⊕ X)) (range Sum.inr) = 0 := by
    rw [IsMetricCoupling.hausdorffEDist_range_inl_inr]
    apply max_eq_zero.2
    constructor <;> simp only [ENNReal.iSup_eq_zero] <;> intro x <;>
      exact nonpos_iff_eq_zero.mp ((iInf_le _ x).trans_eq (edist_self x))
  rw [hH, zero_add, levyProkhorovEDist_map_inl_inr_isMetricCoupling_edist]

/-- The cross infima and suprema giving the Hausdorff term of a composite coupling are at most
the sum of those for the two couplings. -/
private theorem max_iSup_iInf_comp_le {f : X → Y → ℝ≥0∞} {g : Y → Z → ℝ≥0∞} :
    max (⨆ x, ⨅ z, ⨅ y, f x y + g y z) (⨆ z, ⨅ x, ⨅ y, f x y + g y z) ≤
      max (⨆ x, ⨅ y, f x y) (⨆ y, ⨅ x, f x y) +
        max (⨆ y, ⨅ z, g y z) (⨆ z, ⨅ y, g y z) := by
  refine max_le (iSup_le fun x ↦ ?_) (iSup_le fun z ↦ ?_)
  · calc
      ⨅ z, ⨅ y, f x y + g y z = ⨅ y, ⨅ z, f x y + g y z := iInf_comm
      _ = ⨅ y, f x y + ⨅ z, g y z := by simp only [ENNReal.add_iInf]
      _ ≤ ⨅ y, f x y + max (⨆ y, ⨅ z, g y z) (⨆ z, ⨅ y, g y z) := by
        gcongr with y
        exact (le_iSup (fun y ↦ ⨅ z, g y z) y).trans (le_max_left _ _)
      _ = (⨅ y, f x y) + max (⨆ y, ⨅ z, g y z) (⨆ z, ⨅ y, g y z) :=
        ENNReal.iInf_add.symm
      _ ≤ _ := add_le_add_left ((le_iSup (fun x ↦ ⨅ y, f x y) x).trans (le_max_left _ _)) _
  · calc
      ⨅ x, ⨅ y, f x y + g y z = ⨅ y, ⨅ x, f x y + g y z := iInf_comm
      _ = ⨅ y, (⨅ x, f x y) + g y z := by simp only [ENNReal.iInf_add]
      _ ≤ ⨅ y, max (⨆ x, ⨅ y, f x y) (⨆ y, ⨅ x, f x y) + g y z := by
        gcongr with y
        exact (le_iSup (fun y ↦ ⨅ x, f x y) y).trans (le_max_right _ _)
      _ = max (⨆ x, ⨅ y, f x y) (⨆ y, ⨅ x, f x y) + ⨅ y, g y z :=
        ENNReal.add_iInf.symm
      _ ≤ _ := add_le_add_right ((le_iSup (fun z ↦ ⨅ y, g y z) z).trans (le_max_right _ _)) _

/-- The Lévy–Prokhorov term of a composition of metric couplings is at most the sum of the two
Lévy–Prokhorov terms, when open sets of the middle space are measurable. -/
private theorem levyProkhorovEDist_map_inl_inr_comp_le [PseudoEMetricSpace X]
    [MeasurableSpace X] [PseudoEMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [PseudoEMetricSpace Z] [MeasurableSpace Z] {f : X → Y → ℝ≥0∞} {g : Y → Z → ℝ≥0∞}
    (hf : IsMetricCoupling f) (hg : IsMetricCoupling g) (μ : Measure X) (ν : Measure Y)
    (ρ : Measure Z) :
    letI := (hf.comp hg).pseudoEMetricSpace
    levyProkhorovEDist (μ.map Sum.inl) (ρ.map Sum.inr) ≤
      (letI := hf.pseudoEMetricSpace;
        levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr)) +
      (letI := hg.pseudoEMetricSpace;
        levyProkhorovEDist (ν.map Sum.inl) (ρ.map Sum.inr)) := by
  let := (hf.comp hg).pseudoEMetricSpace
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt ↦ ?_
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos (by exact_mod_cast hε.ne')
  have h₁ := ENNReal.lt_add_right (ENNReal.add_lt_top.1 hlt).1.ne hε2.ne'
  have h₂ := ENNReal.lt_add_right (ENNReal.add_lt_top.1 hlt).2.ne hε2.ne'
  obtain ⟨hf₁, hf₂⟩ := measure_le_of_levyProkhorovEDist_map_inl_inr_lt hf h₁
  obtain ⟨hg₁, hg₂⟩ := measure_le_of_levyProkhorovEDist_map_inl_inr_lt hg h₂
  obtain ⟨h₁, h₂⟩ := hf.measure_le_comp hg hf₁ hf₂ hg₁ hg₂
  calc
    levyProkhorovEDist (μ.map Sum.inl) (ρ.map Sum.inr)
        ≤ (letI := hf.pseudoEMetricSpace;
            levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr) + ε / 2) +
          (letI := hg.pseudoEMetricSpace;
            levyProkhorovEDist (ν.map Sum.inl) (ρ.map Sum.inr) + ε / 2) :=
      levyProkhorovEDist_map_inl_inr_le_of_isMetricCoupling (hf.comp hg) h₁ h₂
    _ = (letI := hf.pseudoEMetricSpace;
          levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr)) +
        (letI := hg.pseudoEMetricSpace;
          levyProkhorovEDist (ν.map Sum.inl) (ρ.map Sum.inr)) + ε := by
      rw [add_add_add_comm, ENNReal.add_halves]

/-- Gluing two metric couplings along a middle space whose open sets are measurable has
Gromov–Hausdorff–Prokhorov cost at most the sum of their costs (Abraham–Delmas–Hoscheit, Lemma
4.2, (12), p. 7). -/
theorem ghpCost_comp_le [PseudoEMetricSpace X] [MeasurableSpace X] [PseudoEMetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [PseudoEMetricSpace Z] [MeasurableSpace Z]
    {f : X → Y → ℝ≥0∞} {g : Y → Z → ℝ≥0∞} (hf : IsMetricCoupling f)
    (hg : IsMetricCoupling g) (μ : Measure X) (ν : Measure Y) (ρ : Measure Z) :
    ghpCost (hf.comp hg) μ ρ ≤ ghpCost hf μ ν + ghpCost hg ν ρ := by
  rw [ghpCost_def, ghpCost_def, ghpCost_def,
    IsMetricCoupling.hausdorffEDist_range_inl_inr,
    IsMetricCoupling.hausdorffEDist_range_inl_inr,
    IsMetricCoupling.hausdorffEDist_range_inl_inr]
  exact add_le_add (max_iSup_iInf_comp_le (f := f) (g := g))
    (levyProkhorovEDist_map_inl_inr_comp_le hf hg μ ν ρ) |>.trans_eq (add_add_add_comm _ _ _ _)

end TauCeti
