/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovProkhorov
import TauCeti.MeasureTheory.MeasurableSpace.Sum
import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric.Dirac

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

* For Dirac measures, the measure term is the cross distance of the two atoms truncated at one
  (`TauCeti.ghpCost_dirac_dirac`; `TauCeti.ghpCost_dirac_dirac_le` for the upper bound, without
  measurability assumptions).
* The cost bounds the cross distance from each point to the other space
  (`TauCeti.IsMetricCoupling.iInf_right_le_ghpCost` and
  `TauCeti.IsMetricCoupling.iInf_left_le_ghpCost`).
* Between pseudometric spaces, a coupling of finite cost has only finite cross distances
  (`TauCeti.IsMetricCoupling.ne_top_of_ghpCost_ne_top`).
* The Hausdorff term of a composite coupling is at most the sum of those for the two couplings
  (`TauCeti.IsMetricCoupling.hausdorffEDist_comp_le`), and, when the open sets of the middle
  space are measurable, its Lévy–Prokhorov term is at most the sum of the two Lévy–Prokhorov
  terms (`TauCeti.IsMetricCoupling.levyProkhorovEDist_map_inl_inr_comp_le`).
* Isometric embeddings `T`, `S` into any common space with measurable open sets induce a metric
  coupling whose cost is the cost computed in that space
  (`TauCeti.ghpCost_of_isometry`), so allowing arbitrary common spaces would not lower the
  infimum of the costs (Abraham–Delmas–Hoscheit, Lemma 4.1).
* A map moving almost every point by at most `δ` across a coupling moves the measure at cost at
  most the Hausdorff term of the coupling plus `δ` (`TauCeti.IsMetricCoupling.ghpCost_map_le`).
* For the coupling of a space with itself by its own distance, the cost is the Lévy–Prokhorov
  edistance (`TauCeti.ghpCost_isMetricCoupling_edist`).
* Exchanging the two spaces does not change the cost (`TauCeti.ghpCost_swap`), and placing two
  nonempty spaces with measures of equal mass at a constant distance `c`, at least half of each
  diameter, costs at most `2 * c` (`TauCeti.ghpCost_isMetricCoupling_const_le`).
* An isometric bijection pushing one measure to the other induces a coupling of cost `0`
  (`IsometryEquiv.ghpCost_eq_zero`), and gluing two spaces with unit point masses at the two atoms
  costs the larger of the two radii about the atoms
  (`TauCeti.ghpCost_isMetricCoupling_edist_add_edist_dirac`).
* Gluing two couplings along a middle space whose open sets are measurable has cost at most the
  sum of their costs (`TauCeti.ghpCost_comp_le`).

## Main definitions

* `TauCeti.ghpCost hf μ ν`: the Hausdorff edistance of the two carriers plus the Lévy–Prokhorov
  edistance of the two measures, in `X ⊕ Y` glued by the metric coupling `f`.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper
  no. 14; read in arXiv:1202.5464v1, whose page and equation numbers are used here:
  (6), p. 4, Lemma 4.1, pp. 6–7, and Lemma 4.2, (12), p. 7, for
  `TauCeti.ghpCost_comp_le`.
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

/-- For Dirac laws the measure term in a metric coupling is at most the cross distance of the two
atoms truncated at one, whatever the σ-algebras. -/
theorem ghpCost_dirac_dirac_le [PseudoEMetricSpace X] [MeasurableSpace X] [PseudoEMetricSpace Y]
    [MeasurableSpace Y] {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f) (x : X) (y : Y) :
    ghpCost hf (Measure.dirac x) (Measure.dirac y) ≤
      letI := hf.pseudoEMetricSpace
      hausdorffEDist (range (Sum.inl : X → X ⊕ Y)) (range Sum.inr) + min (f x y) 1 := by
  let := hf.pseudoEMetricSpace
  rw [ghpCost_def, Measure.map_dirac' measurable_inl, Measure.map_dirac' measurable_inr,
    ← hf.pseudoEMetricSpace_edist_inl_inr]
  gcongr
  exact levyProkhorovEDist_dirac_dirac_le _ _

/-- For Dirac laws the measure term in a metric coupling is the cross distance of the two
atoms truncated at one. -/
theorem ghpCost_dirac_dirac [PseudoEMetricSpace X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] {f : X → Y → ℝ≥0∞}
    (hf : IsMetricCoupling f) (x : X) (y : Y) :
    ghpCost hf (Measure.dirac x) (Measure.dirac y) =
      letI := hf.pseudoEMetricSpace
      hausdorffEDist (range (Sum.inl : X → X ⊕ Y)) (range Sum.inr) + min (f x y) 1 := by
  let := hf.pseudoEMetricSpace
  rw [ghpCost_def, Measure.map_dirac, Measure.map_dirac, levyProkhorovEDist_dirac_dirac,
    hf.pseudoEMetricSpace_edist_inl_inr]

/-- The cross distance from a point of `X` to `Y` is at most the cost: it is at most the Hausdorff
term. -/
theorem IsMetricCoupling.iInf_right_le_ghpCost [PseudoEMetricSpace X] [MeasurableSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y] {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f)
    (μ : Measure X) (ν : Measure Y) (x : X) : ⨅ y, f x y ≤ ghpCost hf μ ν := by
  rw [ghpCost_def]
  exact (hf.iInf_right_le_hausdorffEDist x).trans le_self_add

/-- The cross distance from a point of `Y` to `X` is at most the cost: it is at most the Hausdorff
term. -/
theorem IsMetricCoupling.iInf_left_le_ghpCost [PseudoEMetricSpace X] [MeasurableSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y] {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f)
    (μ : Measure X) (ν : Measure Y) (y : Y) : ⨅ x, f x y ≤ ghpCost hf μ ν := by
  rw [ghpCost_def]
  exact (hf.iInf_left_le_hausdorffEDist y).trans le_self_add

/-- **A coupling of finite cost has finite cross distances.** Between pseudometric spaces, a
finite cost forces a finite Hausdorff term, hence a finite cross distance from each point of `X`,
hence, by the triangle inequality, only finite cross distances. -/
theorem IsMetricCoupling.ne_top_of_ghpCost_ne_top [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f)
    {μ : Measure X} {ν : Measure Y} (h : ghpCost hf μ ν ≠ ∞) (x : X) (y : Y) : f x y ≠ ∞ := by
  obtain ⟨y₀, hy₀⟩ := iInf_lt_iff.1 <|
    (hf.iInf_right_le_ghpCost μ ν x).trans_lt (lt_top_iff_ne_top.2 h)
  exact (hf.ne_top_iff (edist_ne_top x x) (edist_ne_top y₀ y)).2 hy₀.ne

/-- **Common isometric embeddings.** Isometric embeddings `T` and `S` into a common space whose
open sets are measurable induce a metric coupling whose cost is the Hausdorff edistance of the
images plus the Lévy–Prokhorov edistance of the pushed measures, for a.e.-measurable `T` and
`S`. -/
theorem ghpCost_of_isometry [PseudoEMetricSpace X] [MeasurableSpace X] [PseudoEMetricSpace Y]
    [MeasurableSpace Y] [PseudoEMetricSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {T : X → Z} {S : Y → Z} (hT : Isometry T) (hS : Isometry S) {μ : Measure X} {ν : Measure Y}
    (hTm : AEMeasurable T μ) (hSm : AEMeasurable S ν) :
    ghpCost (IsMetricCoupling.of_isometry hT hS) μ ν =
      hausdorffEDist (range T) (range S) + levyProkhorovEDist (μ.map T) (ν.map S) := by
  rw [ghpCost_def, IsMetricCoupling.hausdorffEDist_range_inl_inr, hausdorffEDist_range_eq_max,
    levyProkhorovEDist_map_inl_inr_of_isometry hT hS hTm hSm]

/-- If `T` sends almost every point to a point at cross distance at most `δ`, then the metric
coupling compares a measure with its image under `T` at cost at most its Hausdorff term plus
`δ`. -/
theorem IsMetricCoupling.ghpCost_map_le [PseudoEMetricSpace X] [MeasurableSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y] {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f)
    {μ : Measure X} {T : X → Y} (hT : AEMeasurable T μ) {δ : ℝ≥0∞}
    (h : ∀ᵐ x ∂μ, f x (T x) ≤ δ) :
    ghpCost hf μ (μ.map T) ≤
      @hausdorffEDist (X ⊕ Y) hf.pseudoEMetricSpace (range Sum.inl) (range Sum.inr) + δ := by
  let := hf.pseudoEMetricSpace
  rw [ghpCost_def, AEMeasurable.map_map_of_aemeasurable measurable_inr.aemeasurable hT]
  gcongr
  refine μ.levyProkhorovEDist_map_le_of_edist_le measurable_inl.aemeasurable
    (measurable_inr.comp_aemeasurable hT) ?_
  simpa only [Function.comp_apply, hf.pseudoEMetricSpace_edist_inl_inr] using h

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

/-- Exchanging the two spaces does not change the cost. -/
@[simp]
theorem ghpCost_swap [PseudoEMetricSpace X] [MeasurableSpace X] [PseudoEMetricSpace Y]
    [MeasurableSpace Y] {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f) (μ : Measure X)
    (ν : Measure Y) : ghpCost hf.swap ν μ = ghpCost hf μ ν := by
  rw [ghpCost_def, ghpCost_def, levyProkhorovEDist_map_inl_inr_swap,
    IsMetricCoupling.hausdorffEDist_range_inl_inr, IsMetricCoupling.hausdorffEDist_range_inl_inr,
    max_comm]

/-- **Two spaces placed at a constant distance.** For the constant coupling `c` of two nonempty
spaces of diameters at most `2 * c` carrying measures of equal total mass, the Hausdorff term is
`c` and the Lévy–Prokhorov term is at most `c`, so the cost is at most `2 * c`. -/
theorem ghpCost_isMetricCoupling_const_le [PseudoEMetricSpace X] [MeasurableSpace X] [Nonempty X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y] [Nonempty Y] {c : ℝ≥0∞}
    (hX : ediam (univ : Set X) ≤ 2 * c) (hY : ediam (univ : Set Y) ≤ 2 * c) {μ : Measure X}
    {ν : Measure Y} (h : μ univ = ν univ) :
    ghpCost (isMetricCoupling_const hX hY) μ ν ≤ 2 * c := by
  rw [ghpCost_def, IsMetricCoupling.hausdorffEDist_range_inl_inr, two_mul]
  simp only [iInf_const, iSup_const, max_self]
  gcongr
  refine le_of_forall_gt_imp_ge_of_dense fun δ hδ ↦
    levyProkhorovEDist_map_inl_inr_le_of_isMetricCoupling (isMetricCoupling_const hX hY)
      (fun A _ ↦ ?_) fun C _ ↦ ?_
  · rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    refine (measure_mono (subset_univ A)).trans (h.trans_le ((measure_mono ?_).trans le_self_add))
    exact fun _ _ ↦ ⟨x, hx, hδ⟩
  · rcases C.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · simp
    refine (measure_mono (subset_univ C)).trans
      (h.symm.trans_le ((measure_mono ?_).trans le_self_add))
    exact fun _ _ ↦ ⟨y, hy, hδ⟩

/-- **A measure-preserving isometry of the whole carriers has cost zero**: an isometric bijection
`e` of `X` onto `Y` pushing `μ` to `ν` places each `x` on top of `e x`. The σ-algebras need not
contain the open sets. -/
theorem _root_.IsometryEquiv.ghpCost_eq_zero [PseudoEMetricSpace X] [MeasurableSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y] (e : X ≃ᵢ Y) {μ : Measure X} {ν : Measure Y}
    (he : MeasurePreserving e μ ν) :
    ghpCost (IsMetricCoupling.of_isometry e.isometry isometry_id) μ ν = 0 := by
  have hf := IsMetricCoupling.of_isometry e.isometry (isometry_id (X := Y))
  let := hf.pseudoEMetricSpace
  have hLP : levyProkhorovEDist (μ.map (Sum.inl : X → X ⊕ Y)) (ν.map Sum.inr) = 0 := by
    rw [← he.map_eq, Measure.map_map measurable_inr he.measurable]
    exact nonpos_iff_eq_zero.1 <| μ.levyProkhorovEDist_map_le_of_edist_le
      measurable_inl.aemeasurable (measurable_inr.comp he.measurable).aemeasurable
      (.of_forall fun x ↦ by simp)
  rw [ghpCost_def, hLP, add_zero, IsMetricCoupling.hausdorffEDist_range_inl_inr,
    ← hausdorffEDist_range_eq_max, e.surjective.range_eq, range_id, hausdorffEDist_self]

/-- **Gluing two point masses at their atoms.** When `X` and `Y` carry unit masses at `x₀` and
`y₀` and are glued at these two points, the Lévy–Prokhorov term vanishes and the cost is the larger
of the radii of `X` about `x₀` and of `Y` about `y₀`. -/
@[simp]
theorem ghpCost_isMetricCoupling_edist_add_edist_dirac [PseudoEMetricSpace X] [MeasurableSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y] (x₀ : X) (y₀ : Y) :
    ghpCost (isMetricCoupling_edist_add_edist x₀ y₀) (.dirac x₀) (.dirac y₀) =
      max (⨆ x, edist x₀ x) (⨆ y, edist y₀ y) := by
  have hf := isMetricCoupling_edist_add_edist x₀ y₀
  let := hf.pseudoEMetricSpace
  have hLP : levyProkhorovEDist ((Measure.dirac x₀).map (Sum.inl : X → X ⊕ Y))
      ((Measure.dirac y₀).map Sum.inr) = 0 := by
    rw [Measure.map_dirac' measurable_inl, Measure.map_dirac' measurable_inr]
    -- Both point masses are images of the unit mass on a point.
    simpa using (Measure.dirac ()).levyProkhorovEDist_map_le_of_edist_le
      (F := fun _ ↦ (Sum.inl x₀ : X ⊕ Y)) (G := fun _ ↦ .inr y₀) (δ := 0)
      measurable_const.aemeasurable measurable_const.aemeasurable (.of_forall fun _ ↦ by simp)
  have hX (x : X) : ⨅ y, edist x₀ x + edist y₀ y = edist x₀ x :=
    le_antisymm (iInf_le_of_le y₀ (by simp)) (le_iInf fun _ ↦ le_self_add)
  have hY (y : Y) : ⨅ x, edist x₀ x + edist y₀ y = edist y₀ y :=
    le_antisymm (iInf_le_of_le x₀ (by simp)) (le_iInf fun _ ↦ le_add_self)
  rw [ghpCost_def, hLP, add_zero, IsMetricCoupling.hausdorffEDist_range_inl_inr]
  simp only [hX, hY]

/-- Gluing two metric couplings along a middle space whose open sets are measurable has
Gromov–Hausdorff–Prokhorov cost at most the sum of their costs
(Abraham–Delmas–Hoscheit, arXiv:1202.5464v1, Lemma 4.2, (12), p. 7). -/
theorem ghpCost_comp_le [PseudoEMetricSpace X] [MeasurableSpace X] [PseudoEMetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [PseudoEMetricSpace Z] [MeasurableSpace Z]
    {f : X → Y → ℝ≥0∞} {g : Y → Z → ℝ≥0∞} (hf : IsMetricCoupling f)
    (hg : IsMetricCoupling g) (μ : Measure X) (ν : Measure Y) (ρ : Measure Z) :
    ghpCost (hf.comp hg) μ ρ ≤ ghpCost hf μ ν + ghpCost hg ν ρ := by
  simp only [ghpCost_def]
  exact add_le_add (hf.hausdorffEDist_comp_le hg)
    (hf.levyProkhorovEDist_map_inl_inr_comp_le hg μ ν ρ) |>.trans_eq (add_add_add_comm _ _ _ _)

end TauCeti
