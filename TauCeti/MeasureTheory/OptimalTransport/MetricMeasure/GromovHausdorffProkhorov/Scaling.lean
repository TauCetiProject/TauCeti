/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Distance

import TauCeti.Topology.EMetricSpace.Basic
import TauCeti.Topology.EMetricSpace.MetricCoupling.Infimum

/-!
# Scaling and the Gromov–Hausdorff–Prokhorov distance

Multiplying all distances of a space by a factor `a`, and keeping its measure, is described here by
an a.e.-measurable map `g : X → X'` with dense range and `edist (g x) (g x') = a * edist x x'`: the
scaled space is `X'` with the measure `μ.map g`. If `g` is onto, then among metric spaces with their
Borel σ-algebras the measured-isometry class of `X'` does not depend on the choice of `X'` and `g`,
by `TauCeti.AreMeasuredIsometric.map_of_edist_eq_mul`. For a subset of a real normed space and
`a ≥ 0` one can take `x ↦ a • x` onto the dilated set. The factor `a = 0` is allowed, and puts all
points at distance `0`.

* Scaling two spaces by the same factor `a` multiplies their distance by at most `max a 1`
  (`DenseRange.ghpEDist_map_map_le_max_mul_of_edist_eq_mul`). For `0 < a < 1` this constant cannot
  be lowered: scaling shrinks the Hausdorff term, but not the masses that enter the Lévy–Prokhorov
  term, and `TauCeti.ghpEDist_dirac_smul_dirac_add_smul_dirac` gives pairs of spaces whose distance
  does not change.
* Scaling one space by two factors `a` and `b` gives spaces at distance at most `|a - b|` times its
  diameter (`DenseRange.ghpEDist_map_map_le_edist_mul_ediam`): each point is matched with itself.
  This is a case of a bound for two maps with dense ranges from one measured space that induce
  nearly the same distances (`DenseRange.exists_ghpCost_map_map_le`).

These bounds are proved for metric couplings whose cross distances are known at the matched points
(`TauCeti.exists_ghpCost_map_map_le_max_mul_of_edist_eq_mul`,
`DenseRange.exists_ghpCost_map_map_le`, `DenseRange.exists_ghpCost_map_map_le_edist_mul_ediam`), so
that they also control the distance between two distinguished points. The versions for the real
distance are `DenseRange.ghpDist_map_map_le_max_mul_of_dist_eq_mul` and
`DenseRange.ghpDist_map_map_le_abs_sub_mul_diam`.
-/

public section

open MeasureTheory Set Metric TauCeti
open scoped ENNReal NNReal

section PseudoEMetric

variable {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y] [PseudoEMetricSpace X']
  [MeasurableSpace X'] [PseudoEMetricSpace Y'] [MeasurableSpace Y']

/-- **Scaling a coupling.** If the a.e.-measurable maps `g` and `h` have dense ranges and multiply
all distances by `a`, then a metric coupling `f` of `X` and `Y` gives a metric coupling of the
scaled spaces whose cross distances are `a` times those of `f` and whose cost is at most `max a 1`
times that of `f`. -/
theorem TauCeti.exists_ghpCost_map_map_le_max_mul_of_edist_eq_mul [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {f : X → Y → ℝ≥0∞}
    (hf : IsMetricCoupling f) {a : ℝ≥0} {g : X → X'} {h : Y → Y'} (hg : DenseRange g)
    (hh : DenseRange h) {μ : Measure X} {ν : Measure Y} (hgm : AEMeasurable g μ)
    (hhm : AEMeasurable h ν)
    (hga : ∀ x x', edist (g x) (g x') = a * edist x x')
    (hha : ∀ y y', edist (h y) (h y') = a * edist y y') :
    ∃ (f' : X' → Y' → ℝ≥0∞) (hf' : IsMetricCoupling f'), (∀ x y, f' (g x) (h y) = a * f x y) ∧
      ghpCost hf' (μ.map g) (ν.map h) ≤ max (a : ℝ≥0∞) 1 * ghpCost hf μ ν := by
  obtain ⟨f', hf', hff'⟩ := hf.exists_forall_apply_eq_mul hga hha
  refine ⟨f', hf', hff', ?_⟩
  let _ := hf.pseudoEMetricSpace
  let _ := hf'.pseudoEMetricSpace
  -- Both terms of the cost are transported by one Lipschitz map of the glued spaces.
  have hT : LipschitzWith a (Sum.map g h) := by
    rintro (x | y) (x' | y')
    · simpa only [Sum.map_inl, hf.pseudoEMetricSpace_edist_inl_inl,
        hf'.pseudoEMetricSpace_edist_inl_inl] using (hga x x').le
    · simpa only [Sum.map_inl, Sum.map_inr, hf.pseudoEMetricSpace_edist_inl_inr,
        hf'.pseudoEMetricSpace_edist_inl_inr] using (hff' x y').le
    · simpa only [Sum.map_inl, Sum.map_inr, hf.pseudoEMetricSpace_edist_inr_inl,
        hf'.pseudoEMetricSpace_edist_inr_inl] using (hff' x' y).le
    · simpa only [Sum.map_inr, hf.pseudoEMetricSpace_edist_inr_inr,
        hf'.pseudoEMetricSpace_edist_inr_inr] using (hha y y').le
  have hinl : (Sum.inl : X' → X' ⊕ Y') ∘ g = Sum.map g h ∘ Sum.inl :=
    funext fun x ↦ (Sum.map_inl g h x).symm
  have hinr : (Sum.inr : Y' → X' ⊕ Y') ∘ h = Sum.map g h ∘ Sum.inr :=
    funext fun y ↦ (Sum.map_inr g h y).symm
  have hTμ : AEMeasurable (Sum.map g h) (μ.map Sum.inl) :=
    MeasurableEmbedding.inl.aemeasurable_map_iff.2 (hinl ▸ measurable_inl.comp_aemeasurable hgm)
  have hTν : AEMeasurable (Sum.map g h) (ν.map Sum.inr) :=
    MeasurableEmbedding.inr.aemeasurable_map_iff.2 (hinr ▸ measurable_inr.comp_aemeasurable hhm)
  have hμ : (μ.map g).map Sum.inl = (μ.map Sum.inl).map (Sum.map g h) := by
    rw [measurable_inl.aemeasurable.map_map_of_aemeasurable hgm, hinl,
      hTμ.map_map_of_aemeasurable measurable_inl.aemeasurable]
  have hν : (ν.map h).map Sum.inr = (ν.map Sum.inr).map (Sum.map g h) := by
    rw [measurable_inr.aemeasurable.map_map_of_aemeasurable hhm, hinr,
      hTν.map_map_of_aemeasurable measurable_inr.aemeasurable]
  rw [ghpCost_def, ghpCost_def, mul_add, hμ, hν,
    ← hg.hausdorffEDist_range_comp hh hf'.isometry_inl.continuous hf'.isometry_inr.continuous,
    hinl, hinr, range_comp, range_comp]
  refine add_le_add ?_ (hT.levyProkhorovEDist_map_le hTμ hTν)
  simpa using (hT.weaken (le_max_left a 1)).hausdorffEDist_image_le (by positivity) _ _

namespace DenseRange

/-- **Scaling two spaces by one factor.** If the a.e.-measurable maps `g` and `h` have dense
ranges and multiply all distances by `a`, then the Gromov–Hausdorff–Prokhorov distance of the images
of `μ` and `ν` is at most `max a 1` times that of `μ` and `ν`. -/
theorem ghpEDist_map_map_le_max_mul_of_edist_eq_mul [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {a : ℝ≥0} {g : X → X'} {h : Y → Y'}
    (hg : DenseRange g) (hh : DenseRange h) {μ : Measure X} {ν : Measure Y}
    (hgm : AEMeasurable g μ) (hhm : AEMeasurable h ν)
    (hga : ∀ x x', edist (g x) (g x') = a * edist x x')
    (hha : ∀ y y', edist (h y) (h y') = a * edist y y') :
    ghpEDist (μ.map g) (ν.map h) ≤ max (a : ℝ≥0∞) 1 * ghpEDist μ ν := by
  refine (ENNReal.div_le_iff' (by positivity) (by finiteness)).1 (le_ghpEDist_iff.2 fun f hf ↦ ?_)
  obtain ⟨f', hf', -, hcost⟩ :=
    exists_ghpCost_map_map_le_max_mul_of_edist_eq_mul hf hg hh hgm hhm hga hha
  exact ENNReal.div_le_of_le_mul' ((ghpEDist_le_ghpCost hf' _ _).trans hcost)

/-- **Two dense parametrizations, coupled along their source.** Let the a.e.-measurable maps `g` and
`h` from one measured space have dense ranges, and let the distances they induce on the source
differ by at most `2 * η`. Then some metric coupling of the two targets places `g x` at distance `η`
from `h x` for every `x`, and has cost at most `2 * η` for the two images of the measure. -/
theorem exists_ghpCost_map_map_le {g : X → X'} {h : X → Y'} (hg : DenseRange g)
    (hh : DenseRange h) {μ : Measure X} (hgm : AEMeasurable g μ) (hhm : AEMeasurable h μ)
    {η : ℝ≥0∞} (hη : ∀ x x', edist (edist (g x) (g x')) (edist (h x) (h x')) ≤ 2 * η) :
    ∃ (f : X' → Y' → ℝ≥0∞) (hf : IsMetricCoupling f),
      (∀ x, f (g x) (h x) = η) ∧ ghpCost hf (μ.map g) (μ.map h) ≤ 2 * η := by
  have hf := isMetricCoupling_biInf_of_edist_edist_le (C := range fun x ↦ (g x, h x))
    (forall_mem_range.2 fun x ↦ forall_mem_range.2 (hη x))
  have hval (x : X) : ⨅ (p : X' × Y') (_ : p ∈ range fun x ↦ (g x, h x)),
      edist (g x) p.1 + η + edist p.2 (h x) = η :=
    η.biInf_edist_add_add_edist_eq_of_mem (mem_range_self (f := fun x ↦ (g x, h x)) x)
  refine ⟨_, hf, hval, ?_⟩
  let _ := hf.pseudoEMetricSpace
  have hcross (x : X) : edist (Sum.inl (g x) : X' ⊕ Y') (Sum.inr (h x)) ≤ η := by
    rw [hf.pseudoEMetricSpace_edist_inl_inr, hval]
  rw [ghpCost_def, two_mul,
    ← hg.hausdorffEDist_range_comp hh hf.isometry_inl.continuous hf.isometry_inr.continuous,
    measurable_inl.aemeasurable.map_map_of_aemeasurable hgm,
    measurable_inr.aemeasurable.map_map_of_aemeasurable hhm]
  refine add_le_add (hausdorffEDist_le_of_mem_edist
    (forall_mem_range.2 fun x ↦ ⟨_, mem_range_self x, hcross x⟩)
    (forall_mem_range.2 fun x ↦ ⟨_, mem_range_self x, (edist_comm _ _).trans_le (hcross x)⟩)) <|
    μ.levyProkhorovEDist_map_le_of_edist_le (measurable_inl.comp_aemeasurable hgm)
      (measurable_inr.comp_aemeasurable hhm) (.of_forall hcross)

/-- **One space scaled by two factors, coupled along itself.** If the a.e.-measurable maps `g` and
`h` have dense ranges and multiply all distances of `X` by `a` and by `b`, then some metric coupling
of the two scaled spaces places `g x` at distance `|a - b| * diam X / 2` from `h x` for every `x`,
and has cost at most `|a - b| * diam X`, where `diam X` is the extended diameter. -/
theorem exists_ghpCost_map_map_le_edist_mul_ediam [PseudoEMetricSpace X] {a b : ℝ≥0} {g : X → X'}
    {h : X → Y'} (hg : DenseRange g) (hh : DenseRange h) {μ : Measure X}
    (hgm : AEMeasurable g μ) (hhm : AEMeasurable h μ)
    (hga : ∀ x x', edist (g x) (g x') = a * edist x x')
    (hhb : ∀ x x', edist (h x) (h x') = b * edist x x') :
    ∃ (f : X' → Y' → ℝ≥0∞) (hf : IsMetricCoupling f),
      (∀ x, f (g x) (h x) = edist a b * ediam (univ : Set X) / 2) ∧
      ghpCost hf (μ.map g) (μ.map h) ≤ edist a b * ediam (univ : Set X) := by
  have h2 : 2 * (edist a b * ediam (univ : Set X) / 2) = edist a b * ediam (univ : Set X) :=
    ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hdis (x x' : X) : edist (edist (g x) (g x')) (edist (h x) (h x')) ≤
      2 * (edist a b * ediam (univ : Set X) / 2) := by
    rw [h2, hga, hhb]
    obtain rfl | hab := eq_or_ne a b
    · simp
    by_cases hx : edist x x' = ∞
    · -- Two points at infinite distance make the right-hand side infinite.
      have hdiam : ediam (univ : Set X) = ∞ :=
        top_unique (hx.ge.trans (edist_le_ediam_of_mem (mem_univ x) (mem_univ x')))
      rw [hdiam, ENNReal.mul_top (edist_pos.2 hab).ne']
      exact le_top
    · rw [ENNReal.edist_mul_right _ _ hx, ENNReal.edist_coe]
      gcongr
      exact edist_le_ediam_of_mem (mem_univ x) (mem_univ x')
  obtain ⟨f, hf, hval, hcost⟩ := hg.exists_ghpCost_map_map_le hh hgm hhm hdis
  exact ⟨f, hf, hval, hcost.trans_eq h2⟩

/-- **Scaling one space by two factors.** If the a.e.-measurable maps `g` and `h` have dense ranges
and multiply all distances of `X` by `a` and by `b`, then the two images of `μ` are at
Gromov–Hausdorff–Prokhorov distance at most `|a - b|` times the extended diameter of `X`. -/
theorem ghpEDist_map_map_le_edist_mul_ediam [PseudoEMetricSpace X] {a b : ℝ≥0} {g : X → X'}
    {h : X → Y'} (hg : DenseRange g) (hh : DenseRange h) {μ : Measure X}
    (hgm : AEMeasurable g μ) (hhm : AEMeasurable h μ)
    (hga : ∀ x x', edist (g x) (g x') = a * edist x x')
    (hhb : ∀ x x', edist (h x) (h x') = b * edist x x') :
    ghpEDist (μ.map g) (μ.map h) ≤ edist a b * ediam (univ : Set X) := by
  obtain ⟨f, hf, -, hcost⟩ :=
    hg.exists_ghpCost_map_map_le_edist_mul_ediam hh hgm hhm hga hhb
  exact (ghpEDist_le_ghpCost hf _ _).trans hcost

end DenseRange

end PseudoEMetric

section PseudoMetric

namespace DenseRange

variable {X Y X' Y' : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace Y] [PseudoMetricSpace X'] [MeasurableSpace X'] [PseudoMetricSpace Y']
  [MeasurableSpace Y']

/-- **Scaling two spaces by one factor**, for the real distance: if the a.e.-measurable maps `g`
and `h` have dense ranges and multiply all distances by `a`, and the distance of `μ` and `ν` is
finite, then the distance of their images is at most `max a 1` times that of `μ` and `ν`. -/
theorem ghpDist_map_map_le_max_mul_of_dist_eq_mul {a : ℝ} {g : X → X'} {h : Y → Y'}
    (hg : DenseRange g) (hh : DenseRange h) {μ : Measure X} {ν : Measure Y}
    (hgm : AEMeasurable g μ) (hhm : AEMeasurable h ν)
    (hga : ∀ x x', dist (g x) (g x') = a * dist x x')
    (hha : ∀ y y', dist (h y) (h y') = a * dist y y') (hμν : ghpEDist μ ν ≠ ∞) :
    ghpDist (μ.map g) (ν.map h) ≤ max a 1 * ghpDist μ ν := by
  have hle := hg.ghpEDist_map_map_le_max_mul_of_edist_eq_mul hh hgm hhm
    (fun x x' ↦ edist_eq_toNNReal_mul_of_dist_eq_mul (hga x x'))
    (fun y y' ↦ edist_eq_toNNReal_mul_of_dist_eq_mul (hha y y'))
  have hmax : (max (a.toNNReal : ℝ≥0∞) 1).toReal = max a 1 := by
    rw [ENNReal.toReal_max (by simp) (by simp)]
    simp [max_assoc]
  rw [ghpDist_def, ghpDist_def, ← hmax, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) hμν) hle

/-- **Scaling one bounded space by two factors**, for the real distance: if the a.e.-measurable maps
`g` and `h` have dense ranges and multiply all distances of `X` by `a` and by `b`, then the two
images of `μ` are at distance at most `|a - b| * diam X`. -/
theorem ghpDist_map_map_le_abs_sub_mul_diam [BoundedSpace X] {a b : ℝ}
    {g : X → X'} {h : X → Y'} (hg : DenseRange g) (hh : DenseRange h)
    {μ : Measure X} (hgm : AEMeasurable g μ) (hhm : AEMeasurable h μ)
    (hga : ∀ x x', dist (g x) (g x') = a * dist x x')
    (hhb : ∀ x x', dist (h x) (h x') = b * dist x x') :
    ghpDist (μ.map g) (μ.map h) ≤ |a - b| * diam (univ : Set X) := by
  have hle := hg.ghpEDist_map_map_le_edist_mul_ediam hh hgm hhm
    (fun x x' ↦ edist_eq_toNNReal_mul_of_dist_eq_mul (hga x x'))
    (fun x x' ↦ edist_eq_toNNReal_mul_of_dist_eq_mul (hhb x x'))
  have hab : (edist a.toNNReal b.toNNReal).toReal ≤ |a - b| := by
    rw [← dist_edist, NNReal.dist_eq, Real.coe_toNNReal', Real.coe_toNNReal']
    exact abs_max_sub_max_le_abs a b 0
  rw [ghpDist_def]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (edist_ne_top _ _)
    (Bornology.IsBounded.all _).ediam_ne_top) hle).trans ?_
  rw [ENNReal.toReal_mul, ← diam]
  exact mul_le_mul_of_nonneg_right hab diam_nonneg

end DenseRange

end PseudoMetric
