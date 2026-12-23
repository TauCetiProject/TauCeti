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
an a.e.-measurable surjection `g : X → X'` with `edist (g x) (g x') = a * edist x x'`: the scaled
space is `X'` with the measure `μ.map g`. Among metric spaces with their Borel σ-algebras, its
measured-isometry class does not depend on the choice of `X'` and `g`, by
`TauCeti.AreMeasuredIsometric.map_of_edist_eq_mul`. For a subset of a real normed space and `a ≥ 0`
one can take `x ↦ a • x` onto the dilated set. The factor `a = 0` is allowed, and puts all points at
distance `0`.

* Scaling two spaces by the same factor `a` multiplies their distance by at most `max a 1`
  (`TauCeti.ghpEDist_map_map_le_max_mul_of_edist_eq_mul`). For `0 < a < 1` this constant cannot be
  lowered: scaling shrinks the Hausdorff term, but not the masses that enter the Lévy–Prokhorov
  term, and `TauCeti.ghpEDist_dirac_smul_dirac_add_smul_dirac` gives pairs of spaces whose distance
  does not change.
* Scaling one space by two factors `a` and `b` gives spaces at distance at most `|a - b|` times its
  diameter (`TauCeti.ghpEDist_map_map_le_edist_mul_ediam`): each point is matched with itself.

Both bounds are proved for metric couplings whose cross distances are known at the matched points
(`TauCeti.exists_ghpCost_map_map_le_max_mul_of_edist_eq_mul`,
`TauCeti.exists_ghpCost_map_map_le_edist_mul_ediam`), so that they also control the distance between
two distinguished points. The versions for the real distance are
`TauCeti.ghpDist_map_map_le_max_mul_of_dist_eq_mul` and
`TauCeti.ghpDist_map_map_le_abs_sub_mul_diam`.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace TauCeti

section PseudoEMetric

variable {X Y X' Y' : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [PseudoEMetricSpace Y]
  [MeasurableSpace Y] [PseudoEMetricSpace X'] [MeasurableSpace X'] [PseudoEMetricSpace Y']
  [MeasurableSpace Y']

/-- **Scaling a coupling.** If the a.e.-measurable surjections `g` and `h` multiply all distances by
`a`, then a metric coupling `f` of `X` and `Y` gives a metric coupling of the scaled spaces whose
cross distances are `a` times those of `f` and whose cost is at most `max a 1` times that of `f`. -/
theorem exists_ghpCost_map_map_le_max_mul_of_edist_eq_mul {f : X → Y → ℝ≥0∞}
    (hf : IsMetricCoupling f) {a : ℝ≥0} {g : X → X'} {h : Y → Y'} (hg : Function.Surjective g)
    (hh : Function.Surjective h) {μ : Measure X} {ν : Measure Y} (hgm : AEMeasurable g μ)
    (hhm : AEMeasurable h ν)
    (hga : ∀ x x', edist (g x) (g x') = a * edist x x')
    (hha : ∀ y y', edist (h y) (h y') = a * edist y y') :
    ∃ (f' : X' → Y' → ℝ≥0∞) (hf' : IsMetricCoupling f'), (∀ x y, f' (g x) (h y) = a * f x y) ∧
      ghpCost hf' (μ.map g) (ν.map h) ≤ max (a : ℝ≥0∞) 1 * ghpCost hf μ ν := by
  obtain ⟨f', hf', hff'⟩ := hf.exists_forall_apply_eq_mul hg hh hga hha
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
  have hX : range (Sum.inl : X' → X' ⊕ Y') = Sum.map g h '' range Sum.inl := by
    rw [← hg.range_comp, hinl, range_comp]
  have hY : range (Sum.inr : Y' → X' ⊕ Y') = Sum.map g h '' range Sum.inr := by
    rw [← hh.range_comp, hinr, range_comp]
  rw [ghpCost_def, ghpCost_def, mul_add, hμ, hν, hX, hY]
  refine add_le_add ?_ (hT.levyProkhorovEDist_map_le hTμ hTν)
  simpa using (hT.weaken (le_max_left a 1)).hausdorffEDist_image_le (by positivity) _ _

/-- **Scaling two spaces by one factor.** If the a.e.-measurable surjections `g` and `h` multiply
all distances by `a`, then the Gromov–Hausdorff–Prokhorov distance of the images of `μ` and `ν` is
at most `max a 1` times that of `μ` and `ν`. -/
theorem ghpEDist_map_map_le_max_mul_of_edist_eq_mul {a : ℝ≥0} {g : X → X'} {h : Y → Y'}
    (hg : Function.Surjective g) (hh : Function.Surjective h) {μ : Measure X} {ν : Measure Y}
    (hgm : AEMeasurable g μ) (hhm : AEMeasurable h ν)
    (hga : ∀ x x', edist (g x) (g x') = a * edist x x')
    (hha : ∀ y y', edist (h y) (h y') = a * edist y y') :
    ghpEDist (μ.map g) (ν.map h) ≤ max (a : ℝ≥0∞) 1 * ghpEDist μ ν := by
  refine (ENNReal.div_le_iff' (by positivity) (by finiteness)).1 (le_ghpEDist_iff.2 fun f hf ↦ ?_)
  obtain ⟨f', hf', -, hcost⟩ :=
    exists_ghpCost_map_map_le_max_mul_of_edist_eq_mul hf hg hh hgm hhm hga hha
  exact ENNReal.div_le_of_le_mul' ((ghpEDist_le_ghpCost hf' _ _).trans hcost)

/-- **One space scaled by two factors, coupled along itself.** If the a.e.-measurable
surjections `g` and `h` multiply all distances of `X` by `a` and by `b`, then some metric coupling
of the two scaled spaces places `g x` at distance `|a - b| * diam X / 2` from `h x` for every `x`,
and has cost at most `|a - b| * diam X`, where `diam X` is the extended diameter. -/
theorem exists_ghpCost_map_map_le_edist_mul_ediam {a b : ℝ≥0} {g : X → X'} {h : X → Y'}
    (hg : Function.Surjective g) (hh : Function.Surjective h) {μ : Measure X}
    (hgm : AEMeasurable g μ) (hhm : AEMeasurable h μ)
    (hga : ∀ x x', edist (g x) (g x') = a * edist x x')
    (hhb : ∀ x x', edist (h x) (h x') = b * edist x x') :
    ∃ (f : X' → Y' → ℝ≥0∞) (hf : IsMetricCoupling f),
      (∀ x, f (g x) (h x) = edist a b * ediam (univ : Set X) / 2) ∧
      ghpCost hf (μ.map g) (μ.map h) ≤ edist a b * ediam (univ : Set X) := by
  obtain ⟨η, hη⟩ : ∃ η, η = edist a b * ediam (univ : Set X) / 2 := ⟨_, rfl⟩
  have h2η : 2 * η = edist a b * ediam (univ : Set X) := by
    rw [hη, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hdis (p) (hp : p ∈ range fun x ↦ (g x, h x)) (q) (hq : q ∈ range fun x ↦ (g x, h x)) :
      edist (edist p.1 q.1) (edist p.2 q.2) ≤ 2 * η := by
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨x', rfl⟩ := hq
    rw [h2η, hga, hhb]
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
  have hf := isMetricCoupling_biInf_of_edist_edist_le hdis
  have hval (x : X) : ⨅ (p : X' × Y') (_ : p ∈ range fun x ↦ (g x, h x)),
      edist (g x) p.1 + η + edist p.2 (h x) = η :=
    η.biInf_edist_add_add_edist_eq_of_mem (mem_range_self (f := fun x ↦ (g x, h x)) x)
  refine ⟨_, hf, hη ▸ hval, ?_⟩
  let _ := hf.pseudoEMetricSpace
  rw [ghpCost_def, ← h2η, two_mul, hf.hausdorffEDist_range_inl_inr,
    measurable_inl.aemeasurable.map_map_of_aemeasurable hgm,
    measurable_inr.aemeasurable.map_map_of_aemeasurable hhm]
  refine add_le_add (max_le (iSup_le <| hg.forall.2 fun x ↦ ?_)
    (iSup_le <| hh.forall.2 fun x ↦ ?_)) <|
    μ.levyProkhorovEDist_map_le_of_edist_le (measurable_inl.comp_aemeasurable hgm)
      (measurable_inr.comp_aemeasurable hhm) (.of_forall fun x ↦ ?_)
  · exact iInf_le_of_le (h x) (hval x).le
  · exact iInf_le_of_le (g x) (hval x).le
  · rw [Function.comp_apply, Function.comp_apply, hf.pseudoEMetricSpace_edist_inl_inr, hval]

/-- **Scaling one space by two factors.** If the a.e.-measurable surjections `g` and `h` multiply
all distances of `X` by `a` and by `b`, then the two images of `μ` are at Gromov–Hausdorff–Prokhorov
distance at most `|a - b|` times the extended diameter of `X`. -/
theorem ghpEDist_map_map_le_edist_mul_ediam {a b : ℝ≥0} {g : X → X'} {h : X → Y'}
    (hg : Function.Surjective g) (hh : Function.Surjective h) {μ : Measure X}
    (hgm : AEMeasurable g μ) (hhm : AEMeasurable h μ)
    (hga : ∀ x x', edist (g x) (g x') = a * edist x x')
    (hhb : ∀ x x', edist (h x) (h x') = b * edist x x') :
    ghpEDist (μ.map g) (μ.map h) ≤ edist a b * ediam (univ : Set X) := by
  obtain ⟨f, hf, -, hcost⟩ :=
    exists_ghpCost_map_map_le_edist_mul_ediam hg hh hgm hhm hga hhb
  exact (ghpEDist_le_ghpCost hf _ _).trans hcost

end PseudoEMetric

section PseudoMetric

variable {X Y X' Y' : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace Y] [PseudoMetricSpace X'] [MeasurableSpace X'] [PseudoMetricSpace Y']
  [MeasurableSpace Y']

/-- **Scaling two spaces by one factor**, for the real distance: if the a.e.-measurable surjections
`g` and `h` multiply all distances by `a`, and the distance of `μ` and `ν` is finite, then the
distance of their images is at most `max a 1` times that of `μ` and `ν`. -/
theorem ghpDist_map_map_le_max_mul_of_dist_eq_mul {a : ℝ} {g : X → X'} {h : Y → Y'}
    (hg : Function.Surjective g) (hh : Function.Surjective h) {μ : Measure X} {ν : Measure Y}
    (hgm : AEMeasurable g μ) (hhm : AEMeasurable h ν)
    (hga : ∀ x x', dist (g x) (g x') = a * dist x x')
    (hha : ∀ y y', dist (h y) (h y') = a * dist y y') (hμν : ghpEDist μ ν ≠ ∞) :
    ghpDist (μ.map g) (ν.map h) ≤ max a 1 * ghpDist μ ν := by
  have hle := ghpEDist_map_map_le_max_mul_of_edist_eq_mul hg hh hgm hhm
    (fun x x' ↦ edist_eq_toNNReal_mul_of_dist_eq_mul (hga x x'))
    (fun y y' ↦ edist_eq_toNNReal_mul_of_dist_eq_mul (hha y y'))
  have hmax : (max (a.toNNReal : ℝ≥0∞) 1).toReal = max a 1 := by
    rw [ENNReal.toReal_max (by simp) (by simp)]
    simp [max_assoc]
  rw [ghpDist_def, ghpDist_def, ← hmax, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) hμν) hle

/-- **Scaling one bounded space by two factors**, for the real distance: if the a.e.-measurable
surjections `g` and `h` multiply all distances of `X` by `a` and by `b`, then the two images of `μ`
are at distance at most `|a - b| * diam X`. -/
theorem ghpDist_map_map_le_abs_sub_mul_diam [BoundedSpace X] {a b : ℝ}
    {g : X → X'} {h : X → Y'} (hg : Function.Surjective g) (hh : Function.Surjective h)
    {μ : Measure X} (hgm : AEMeasurable g μ) (hhm : AEMeasurable h μ)
    (hga : ∀ x x', dist (g x) (g x') = a * dist x x')
    (hhb : ∀ x x', dist (h x) (h x') = b * dist x x') :
    ghpDist (μ.map g) (μ.map h) ≤ |a - b| * diam (univ : Set X) := by
  have hle := ghpEDist_map_map_le_edist_mul_ediam hg hh hgm hhm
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

end PseudoMetric

end TauCeti
