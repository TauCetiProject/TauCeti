/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Distance
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Estimates
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Scaling
import TauCeti.Topology.EMetricSpace.Basic

/-!
# Scaling and the rooted Gromov–Hausdorff–Prokhorov distance

As for the unrooted distance, multiplying all distances of a space `X` by a factor `a`, and keeping
its measure `μ`, is described by an a.e.-measurable map `g : X → X'` with dense range and
`edist (g x) (g x') = a * edist x x'`. The scaled space is `X'` with the measure `μ.map g`, and the
root `x₀` of `X` is kept as `g x₀`. The factor `a = 0` is allowed, and puts all points at
distance `0`.

* Scaling two rooted spaces by the same factor `a` multiplies their distance by at most `max a 1`
  (`DenseRange.rootedGHPEDist_map_map_le_max_mul_of_edist_eq_mul`), as without roots: the distance
  of the roots scales by `a`. For `0 < a < 1` this constant cannot be lowered, by
  `TauCeti.rootedGHPEDist_dirac_smul_dirac_add_smul_dirac`: moving a small mass far away costs the
  same before and after scaling.
* Scaling one rooted space by two factors `a` and `b` gives rooted spaces at distance at most
  `3 / 2 * |a - b|` times its diameter (`DenseRange.rootedGHPEDist_map_map_le_mul_edist_mul_ediam`).
  Each point is matched with itself, at distance half of `|a - b|` times the diameter. This is added
  for the two roots to the unrooted bound, `|a - b|` times the diameter. The constant `3 / 2` cannot
  be lowered: a point and the unit interval with its root at one end and a unit mass at the other,
  which are the interval scaled by `0` and by `1`, are at distance at least `3 / 2`, by
  `TauCeti.edist_add_min_le_rootedGHPEDist_dirac_dirac_of_subsingleton`, so exactly `3 / 2`.

The versions for the real distance are `DenseRange.rootedGHPDist_map_map_le_max_mul_of_dist_eq_mul`
and `DenseRange.rootedGHPDist_map_map_le_mul_abs_sub_mul_diam`.

## References

* S. N. Evans, J. Pitman and A. Winter, *Rayleigh processes, real trees, and root growth with
  re-grafting*, Probab. Theory Related Fields 134 (2006), 81–126; read in arXiv:math/0402293v2,
  Lemma 2.3, (2.10)–(2.13), p. 12, for the comparison of rooted compact real trees, without
  measures, by a correspondence containing the pair of roots. The bound for two factors uses the
  pairs `(g x, h x)`.
-/

public section

open MeasureTheory Set Metric TauCeti
open scoped ENNReal NNReal

namespace DenseRange

section PseudoEMetric

variable {X Y X' Y' : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [MeasurableSpace Y]
  [PseudoEMetricSpace X'] [MeasurableSpace X'] [PseudoEMetricSpace Y'] [MeasurableSpace Y']

/-- **Scaling two rooted spaces by one factor.** If the a.e.-measurable maps `g` and `h` have dense
ranges and multiply all distances by `a`, then the rooted Gromov–Hausdorff–Prokhorov distance of the
images of `μ` and `ν`, rooted at the images of `x₀` and `y₀`, is at most `max a 1` times that of `μ`
and `ν`, rooted at `x₀` and `y₀`. -/
theorem rootedGHPEDist_map_map_le_max_mul_of_edist_eq_mul [PseudoEMetricSpace Y] {a : ℝ≥0}
    {g : X → X'} {h : Y → Y'} (hg : DenseRange g) (hh : DenseRange h) {μ : Measure X}
    {ν : Measure Y} (hgm : AEMeasurable g μ) (hhm : AEMeasurable h ν)
    (hga : ∀ x x', edist (g x) (g x') = a * edist x x')
    (hha : ∀ y y', edist (h y) (h y') = a * edist y y') (x₀ : X) (y₀ : Y) :
    rootedGHPEDist (μ.map g) (ν.map h) (g x₀) (h y₀) ≤
      max (a : ℝ≥0∞) 1 * rootedGHPEDist μ ν x₀ y₀ := by
  refine (ENNReal.div_le_iff' (by positivity) (by finiteness)).1
    (le_rootedGHPEDist_iff.2 fun f hf ↦ ENNReal.div_le_of_le_mul' ?_)
  obtain ⟨f', hf', hff', hcost⟩ :=
    exists_ghpCost_map_map_le_max_mul_of_edist_eq_mul hf hg hh hgm hhm hga hha
  refine (rootedGHPEDist_le_add_ghpCost hf' _ _ _ _).trans ?_
  rw [hff', mul_add]
  gcongr
  exact le_max_left _ _

/-- **Scaling one rooted space by two factors.** If the a.e.-measurable maps `g` and `h` have dense
ranges and multiply all distances of `X` by `a` and by `b`, then the two images of `μ`, rooted at
the two images of `x₀`, are at rooted Gromov–Hausdorff–Prokhorov distance at most `3 / 2 * |a - b|`
times the extended diameter of `X`. -/
theorem rootedGHPEDist_map_map_le_mul_edist_mul_ediam {a b : ℝ≥0} {g : X → X'} {h : X → Y'}
    (hg : DenseRange g) (hh : DenseRange h) {μ : Measure X} (hgm : AEMeasurable g μ)
    (hhm : AEMeasurable h μ) (hga : ∀ x x', edist (g x) (g x') = a * edist x x')
    (hhb : ∀ x x', edist (h x) (h x') = b * edist x x') (x₀ : X) :
    rootedGHPEDist (μ.map g) (μ.map h) (g x₀) (h x₀) ≤
      3 / 2 * edist a b * ediam (univ : Set X) := by
  obtain ⟨f, hf, hval, hcost⟩ := hg.exists_ghpCost_map_map_le_edist_mul_ediam hh hgm hhm hga hhb
  set D := edist a b * ediam (univ : Set X) with hD
  calc rootedGHPEDist (μ.map g) (μ.map h) (g x₀) (h x₀)
      ≤ f (g x₀) (h x₀) + ghpCost hf (μ.map g) (μ.map h) := rootedGHPEDist_le_add_ghpCost hf _ _ _ _
    _ ≤ D / 2 + 2 * (D / 2) := by
      rw [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
      exact add_le_add (hval x₀).le hcost
    _ = 3 / 2 * edist a b * ediam (univ : Set X) := by
      simp only [hD, div_eq_mul_inv]
      ring

end PseudoEMetric

section PseudoMetric

variable {X Y X' Y' : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [MeasurableSpace Y]
  [PseudoMetricSpace X'] [MeasurableSpace X'] [PseudoMetricSpace Y'] [MeasurableSpace Y']

/-- **Scaling two rooted spaces by one factor**, for the real distance: if the a.e.-measurable maps
`g` and `h` have dense ranges and multiply all distances by `a`, and the rooted distance of `μ` and
`ν` is finite, then the rooted distance of their images is at most `max a 1` times that of `μ` and
`ν`. The roots are `x₀`, `y₀` and their images. -/
theorem rootedGHPDist_map_map_le_max_mul_of_dist_eq_mul [PseudoMetricSpace Y] {a : ℝ} {g : X → X'}
    {h : Y → Y'} (hg : DenseRange g) (hh : DenseRange h) {μ : Measure X} {ν : Measure Y}
    (hgm : AEMeasurable g μ) (hhm : AEMeasurable h ν)
    (hga : ∀ x x', dist (g x) (g x') = a * dist x x')
    (hha : ∀ y y', dist (h y) (h y') = a * dist y y') {x₀ : X} {y₀ : Y}
    (hμν : rootedGHPEDist μ ν x₀ y₀ ≠ ∞) :
    rootedGHPDist (μ.map g) (ν.map h) (g x₀) (h y₀) ≤ max a 1 * rootedGHPDist μ ν x₀ y₀ := by
  have hle := hg.rootedGHPEDist_map_map_le_max_mul_of_edist_eq_mul hh hgm hhm
    (fun x x' ↦ edist_eq_toNNReal_mul_of_dist_eq_mul (hga x x'))
    (fun y y' ↦ edist_eq_toNNReal_mul_of_dist_eq_mul (hha y y')) x₀ y₀
  have hmax : (max (a.toNNReal : ℝ≥0∞) 1).toReal = max a 1 := by
    simp [ENNReal.toReal_max, max_assoc]
  rw [rootedGHPDist_def, rootedGHPDist_def, ← hmax, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) hμν) hle

/-- **Scaling one bounded rooted space by two factors**, for the real distance: if the
a.e.-measurable maps `g` and `h` have dense ranges and multiply all distances of `X` by `a` and by
`b`, then the two images of `μ`, rooted at the two images of `x₀`, are at rooted distance at most
`3 / 2 * |a - b| * diam X`. -/
theorem rootedGHPDist_map_map_le_mul_abs_sub_mul_diam [BoundedSpace X] {a b : ℝ} {g : X → X'}
    {h : X → Y'} (hg : DenseRange g) (hh : DenseRange h) {μ : Measure X} (hgm : AEMeasurable g μ)
    (hhm : AEMeasurable h μ) (hga : ∀ x x', dist (g x) (g x') = a * dist x x')
    (hhb : ∀ x x', dist (h x) (h x') = b * dist x x') (x₀ : X) :
    rootedGHPDist (μ.map g) (μ.map h) (g x₀) (h x₀) ≤ 3 / 2 * |a - b| * diam (univ : Set X) := by
  refine (hgm.rootedGHPDist_le_of_denseRange hhm hg hh (η := |a - b| * diam (univ : Set X) / 2)
    (fun x x' ↦ ?_) x₀).trans_eq (by ring)
  rw [hga, hhb, ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg, mul_div_cancel₀ _ two_ne_zero]
  gcongr
  exact dist_le_diam_of_mem (Bornology.IsBounded.all _) (mem_univ x) (mem_univ x')

end PseudoMetric

end DenseRange
