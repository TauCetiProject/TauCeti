/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Topology.MetricSpace.RealTree.CodedTree
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.CodedTree
import TauCeti.MeasureTheory.Constructions.UnitInterval.Affine
import TauCeti.MeasureTheory.Constructions.UnitInterval.Tent
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Continuity
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.LowerBounds
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.RealTree
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Continuity

/-!
# Examples of classes of coded trees

* The tent of height `1` codes the segment `[0, 1]` with Lebesgue measure, rooted at `0`. It is at
  distance at least `1 / 2` from a point, and the Lipschitz bound is `6`.
* Multiplying a function by `1 + ε` moves its class by at most `6 |ε| ‖g‖`, for `ε` of any sign.
* The trees coded by a uniformly convergent sequence of functions converge, and so do their
  diameters.
* When `g` is smallest at `0`, the diameter of the tree is between its height `max g - g 0` and
  twice its height.
* The class of the tree coded by a random continuous function is a random variable.
* The tent of height `a > 0` codes the segment `[0, a]` with its uniform measure, rooted at `0`, by
  scaling the tree coded by the tent of height `1`. Scaling by `0` gives a point. For a negative
  factor, multiplying the function need not scale the class.
* For `c ≥ 0`, the tree coded by `(2 / c) g` is the tree coded by `2 g` scaled by `c⁻¹`.
* When `g` is smallest at `0` and `g 0 = g 1`, the class of the tree coded by `g` depends
  continuously on the time at which it is re-rooted, and its unrooted class does not depend on it.
* The segment `[0, 1]` with a point mass at `0` is a real tree, but no continuous function codes it
  as a measured space, since its measure does not have full support.
-/

public section

open Filter MeasureTheory Metric Set Topology unitInterval

namespace TauCeti.Examples.CodedTree

/-- The tent codes the segment `[0, 1]` with Lebesgue measure, rooted at `0`. -/
theorem codedTreeClass_tent {μ : ProbabilityMeasure I} (hμ : (μ : Measure I) = volume) :
    codedTreeClass tent = toRootedGHPSpace I 0 μ := by
  have hP : MeasurePreserving iccTent volume (μ : Measure I) := by
    rw [hμ]
    exact measurePreserving_iccTent
  rw [codedTreeClass_eq_toRootedGHPSpace codingDist_tent surjective_iccTent hP, iccTent_zero]

/-- The class of the segment coded by the tent is at distance at least `1 / 2` and at most `6` from
the class of the point coded by `0`. -/
example : dist (codedTreeClass tent) (codedTreeClass 0) ∈ Icc (1 / 2) 6 := by
  constructor
  · -- without the roots and the measures, the segment `[0, 1]` is at distance `1 / 2` from a point
    obtain ⟨μ, hμ⟩ : ∃ μ : ProbabilityMeasure I, (μ : Measure I) = volume :=
      ⟨⟨volume, inferInstance⟩, rfl⟩
    rw [codedTreeClass_tent hμ, codedTreeClass_zero, dist_toRootedGHPSpace]
    exact ghDist_unitInterval_unit.ge.trans <| (ghDist_le_ghpDist _ _).trans <|
      ghpDist_le_rootedGHPDist (rootedGHPEDist_ne_top (by simp) _ _)
  · have hnorm : ‖tent‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 fun s ↦ by
      rw [tent_apply, ← coe_iccTent, Real.norm_of_nonneg (nonneg _)]
      exact le_one _
    have := dist_codedTreeClass_le tent 0
    rw [sub_zero] at this
    linarith

/-- Multiplying a function by `1 + ε` moves the class of its tree by at most `6 |ε| ‖g‖`. -/
example (g : C(I, ℝ)) (ε : ℝ) :
    dist (codedTreeClass ((1 + ε) • g)) (codedTreeClass g) ≤ 6 * (|ε| * ‖g‖) := by
  simpa [add_smul, norm_smul] using dist_codedTreeClass_le ((1 + ε) • g) g

/-- Multiplying a function by `0` gives the class of a point, and so does scaling its class by
`0`. -/
example (g : C(I, ℝ)) :
    codedTreeClass ((0 : ℝ) • g) = toRootedGHPSpace Unit () (diracProba ()) ∧
      (codedTreeClass g).scale 0 = toRootedGHPSpace Unit () (diracProba ()) := by
  simp

/-- For `a > 0`, the tent of height `a` codes the segment `[0, a]` with Lebesgue measure divided by
`a`, rooted at `0`. For `a = 2` this is a segment of length `2` with its uniform measure. -/
example {a : ℝ} (ha : 0 < a) {ν : ProbabilityMeasure (Icc 0 a)}
    (hν : (ν : Measure (Icc 0 a)) = ENNReal.ofReal a⁻¹ • volume.comap Subtype.val) :
    codedTreeClass (a • tent) = toRootedGHPSpace (Icc 0 a) ⟨0, left_mem_Icc.2 ha.le⟩ ν := by
  obtain ⟨μ, hμ⟩ : ∃ μ : ProbabilityMeasure I, (μ : Measure I) = volume :=
    ⟨⟨volume, inferInstance⟩, rfl⟩
  let e : I ≃ₜ Icc 0 a := (iccHomeoI 0 a ha).symm
  have he (t : I) : (e t : ℝ) = 0 + a * t := by simp [e, add_comm]
  have hdist (s t : I) : dist (e s) (e t) = |a| * dist s t := by
    simp only [Subtype.dist_eq, he, Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
  have hmap : μ.map e = ν := by
    refine ProbabilityMeasure.toMeasure_injective <|
      (MeasurableEmbedding.subtypeVal measurableSet_Icc).map_injective ?_
    have hcomp : Subtype.val ∘ e = fun t : I ↦ 0 + a * (t : ℝ) := funext he
    have hleft : (μ.map e : Measure (Icc 0 a)).map Subtype.val =
        ENNReal.ofReal a⁻¹ • volume.restrict (Icc 0 a) := by
      rw [ProbabilityMeasure.toMeasure_map, hμ,
        Measure.map_map measurable_subtypeVal e.continuous.measurable, hcomp,
        map_volume_unitInterval_add_mul ha, zero_add, restrict_Ico_eq_restrict_Icc]
    rw [hleft, hν, Measure.map_smul _ measurable_subtypeVal.aemeasurable,
      map_comap_subtypeVal measurableSet_Icc]
  have he0 : e 0 = ⟨0, left_mem_Icc.2 ha.le⟩ := Subtype.ext (by simp [he])
  rw [codedTreeClass_smul ha.le, codedTreeClass_tent hμ,
    RootedGHPSpace.scale_toRootedGHPSpace _ _ e.surjective hdist, hmap, he0]

/-- For a negative factor `a`, the class of the tree coded by `a g` can differ from the scaled
class: the tent codes a segment of length `1`, and its opposite a tree with two points at distance
`2`. -/
example : codedTreeClass ((-1 : ℝ) • tent) ≠ (codedTreeClass tent).scale (-1) := by
  obtain ⟨μ, hμ⟩ : ∃ μ : ProbabilityMeasure I, (μ : Measure I) = volume :=
    ⟨⟨volume, inferInstance⟩, rfl⟩
  rw [RootedGHPSpace.scale_neg, RootedGHPSpace.scale_one, codedTreeClass_tent hμ,
    codedTreeClass_def]
  intro h
  obtain ⟨e, -⟩ := toRootedGHPSpace_eq_toRootedGHPSpace_iff.1 h
  have hmin := codingMin_le ((-1 : ℝ) • tent) (s := 0) (t := 1) (r := half)
    (mem_uIcc_of_le nonneg' le_one')
  have hle := Real.dist_le_of_mem_Icc_01 (e (CodedTree.proj _ 0)).property
    (e (CodedTree.proj _ 1)).property
  rw [← Subtype.dist_eq, e.dist_eq, CodedTree.dist_proj, codingDist_def] at hle
  norm_num [tent_apply] at hmin hle
  linarith

/-- For `c ≥ 0`, the tree coded by `(2 / c) g` is the tree coded by `2 g` with distances multiplied
by `c⁻¹`. For `c = 0` both are points, since `2 / 0 = 0` and `0⁻¹ = 0`. When `g` is a normalized
Brownian excursion, the tree coded by `2 g` is the Brownian continuum random tree in Aldous's
normalization (Le Gall, *Random trees and applications*, Remark, p. 277). -/
example {c : ℝ} (hc : 0 ≤ c) (g : C(I, ℝ)) :
    codedTreeClass ((2 / c) • g) = (codedTreeClass ((2 : ℝ) • g)).scale c⁻¹ := by
  rw [← codedTreeClass_smul (inv_nonneg.2 hc), smul_smul, inv_mul_eq_div]

/-- When `g n` converges uniformly to `g₀`, the trees coded by `g n` converge to the tree coded by
`g₀`, with their roots and their mass measures. -/
example {g : ℕ → C(I, ℝ)} {g₀ : C(I, ℝ)} (h : Tendsto g atTop (𝓝 g₀)) :
    Tendsto (fun n ↦ codedTreeClass (g n)) atTop (𝓝 (codedTreeClass g₀)) :=
  (continuous_codedTreeClass.tendsto g₀).comp h

/-- When `g n` converges uniformly to `g₀`, the diameters of the trees coded by `g n` converge to
the diameter of the tree coded by `g₀`. -/
example {g : ℕ → C(I, ℝ)} {g₀ : C(I, ℝ)} (h : Tendsto g atTop (𝓝 g₀)) :
    Tendsto (fun n ↦ diam (univ : Set (CodedTree (g n)))) atTop
      (𝓝 (diam (univ : Set (CodedTree g₀)))) := by
  have hc : Continuous fun g ↦ (codedTreeClass g).forgetRoot.toGHSpace.diam := by fun_prop
  simpa [Function.comp_def] using (hc.tendsto g₀).comp h

/-- When `g` is smallest at `0`, the diameter of the tree is between `max g - g 0` and
`2 (max g - g 0)`. The first bound is attained by the tent of height `1` (`diam_codedTree_tent`),
and the second by two tents of height `1 / 2` (`diam_codedTree_twoTents`). -/
example {g : C(I, ℝ)} (h : ∀ s, g 0 ≤ g s) :
    (codedTreeClass g).forgetRoot.toGHSpace.diam ∈
      Icc ((⨆ s, g s) - g 0) (2 * ((⨆ s, g s) - g 0)) := by
  rw [← height_codedTreeClass h]
  exact ⟨RootedGHPSpace.height_le_diam _, RootedGHPSpace.diam_le_two_mul_height _⟩

/-- The class of the tree coded by a random continuous function is a random variable. -/
example {Ω : Type*} [MeasurableSpace Ω] {X : Ω → C(I, ℝ)} (hX : Measurable X) :
    Measurable fun ω ↦ codedTreeClass (X ω) := by
  fun_prop

/-- When `d_g(0, 1) = 0`, re-rooting the tree does not change its unrooted class. -/
example {g : C(I, ℝ)} (hg : codingDist g 0 1 = 0) (u : I) :
    (codedTreeClass (reroot g hg u)).forgetRoot = (codedTreeClass g).forgetRoot := by
  simp

/-- When `d_g(0, 1) = 0`, the class of the tree depends continuously on the time at which it is
re-rooted. -/
example {g : C(I, ℝ)} (hg : codingDist g 0 1 = 0) :
    Continuous fun u ↦ codedTreeClass (reroot g hg u) := by
  simp only [codedTreeClass_reroot]
  fun_prop

/-- The segment `[0, 1]` with the point mass at `0` is a real tree, but not the class of a coded
tree with its mass measure, whatever the root: the point mass does not have full support. -/
example (x : I) : IsRealTree (toRootedGHPSpace I x (diracProba 0)).Rep ∧
    toRootedGHPSpace I x (diracProba 0) ∉ range codedTreeClass := by
  refine ⟨(isRealTree_rep_toRootedGHPSpace_iff _ _).2 (isRealTree_Icc zero_le_one), ?_⟩
  rintro ⟨g, hg⟩
  have : (diracProba (0 : I) : Measure I).IsOpenPosMeasure :=
    (isOpenPosMeasure_measure_toRootedGHPSpace_iff x _).1
      (hg ▸ g.isOpenPosMeasure_measure_codedTreeClass)
  exact isOpen_compl_singleton.measure_ne_zero (diracProba (0 : I) : Measure I)
    ⟨1, one_ne_zero⟩ (by simp)

end TauCeti.Examples.CodedTree
