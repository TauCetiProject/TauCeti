/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Topology.MetricSpace.RealTree.CodedTree
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.CodedTree
import TauCeti.MeasureTheory.Constructions.UnitInterval.Tent
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.LowerBounds
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Continuity
import TauCeti.Topology.MetricSpace.GromovHausdorff.Diameter

/-!
# Examples of classes of coded trees

* The tent of height `1` codes the segment `[0, 1]` with Lebesgue measure, rooted at `0`. It is at
  distance at least `1 / 2` from a point, and the Lipschitz bound is `6`.
* Multiplying a function by `1 + ε` moves its class by at most `6 |ε| ‖g‖`, for `ε` of any sign.
* The trees coded by a uniformly convergent sequence of functions converge.
* The class of the tree coded by a random continuous function is a random variable.
* When `g` is smallest at `0` and `g 0 = g 1`, the class of the tree coded by `g` depends
  continuously on the time at which it is re-rooted, and its unrooted class does not depend on it.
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

/-- When `g n` converges uniformly to `g₀`, the trees coded by `g n` converge to the tree coded by
`g₀`, with their roots and their mass measures. -/
example {g : ℕ → C(I, ℝ)} {g₀ : C(I, ℝ)} (h : Tendsto g atTop (𝓝 g₀)) :
    Tendsto (fun n ↦ codedTreeClass (g n)) atTop (𝓝 (codedTreeClass g₀)) :=
  (continuous_codedTreeClass.tendsto g₀).comp h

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

end TauCeti.Examples.CodedTree
