/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Topology.MetricSpace.RealTree.CodedTree
public import TauCeti.Probability.BrownianMotion.Bridge.Minimum
public import TauCeti.Probability.BrownianMotion.ContinuumRandomTree
import TauCeti.Topology.Semicontinuity.CompactInfimum

/-!
# Examples for the Brownian continuum random tree

Let `e = vervaat g` be the Vervaat transform of a path `g`.

* For every `g`, and not only for almost every bridge path, `T_{2e}` is a real tree, the point
  visited at time `s` is at distance `2 e(s)` from the root, and the mass measure charges every
  nonempty open set.
* All distances in `T_{2e}` are twice those in `T_e`, and the tree coded by `(2 / a) e` has the
  class `crtClass (a⁻¹ • e)`.
* The tent of height `1` gives a tree of height `2`.
* The CRT is almost surely not a point: its height is positive.
* Almost surely, the CRT is path connected, and every ball of positive radius has positive mass.
-/

public section

open ContinuousMap MeasureTheory unitInterval

namespace TauCeti.Examples.CodedTree

/-- For every path `g`, the tree coded by twice its Vervaat transform is a real tree. -/
example (g : C(I, ℝ)) : IsRealTree (CodedTree ((2 : ℝ) • vervaat g)) :=
  isRealTree_codedTree _

/-- The point visited at time `s` is at distance `2 e(s)` from the root. -/
example (g : C(I, ℝ)) (s : I) :
    dist (CodedTree.root ((2 : ℝ) • vervaat g)) (CodedTree.proj ((2 : ℝ) • vervaat g) s) =
      2 * vervaat g s := by
  rw [CodedTree.dist_root_proj fun u ↦ by simpa using vervaat_nonneg g u]
  simp

/-- The mass measure charges every nonempty open set. -/
example (g : C(I, ℝ)) :
    (CodedTree.mass ((2 : ℝ) • vervaat g) :
      Measure (CodedTree ((2 : ℝ) • vervaat g))).IsOpenPosMeasure :=
  inferInstance

/-- Distances in `T_{2e}` are twice those in `T_e`. -/
example (e : C(I, ℝ)) (s t : I) :
    dist (CodedTree.proj ((2 : ℝ) • e) s) (CodedTree.proj ((2 : ℝ) • e) t) =
      2 * dist (CodedTree.proj e s) (CodedTree.proj e t) := by
  rw [CodedTree.dist_proj, CodedTree.dist_proj, codingDist_smul zero_le_two]

/-- For every real `a`, the tree coded by `(2 / a) e` has the class `crtClass (a⁻¹ • e)`. For
`a = 0` both coding functions are `0`, by the convention `2 / 0 = 0`, and code a point. -/
example (a : ℝ) (e : C(I, ℝ)) : codedTreeClass ((2 / a) • e) = crtClass (a⁻¹ • e) := by
  rw [crtClass_def, smul_smul, div_eq_mul_inv]

/-- The tent has height `1`, so the tree coded by twice the tent has height `2`. -/
example : (crtClass tent).height = 2 := by
  have h (s : I) : tent 0 ≤ tent s := by
    rw [tent_zero, tent_apply, ← coe_iccTent]
    exact nonneg _
  rw [height_crtClass h, iSup_tent, tent_zero, sub_zero, mul_one]

/-- The CRT is almost surely not a point: its height is positive. -/
example : ∀ᵐ p ∂crtMeasure, 0 < p.height := by
  obtain ⟨P, hb⟩ := exists_isBrownianBridge
  refine (hb.hasLaw_crtClass_vervaat.ae_iff
    (measurable_const.lt RootedGHPSpace.measurable_height)).1 ?_
  filter_upwards [hb.ae_pos_vervaat] with g hg
  rw [height_crtClass_vervaat]
  exact mul_pos two_pos <| (hg half (by norm_num) (by norm_num)).trans_le <|
    (vervaat g).continuous.le_ciSup_of_compactSpace _

/-- Almost surely, the CRT is path connected and its mass measure charges every ball of positive
radius, around any of its points. -/
example : ∀ᵐ p ∂crtMeasure, PathConnectedSpace p.Rep ∧
    ∀ (x : p.Rep) (r : ℝ), 0 < r → 0 < (p.measure : Measure p.Rep) (Metric.ball x r) := by
  filter_upwards [ae_isRealTree_rep_crtMeasure, ae_isOpenPosMeasure_measure_crtMeasure] with p hp _
  exact ⟨hp.pathConnectedSpace, fun x r hr ↦ Metric.measure_ball_pos _ x hr⟩

end TauCeti.Examples.CodedTree
