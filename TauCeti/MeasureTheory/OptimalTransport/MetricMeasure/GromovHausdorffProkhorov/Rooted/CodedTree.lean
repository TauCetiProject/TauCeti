/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Height
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Space.Scaling
public import TauCeti.Topology.MetricSpace.RealTree.Reroot
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.RealTree
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Estimates

/-!
# Coded trees as rooted measured metric spaces

A continuous function `g` on `I = [0, 1]` codes a compact real tree `T_g`, with the root `p_g(0)`
and the mass measure, the image of Lebesgue measure under the projection `p_g : I → T_g`. This file
defines its class `TauCeti.codedTreeClass g` in the rooted Gromov–Hausdorff–Prokhorov space and
shows that it depends on `g` in a Lipschitz way, for the uniform norm. Hence uniform convergence of
coding functions implies convergence of the trees with their roots and their mass measures, and the
class of the tree coded by a random continuous function is a random variable.

The two trees `T_g` and `T_h` are parametrized by the same measured space, `I` with Lebesgue
measure, and the distances `d_g` and `d_h` differ by at most `4 ‖g - h‖`. So comparing the measures
costs nothing more than comparing the distances.

## Main definition

* `TauCeti.codedTreeClass g`: the class of `T_g` with its root and its mass measure.

## Main statements

* `TauCeti.codedTreeClass_eq_toRootedGHPSpace`: if `P` maps `I` onto `X` with
  `d_g(s, t) = dist (P s) (P t)` and sends Lebesgue measure to `μ`, then `codedTreeClass g` is the
  class of `X` with the root `P 0` and the measure `μ`.
* `ContinuousMap.isRealTree_rep_codedTreeClass`,
  `ContinuousMap.isOpenPosMeasure_measure_codedTreeClass`: the chosen space in the class of `T_g` is
  a real tree, and its measure has full support.
* `TauCeti.height_codedTreeClass`: when `g` is smallest at `0`, the height of the class of `T_g` is
  `max g - g 0`.
* `TauCeti.height_codedTreeClass_smul`: for every `g` and `a ≥ 0`, the height of the class of
  `T_{a g}` is `a` times that of `T_g`.
* `TauCeti.diam_codedTreeClass`: the diameter of the class of `T_g` is the largest value of `d_g`.
* `TauCeti.dist_codedTreeClass_le`: the distance of the classes of `T_g` and `T_h` is at most
  `6 ‖g - h‖`. So `codedTreeClass` is Lipschitz (`TauCeti.lipschitzWith_codedTreeClass`), continuous
  and Borel measurable (`TauCeti.measurable_codedTreeClass`).
* `TauCeti.codedTreeClass_smul`: for `a ≥ 0`, the class of the tree coded by `a g` is the class of
  `T_g` scaled by `a`, with its root and its mass measure
  (`TauCeti.forgetRoot_codedTreeClass_smul` for the unrooted classes).
* `TauCeti.codedTreeClass_reroot`: when `g` is smallest at `0` and `g 0 = g 1`, the class of `T_g`
  with the root `p_g(u)` in place of `p_g(0)` is the class coded by the re-rooted function
  `TauCeti.reroot g hg u`.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper no. 14;
  read in arXiv:1202.5464v1, Proposition 3.3 and the remark after it, p. 6, for the measurability
  and the bound `6 ‖f - g‖ + |σ_f - σ_g|`, for continuous functions `f ≥ 0` on `[0, ∞)` with compact
  support and `f 0 = 0`, where `σ_f = sup {t | f t > 0}` and the measure comes from `[0, σ_f]`. Here
  both measures come from the whole interval `[0, 1]`, so the second term disappears, and `g` and
  `h` are arbitrary.
* J.-F. Le Gall, *Random trees and applications*, Probability Surveys 2 (2005), 245–311, Lemma 2.3,
  p. 273, for the re-rooting, and p. 277, for the measurability, both without measures.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  module `BGW.ContinuumTrees.CodingStability`, theorem `Coding.lipschitzWith_rootedMeasuredGHSpace`:
  an earlier formalization of the class of the coded tree, with the bound `6 ‖g - h‖`, its
  continuity and its measurability. Its module `BGW.ContinuumTrees.CodingScaling`, theorem
  `Coding.rootedMeasuredGHSpace_smul`, has the scaling of the class for positive factors.
-/

public section

noncomputable section

open MeasureTheory unitInterval

namespace TauCeti

/-- The class of the tree `T_g` coded by `g`, with its root `p_g(0)` and its mass measure, in the
rooted Gromov–Hausdorff–Prokhorov space. -/
def codedTreeClass (g : C(I, ℝ)) : RootedGHPSpace :=
  toRootedGHPSpace (CodedTree g) (CodedTree.root g) (CodedTree.mass g)

/-- The class of the coded tree is the class of `T_g` with its root and its mass measure. -/
theorem codedTreeClass_def (g : C(I, ℝ)) :
    codedTreeClass g = toRootedGHPSpace (CodedTree g) (CodedTree.root g) (CodedTree.mass g) :=
  (rfl)

/-- Forgetting the root gives the class of `T_g` with its mass measure. -/
@[simp]
theorem forgetRoot_codedTreeClass (g : C(I, ℝ)) :
    (codedTreeClass g).forgetRoot = toGHPSpace (CodedTree g) (CodedTree.mass g) := by
  rw [codedTreeClass_def, RootedGHPSpace.forgetRoot_toRootedGHPSpace]

/-- The chosen space in the class of a coded tree is a real tree. -/
theorem _root_.ContinuousMap.isRealTree_rep_codedTreeClass (g : C(I, ℝ)) :
    IsRealTree (codedTreeClass g).Rep := by
  rw [codedTreeClass_def, isRealTree_rep_toRootedGHPSpace_iff]
  exact isRealTree_codedTree g

/-- The measure of the chosen space in the class of a coded tree charges every nonempty open set. -/
instance _root_.ContinuousMap.isOpenPosMeasure_measure_codedTreeClass (g : C(I, ℝ)) :
    ((codedTreeClass g).measure : Measure (codedTreeClass g).Rep).IsOpenPosMeasure := by
  rw [codedTreeClass_def, isOpenPosMeasure_measure_toRootedGHPSpace_iff]
  infer_instance

/-- **Recognizing the class of a coded tree.** If `P` maps `[0, 1]` onto the compact metric space
`X`, with `d_g(s, t) = dist (P s) (P t)`, and sends Lebesgue measure to `μ`, then the class of `T_g`
is the class of `X` with the root `P 0` and the measure `μ`. -/
theorem codedTreeClass_eq_toRootedGHPSpace {g : C(I, ℝ)} {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : ProbabilityMeasure X} {P : I → X}
    (hP : ∀ s t, codingDist g s t = dist (P s) (P t)) (hsurj : Function.Surjective P)
    (hμ : MeasurePreserving P volume (μ : Measure X)) :
    codedTreeClass g = toRootedGHPSpace X (P 0) μ :=
  toRootedGHPSpace_eq_toRootedGHPSpace_iff.2 ⟨CodedTree.isometryEquiv g P hP hsurj,
    CodedTree.measurePreserving_isometryEquiv g hP hsurj hμ,
    CodedTree.isometryEquiv_root g P hP hsurj⟩

/-- When `g` is smallest at `0`, the height of the class of `T_g` is `max g - g 0`; for an excursion
this is `max g`. -/
theorem height_codedTreeClass {g : C(I, ℝ)} (h : ∀ s, g 0 ≤ g s) :
    (codedTreeClass g).height = (⨆ s, g s) - g 0 := by
  rw [codedTreeClass_def, RootedGHPSpace.height_toRootedGHPSpace, CodedTree.iSup_dist_root h]

/-- For `a ≥ 0`, the height of the class of `T_{a g}` is `a` times that of `T_g`. -/
theorem height_codedTreeClass_smul {a : ℝ} (ha : 0 ≤ a) (g : C(I, ℝ)) :
    (codedTreeClass (a • g)).height = a * (codedTreeClass g).height := by
  simp only [codedTreeClass_def, RootedGHPSpace.height_toRootedGHPSpace, CodedTree.root_def,
    ← (CodedTree.surjective_proj _).iSup_comp, CodedTree.dist_proj, codingDist_smul ha,
    Real.mul_iSup_of_nonneg ha]

/-- The diameter of the class of `T_g` is the largest value of
`d_g(s, t) = g s + g t - 2 m_g(s, t)`, where `m_g(s, t)` is the minimum of `g` between `s` and `t`
(`TauCeti.codingMin`). -/
theorem diam_codedTreeClass (g : C(I, ℝ)) :
    (codedTreeClass g).forgetRoot.toGHSpace.diam = ⨆ p : I × I, codingDist g p.1 p.2 := by
  simp [CodedTree.diam_univ]

/-- The function `0` codes a point. -/
@[simp]
theorem codedTreeClass_zero : codedTreeClass 0 = toRootedGHPSpace Unit () (diracProba ()) :=
  codedTreeClass_eq_toRootedGHPSpace (P := fun _ ↦ ()) (by simp) (fun _ ↦ ⟨0, rfl⟩)
    ⟨measurable_const, by simp [diracProba]⟩

/-- **The rooted Gromov–Hausdorff–Prokhorov bound for coded trees**
(Abraham, Delmas and Hoscheit, Proposition 3.3): the trees coded by `g` and `h`, with their roots
and their mass measures, are at distance at most `6 ‖g - h‖`. -/
theorem dist_codedTreeClass_le (g h : C(I, ℝ)) :
    dist (codedTreeClass g) (codedTreeClass h) ≤ 6 * ‖g - h‖ := by
  simp only [codedTreeClass_def, dist_toRootedGHPSpace, CodedTree.coe_mass, CodedTree.root_def]
  refine ((CodedTree.measurePreserving_proj g).aemeasurable.rootedGHPDist_le_of_denseRange
    (CodedTree.measurePreserving_proj h).aemeasurable (CodedTree.surjective_proj g).denseRange
    (CodedTree.surjective_proj h).denseRange (η := 2 * ‖g - h‖) (fun s t ↦ ?_) 0).trans_eq (by ring)
  rw [CodedTree.dist_proj, CodedTree.dist_proj]
  exact (abs_codingDist_sub_codingDist_le g h s t).trans_eq (by ring)

/-- The class of the coded tree is a `6`-Lipschitz function of the coding function, for the uniform
norm. -/
theorem lipschitzWith_codedTreeClass : LipschitzWith 6 codedTreeClass :=
  .of_dist_le_mul fun g h ↦ (dist_codedTreeClass_le g h).trans_eq (by simp [dist_eq_norm])

/-- The class of the coded tree is a continuous function of the coding function, for the uniform
norm. -/
@[continuity, fun_prop]
theorem continuous_codedTreeClass : Continuous codedTreeClass :=
  lipschitzWith_codedTreeClass.continuous

/-- The class of the coded tree is a Borel measurable function of the coding function. So the class
of the tree coded by a random continuous function is a random variable. -/
@[fun_prop]
theorem measurable_codedTreeClass : Measurable codedTreeClass :=
  continuous_codedTreeClass.measurable

/-- **Scaling a coded tree.** For `a ≥ 0`, the class of the tree coded by `a g` is the class of the
tree coded by `g` with distances multiplied by `a`, and the same root and mass measure. For `a = 0`
both are the class of a point. -/
theorem codedTreeClass_smul {a : ℝ} (ha : 0 ≤ a) (g : C(I, ℝ)) :
    codedTreeClass (a • g) = (codedTreeClass g).scale a := by
  obtain ⟨e, he, her⟩ := toRootedGHPSpace_eq_toRootedGHPSpace_iff.1 <|
    (codedTreeClass_def g).symm.trans (codedTreeClass g).toRootedGHPSpace_rep.symm
  obtain ⟨h, hh, hhd, hhm, hhr⟩ := (codedTreeClass g).exists_surjective_measurePreserving_scale a
  -- The map `h ∘ e ∘ p_g` parametrizes the scaled space, with the distances `a d_g = d_{a g}`.
  have hdist (s t : I) : codingDist (a • g) s t =
      dist (h (e (CodedTree.proj g s))) (h (e (CodedTree.proj g t))) := by
    rw [hhd, e.dist_eq, CodedTree.dist_proj, abs_of_nonneg ha, codingDist_smul ha]
  rw [codedTreeClass_eq_toRootedGHPSpace hdist
      (hh.comp (e.surjective.comp (CodedTree.surjective_proj g)))
      (hhm.comp (he.comp (CodedTree.measurePreserving_proj g))),
    ← CodedTree.root_def, her, hhr, RootedGHPSpace.toRootedGHPSpace_rep]

/-- For `a ≥ 0`, the unrooted class of the tree coded by `a g` is the unrooted class of the tree
coded by `g` with distances multiplied by `a`. -/
theorem forgetRoot_codedTreeClass_smul {a : ℝ} (ha : 0 ≤ a) (g : C(I, ℝ)) :
    (codedTreeClass (a • g)).forgetRoot = (codedTreeClass g).forgetRoot.scale a := by
  rw [codedTreeClass_smul ha, RootedGHPSpace.forgetRoot_scale]

/-- **The class of a re-rooted coded tree** (Le Gall, Lemma 2.3, without the measure): when
`d_g(0, 1) = 0`, that is, when `g` is smallest at `0` and `g 0 = g 1`, the tree coded by
`reroot g hg u` has the class of `T_g` with its mass measure and the root `p_g(u)`. -/
@[simp]
theorem codedTreeClass_reroot {g : C(I, ℝ)} (hg : codingDist g 0 1 = 0) (u : I) :
    codedTreeClass (reroot g hg u) =
      toRootedGHPSpace (CodedTree g) (CodedTree.proj g u) (CodedTree.mass g) :=
  toRootedGHPSpace_eq_toRootedGHPSpace_iff.2 ⟨CodedTree.rerootIsometryEquiv g hg u,
    CodedTree.measurePreserving_rerootIsometryEquiv hg u, CodedTree.rerootIsometryEquiv_root hg u⟩

end TauCeti
