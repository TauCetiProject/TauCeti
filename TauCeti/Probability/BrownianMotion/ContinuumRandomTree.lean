/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.CodedTree
public import TauCeti.Probability.BrownianMotion.Bridge.Standard
public import TauCeti.Probability.BrownianMotion.Excursion
public import TauCeti.Topology.ContinuousMap.Vervaat
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.RealTree
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Polish
import TauCeti.Probability.BrownianMotion.Excursion.Vervaat

/-!
# The Brownian continuum random tree

The *Brownian continuum random tree* (CRT) of Aldous is the random compact real tree `T_{2e}` coded
by twice a normalized Brownian excursion `e`, with its root and its mass measure. In the definition,
`e` is the Vervaat transform `vervaat b` of a Brownian bridge `b` on `[0, 1]`: the bridge shifted
cyclically to its first minimum. By Vervaat's theorem
(`TauCeti.IsBrownianBridge.isNormalizedExcursion_vervaat`) it is a normalized Brownian excursion,
and every normalized excursion gives the same random tree in law.

For a continuous function `e` on `[0, 1]`, `TauCeti.crtClass e` is the class of `T_{2e}` in the
rooted Gromov–Hausdorff–Prokhorov space. It depends on `e` in a Lipschitz way. So
`crtClass (vervaat b)` is a random variable, and its law `TauCeti.crtMeasure` is a probability
measure on that space. The law does not depend on the bridge `b` or on the probability space on
which it is defined.

## Normalization

With the factor `2`, the distance of the root to the point visited at time `s` is `2 e(s)`. Le Gall
calls CRT the tree `T_e`, in which all distances are half those of `T_{2e}`.

## Main definitions

* `TauCeti.crtClass e`: the class of the tree coded by `2 e`, with its root and its mass measure.
* `TauCeti.crtMeasure`: the law of the Brownian continuum random tree.

## Main results

* `TauCeti.crtClass_eq_toRootedGHPSpace`: if `P` maps `[0, 1]` onto `X` with
  `2 d_e(s, t) = dist (P s) (P t)` and sends Lebesgue measure to `μ`, then `crtClass e` is the class
  of `X` with the root `P 0` and the measure `μ`.
* `TauCeti.lipschitzWith_crtClass`: `crtClass` is `12`-Lipschitz for the uniform norm, hence
  continuous and Borel measurable.
* `TauCeti.IsBrownianBridge.hasLaw_crtClass_vervaat`: for every Brownian bridge `b`, the random
  class `crtClass (vervaat b)` has law `crtMeasure`.
* `TauCeti.IsNormalizedExcursion.hasLaw_crtClass`: for every normalized excursion `e`, the random
  class `crtClass e` has law `crtMeasure`.
* `ContinuousMap.isRealTree_rep_crtClass`, `ContinuousMap.isOpenPosMeasure_measure_crtClass`: for
  every continuous `e`, the chosen space in the class of `T_{2e}` is a real tree, and its measure
  has full support.
* `TauCeti.ae_isRealTree_rep_crtMeasure`, `TauCeti.ae_isOpenPosMeasure_measure_crtMeasure`: the CRT
  is almost surely a real tree, and its mass measure almost surely has full support.
* `TauCeti.height_crtClass_vervaat`, `TauCeti.IsBrownianBridge.map_height_crtMeasure`: the height of
  the CRT is `2 max e`, for every path and hence in law.
* `TauCeti.diam_crtClass`, `TauCeti.IsBrownianBridge.map_diam_crtMeasure`: the diameter of the CRT
  is `2 max (e s + e t - 2 min e)`, where the maximum is over the times `s` and `t` and the minimum
  is between them, for every path and hence in law.

## References

* D. Aldous, *The continuum random tree III*, Ann. Probab. 21 (1993), 248–289, Theorem 23, p. 280,
  for the normalization `T_{2e}`.
* J.-F. Le Gall, *Random trees and applications*, Probability Surveys 2 (2005), 245–311,
  Definition 2.2 and the remark after it, p. 277, for the CRT as a coded tree and the comparison of
  the normalizations.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  module `BGW.ContinuumTrees.VervaatBridge`, `VervaatBridge.tree`, `VervaatBridge.treeLaw` and
  `VervaatBridge.hasLaw_tree`: an earlier formalization of the tree coded by twice the Vervaat
  transform of the Brownian bridge, and of its law. In the module
  `BGW.ContinuumTrees.StandardBrownianExcursion`, `treeLaw_eq_vervaatBridge` compares it with the
  tree coded by twice the excursion.
-/

public section

noncomputable section

open ContinuousMap MeasureTheory ProbabilityTheory unitInterval

namespace TauCeti

/-! ### The tree coded by twice a function -/

/-- The class of the tree `T_{2e}` coded by `2 e`, with its root and its mass measure, in the rooted
Gromov–Hausdorff–Prokhorov space. For a random path `e` that is a normalized Brownian excursion,
this is the **Brownian continuum random tree**. -/
def crtClass (e : C(I, ℝ)) : RootedGHPSpace :=
  codedTreeClass ((2 : ℝ) • e)

/-- `crtClass e` is the class of the tree coded by `2 e`. -/
theorem crtClass_def (e : C(I, ℝ)) : crtClass e = codedTreeClass ((2 : ℝ) • e) :=
  (rfl)

/-- **Recognizing the class of `T_{2e}`.** If `P` maps `[0, 1]` onto the compact metric space `X`,
with `2 d_e(s, t) = dist (P s) (P t)`, and sends Lebesgue measure to `μ`, then `crtClass e` is the
class of `X` with the root `P 0` and the measure `μ`. -/
theorem crtClass_eq_toRootedGHPSpace {e : C(I, ℝ)} {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : ProbabilityMeasure X} {P : I → X}
    (hP : ∀ s t, 2 * codingDist e s t = dist (P s) (P t)) (hsurj : Function.Surjective P)
    (hμ : MeasurePreserving P volume (μ : Measure X)) :
    crtClass e = toRootedGHPSpace X (P 0) μ :=
  codedTreeClass_eq_toRootedGHPSpace
    (fun s t ↦ (codingDist_smul zero_le_two e s t).trans (hP s t)) hsurj hμ

/-- The function `0` codes a point. -/
@[simp]
theorem crtClass_zero : crtClass 0 = toRootedGHPSpace Unit () (diracProba ()) := by
  rw [crtClass_def, smul_zero, codedTreeClass_zero]

/-- The chosen space in the class of `T_{2e}` is a real tree, for every continuous `e`. -/
theorem _root_.ContinuousMap.isRealTree_rep_crtClass (e : C(I, ℝ)) :
    IsRealTree (crtClass e).Rep := by
  rw [crtClass_def]
  exact ((2 : ℝ) • e).isRealTree_rep_codedTreeClass

/-- The measure of the chosen space in the class of `T_{2e}` charges every nonempty open set, for
every continuous `e`. -/
instance _root_.ContinuousMap.isOpenPosMeasure_measure_crtClass (e : C(I, ℝ)) :
    ((crtClass e).measure : Measure (crtClass e).Rep).IsOpenPosMeasure := by
  rw [crtClass_def]
  infer_instance

/-- When `e` is smallest at `0`, the height of the class of `T_{2e}` is `2 (max e - e 0)`. -/
theorem height_crtClass {e : C(I, ℝ)} (h : ∀ s, e 0 ≤ e s) :
    (crtClass e).height = 2 * ((⨆ s, e s) - e 0) := by
  rw [crtClass_def, height_codedTreeClass_smul zero_le_two, height_codedTreeClass h]

/-- The diameter of the class of `T_{2e}` is `2 max d_e`, where
`d_e(s, t) = e s + e t - 2 m_e(s, t)` and `m_e(s, t)` is the minimum of `e` between `s` and `t`
(`TauCeti.codingMin`). -/
theorem diam_crtClass (e : C(I, ℝ)) :
    (crtClass e).forgetRoot.toGHSpace.diam = 2 * ⨆ p : I × I, codingDist e p.1 p.2 := by
  rw [crtClass_def, diam_codedTreeClass, iSup_codingDist_smul zero_le_two]

/-- The class of `T_{2e}` is a `12`-Lipschitz function of `e`, for the uniform norm. -/
theorem lipschitzWith_crtClass : LipschitzWith 12 crtClass := by
  have h := lipschitzWith_codedTreeClass.comp (lipschitzWith_smul (β := C(I, ℝ)) (2 : ℝ))
  have h12 : (6 : NNReal) * ‖(2 : ℝ)‖₊ = 12 := by
    rw [Real.nnNorm_ofNat]
    norm_num
  rwa [h12, Function.comp_def, ← funext crtClass_def] at h

/-- The class of `T_{2e}` is a continuous function of `e`, for the uniform norm. -/
@[continuity, fun_prop]
theorem continuous_crtClass : Continuous crtClass :=
  lipschitzWith_crtClass.continuous

/-- The class of `T_{2e}` is a Borel measurable function of `e`. -/
@[fun_prop]
theorem measurable_crtClass : Measurable crtClass :=
  continuous_crtClass.measurable

/-! ### The Vervaat transform and the law of the CRT -/

/-- The height of the tree coded by twice the Vervaat transform `e` of a path is `2 max e`. -/
@[simp]
theorem height_crtClass_vervaat (g : C(I, ℝ)) :
    (crtClass (vervaat g)).height = 2 * ⨆ t, vervaat g t := by
  rw [height_crtClass fun s ↦ by simpa using vervaat_nonneg g s, vervaat_apply_zero, sub_zero]

/-- **The law of the Brownian continuum random tree**, on the rooted Gromov–Hausdorff–Prokhorov
space: the law of `crtClass (vervaat b)` for the standard Brownian bridge `b`. By
`TauCeti.IsBrownianBridge.hasLaw_crtClass_vervaat`, any Brownian bridge gives the same law. -/
def crtMeasure : Measure RootedGHPSpace :=
  standardBrownianBridgeMeasure.map fun g ↦ crtClass (vervaat g)

/-- The defining formula of the law of the CRT. -/
theorem crtMeasure_def :
    crtMeasure = standardBrownianBridgeMeasure.map fun g ↦ crtClass (vervaat g) :=
  (rfl)

/-- The class of the tree coded by twice the Vervaat transform is a Borel measurable function of the
path. -/
theorem measurable_crtClass_vervaat : Measurable fun g : C(I, ℝ) ↦ crtClass (vervaat g) :=
  measurable_crtClass.comp measurable_vervaat

instance : IsProbabilityMeasure crtMeasure := by
  rw [crtMeasure_def]
  infer_instance

variable {Ω : Type*} [MeasurableSpace Ω] {b : Ω → C(I, ℝ)} {P : Measure Ω}

/-- **The CRT of a Brownian bridge.** For every Brownian bridge `b`, on any probability space, the
class of the tree coded by twice the Vervaat transform of `b` has law `crtMeasure`. -/
theorem IsBrownianBridge.hasLaw_crtClass_vervaat (hb : IsBrownianBridge b P) :
    HasLaw (fun ω ↦ crtClass (vervaat (b ω))) crtMeasure P := by
  rw [crtMeasure_def]
  exact (hasLaw_map measurable_crtClass_vervaat.aemeasurable).fun_comp hb.hasLaw

/-- **The CRT of a normalized excursion.** For every normalized Brownian excursion `e`, on any
probability space, the class of the tree coded by `2 e` has law `crtMeasure`. -/
theorem IsNormalizedExcursion.hasLaw_crtClass {e : Ω → C(I, ℝ)} (he : IsNormalizedExcursion e P) :
    HasLaw (fun ω ↦ crtClass (e ω)) crtMeasure P := by
  obtain ⟨Q, hb⟩ := exists_isBrownianBridge
  exact ((he.iff_identDistrib.1 hb.isNormalizedExcursion_vervaat).comp measurable_crtClass).hasLaw
    hb.hasLaw_crtClass_vervaat

/-- **The CRT is almost surely a real tree.** -/
theorem ae_isRealTree_rep_crtMeasure : ∀ᵐ p ∂crtMeasure, IsRealTree p.Rep := by
  rw [crtMeasure_def, ae_map_iff measurable_crtClass_vervaat.aemeasurable
    isClosed_setOf_isRealTree_rootedGHPSpace.measurableSet]
  exact .of_forall fun g ↦ (vervaat g).isRealTree_rep_crtClass

/-- **The mass measure of the CRT has full support**: almost surely, it charges every nonempty open
set of the tree. -/
theorem ae_isOpenPosMeasure_measure_crtMeasure :
    ∀ᵐ p ∂crtMeasure, (p.measure : Measure p.Rep).IsOpenPosMeasure := by
  rw [crtMeasure_def, ae_map_iff measurable_crtClass_vervaat.aemeasurable
    RootedGHPSpace.isGδ_setOf_isOpenPosMeasure.measurableSet]
  exact .of_forall fun g ↦ (vervaat g).isOpenPosMeasure_measure_crtClass

/-- **The height of the CRT** has the law of `2 max e`, where `e` is the Vervaat transform of a
Brownian bridge. -/
theorem IsBrownianBridge.map_height_crtMeasure (hb : IsBrownianBridge b P) :
    crtMeasure.map RootedGHPSpace.height = P.map fun ω ↦ 2 * ⨆ t, vervaat (b ω) t := by
  have h := (hasLaw_map (P := crtMeasure)
    RootedGHPSpace.measurable_height.aemeasurable).fun_comp hb.hasLaw_crtClass_vervaat
  simpa only [height_crtClass_vervaat] using h.map_eq.symm

/-- **The diameter of the CRT** has the law of `2 max d_e`, where `e` is the Vervaat transform of a
Brownian bridge, `d_e(s, t) = e s + e t - 2 m_e(s, t)` and `m_e(s, t)` is the minimum of `e` between
`s` and `t` (`TauCeti.codingMin`). -/
theorem IsBrownianBridge.map_diam_crtMeasure (hb : IsBrownianBridge b P) :
    crtMeasure.map (fun p ↦ p.forgetRoot.toGHSpace.diam) =
      P.map fun ω ↦ 2 * ⨆ p : I × I, codingDist (vervaat (b ω)) p.1 p.2 := by
  have h := (hasLaw_map (P := crtMeasure)
    RootedGHPSpace.measurable_diam_toGHSpace_forgetRoot.aemeasurable).fun_comp
      hb.hasLaw_crtClass_vervaat
  simpa only [diam_crtClass] using h.map_eq.symm

end TauCeti
