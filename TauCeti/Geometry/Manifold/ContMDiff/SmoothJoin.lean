/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Curve
import Mathlib.Algebra.Order.Interval.Set.Group
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Local smoothing of a manifold curve join

A splice that stays in the chart target lifts to a curve on the manifold, preserving the
unchanged part and constant near the spliced endpoint.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Lift a chart splice to the manifold, preserving the original curve away from the join. -/
theorem exists_eqOn_left_eventuallyEq_const_contMDiffAt_of_eqOn_extChartAt
    {α : ℝ → M} {a l c d : ℝ} {k : ℝ → E} (hl0 : a < l) (hdl : l < c - 2 * d) (hd : 0 < d)
    (hαcont : ContinuousOn α (Icc a c)) (hα : ContMDiffOn 𝓘(ℝ) I 1 α (Ioo a c))
    (hsrc : MapsTo α (Icc l c) (extChartAt I (α c)).source)
    (heqL : EqOn k (extChartAt I (α c) ∘ α) (Iic (c - 2 * d)))
    (heqR : EqOn k (fun _ ↦ extChartAt I (α c) (α c)) (Ici (c - d)))
    (hk : ∀ s ∈ Ioc l c, ContDiffAt ℝ 1 k s)
    (hkpos : MapsTo k (Icc l c) (extChartAt I (α c)).target) :
    ∃ α', EqOn α' α (Iic (c - 2 * d)) ∧ α' =ᶠ[𝓝 c] (fun _ ↦ α c) ∧
      ContinuousOn α' (Icc a c) ∧ (∀ s ∈ Ioc a c, ContMDiffAt 𝓘(ℝ) I 1 α' s) ∧
      ∀ s ∈ Ioo l c, α' =ᶠ[𝓝 s] (extChartAt I (α c)).symm ∘ k := by
  let p := α c
  let e := extChartAt I p
  let t := c - 2 * d
  have htc : t < c := by dsimp [t]; linarith
  have ht0 : a < t := hl0.trans hdl
  have hl : l < c := hdl.trans htc
  let α' : ℝ → M := fun s ↦ if s < l then α s else e.symm (k s)
  have hleft : EqOn α' α (Iic t) := by
    intro s hs
    by_cases hsl : s < l
    · simp [α', hsl]
    · simp only [α', hsl, ↓reduceIte, heqL hs]
      exact e.left_inv (hsrc ⟨le_of_not_gt hsl, hs.trans htc.le⟩)
  have hright : α' =ᶠ[𝓝 c] (fun _ ↦ α c) := by
    have hcd := sub_lt_self c hd
    filter_upwards [Ioi_mem_nhds hl, Ici_mem_nhds hcd] with s hs hs'
    simp only [α', hs.not_gt, ↓reduceIte, heqR hs']
    exact e.left_inv (mem_extChartAt_source p)
  have hα'germ : ∀ s ∈ Ioo l c, α' =ᶠ[𝓝 s] e.symm ∘ k := fun s hs ↦
    eventuallyEq_of_mem (Ioi_mem_nhds hs.1) fun _ hu ↦ by simp [α', hu.not_gt]
  have hα'd : ∀ s ∈ Ioc a c, ContMDiffAt 𝓘(ℝ) I 1 α' s := by
    intro s hs
    by_cases hst : s < t
    · exact (hα.contMDiffAt (Ioo_mem_nhds hs.1 (hst.trans htc))).congr_of_eventuallyEq
        (hleft.eventuallyEq_of_mem (Iic_mem_nhds hst))
    have hsl : l < s := hdl.trans_le (le_of_not_gt hst)
    have hsK := hkpos ⟨hsl.le, hs.2⟩
    have hsymm := (contMDiffOn_extChartAt_symm (I := I) (n := 1) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hsK)
    have heq : α' =ᶠ[𝓝 s] e.symm ∘ k := eventuallyEq_of_mem (Ioi_mem_nhds hsl)
      fun _ hu ↦ by simp [α', hu.not_gt]
    exact (hsymm.comp s (hk s ⟨hsl, hs.2⟩).contMDiffAt).congr_of_eventuallyEq heq
  have hα'cont : ContinuousOn α' (Icc a c) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · exact (hαcont a ⟨le_rfl, (ht0.trans htc).le⟩).congr_of_eventuallyEq
        ((hleft.eventuallyEq_of_mem (Iic_mem_nhds ht0)).filter_mono nhdsWithin_le_nhds)
        (hleft ht0.le)
    · exact (hα'd s ⟨hs0, hs.2⟩).continuousAt.continuousWithinAt
  exact ⟨α', hleft, hright, hα'cont, hα'd, hα'germ⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Lift an initial chart splice to a manifold curve preserving the unchanged tail.
The lifted curve is constant near the initial endpoint, with the prescribed chart germ inside
the splice interval. -/
theorem exists_eqOn_right_eventuallyEq_const_contMDiffAt_of_eqOn_extChartAt
    {β : ℝ → M} {k : ℝ → E} {c u b d : ℝ} (hd : 0 < d)
    (hdu : c + 2 * d < u) (hub : u < b)
    (hβcont : ContinuousOn β (Icc c b)) (hβ : ContMDiffOn 𝓘(ℝ) I 1 β (Ioo c b))
    (hsrc : MapsTo β (Icc c u) (extChartAt I (β c)).source)
    (heqL : EqOn k (fun _ ↦ extChartAt I (β c) (β c)) (Iic (c + d)))
    (heqR : EqOn k (extChartAt I (β c) ∘ β) (Ici (c + 2 * d)))
    (hk : ∀ s ∈ Ico c u, ContDiffAt ℝ 1 k s)
    (hkpos : MapsTo k (Icc c u) (extChartAt I (β c)).target) :
    ∃ β', EqOn β' β (Ici (c + 2 * d)) ∧ β' =ᶠ[𝓝 c] (fun _ ↦ β c) ∧
      ContinuousOn β' (Icc c b) ∧ (∀ s ∈ Ico c b, ContMDiffAt 𝓘(ℝ) I 1 β' s) ∧
      ∀ s ∈ Ioo c u, β' =ᶠ[𝓝 s] (extChartAt I (β c)).symm ∘ k := by
  have hcc (x y : ℝ) : MapsTo (fun s : ℝ ↦ -s) (Icc (-y) (-x)) (Icc x y) :=
    fun _ hs ↦ by simpa only [Set.neg_mem_Icc_iff] using hs
  have hoo : MapsTo (fun s : ℝ ↦ -s) (Ioo (-b) (-c)) (Ioo c b) :=
    fun _ hs ↦ by simpa only [Set.neg_mem_Ioo_iff] using hs
  obtain ⟨γ, hγL, hγR, hγcont, hγd, hγgerm⟩ :=
    exists_eqOn_left_eventuallyEq_const_contMDiffAt_of_eqOn_extChartAt (I := I)
      (α := fun s ↦ β (-s)) (k := fun s ↦ k (-s)) (a := -b) (l := -u) (c := -c)
      (neg_lt_neg hub) (by linarith) hd (hβcont.comp continuous_neg.continuousOn (hcc c b))
      (hβ.comp contDiff_neg.contMDiff.contMDiffOn hoo)
      (by simpa only [Function.comp_def, neg_neg] using hsrc.comp (hcc c u))
      (fun s hs ↦ by
        have hs' : c + 2 * d ≤ -s := by linarith [mem_Iic.mp hs]
        simpa only [neg_neg, Function.comp_apply] using heqR (mem_Ici.mpr hs'))
      (fun s hs ↦ by
        have hs' : -s ≤ c + d := by linarith [mem_Ici.mp hs]
        simpa only [neg_neg] using heqL (mem_Iic.mpr hs'))
      (fun s hs ↦ (hk (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s
        contDiff_neg.contDiffAt)
      (by simpa only [Function.comp_def, neg_neg] using hkpos.comp (hcc c u))
  refine ⟨fun s ↦ γ (-s), ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hs' : -s ≤ -c - 2 * d := by linarith [mem_Ici.mp hs]
    simpa only [neg_neg] using hγL (mem_Iic.mpr hs')
  · simpa only [Function.comp_def, neg_neg] using hγR.comp_tendsto
      (continuousAt_neg (x := c)).tendsto
  · exact hγcont.comp continuous_neg.continuousOn (fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  · intro s hs
    exact (hγd (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s
      contDiff_neg.contMDiff.contMDiffAt
  · intro s hs
    have h := hγgerm (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simpa only [Function.comp_def, neg_neg] using h.comp_tendsto (continuousAt_neg (x := s)).tendsto

end TauCeti.Manifold
