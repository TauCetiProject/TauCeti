/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} [IsManifold I n M]

/-- Lift a `C^n` chart splice to the manifold, preserving the original curve away from the join. -/
theorem exists_eqOn_left_eventuallyEq_const_contMDiffAt_of_eqOn_extChartAt
    {α : ℝ → M} {a l c t : ℝ} {k : ℝ → E} (ht0 : a < t) (hdl : l < t) (htc : t < c)
    (hαcont : ContinuousWithinAt α (Icc a c) a)
    (hα : ContMDiffOn 𝓘(ℝ) I n α (Ioo a t))
    (hsrc : MapsTo α (Icc l t) (extChartAt I (α c)).source)
    (heqL : EqOn k (extChartAt I (α c) ∘ α) (Icc l t))
    (heqR : k =ᶠ[𝓝 c] (fun _ ↦ extChartAt I (α c) (α c)))
    (hk : ∀ s ∈ Ioo l c, ContDiffAt ℝ n k s)
    (hkpos : MapsTo k (Ioo l c) (extChartAt I (α c)).target) :
    ∃ α', EqOn α' α (Iic t) ∧ α' =ᶠ[𝓝 c] (fun _ ↦ α c) ∧
      ContinuousOn α' (Icc a c) ∧ (∀ s ∈ Ioc a c, ContMDiffAt 𝓘(ℝ) I n α' s) ∧
      ∀ s ∈ Ioo l c, α' =ᶠ[𝓝 s] (extChartAt I (α c)).symm ∘ k := by
  let p := α c
  let e := extChartAt I p
  have hl : l < c := hdl.trans htc
  let α' : ℝ → M := fun s ↦ if s < l then α s else e.symm (k s)
  have hleft : EqOn α' α (Iic t) := by
    intro s hs
    by_cases hsl : s < l
    · simp [α', hsl]
    · simp only [α', hsl, ↓reduceIte, heqL ⟨le_of_not_gt hsl, hs⟩]
      exact e.left_inv (hsrc ⟨le_of_not_gt hsl, hs⟩)
  have hright : α' =ᶠ[𝓝 c] (fun _ ↦ α c) := by
    filter_upwards [Ioi_mem_nhds hl, heqR] with s hs hs'
    simp only [α', hs.not_gt, ↓reduceIte, hs']
    exact e.left_inv (mem_extChartAt_source p)
  have hα'germ : ∀ s ∈ Ioo l c, α' =ᶠ[𝓝 s] e.symm ∘ k := fun s hs ↦
    eventuallyEq_of_mem (Ioi_mem_nhds hs.1) fun _ hu ↦ by simp [α', hu.not_gt]
  have hα'd : ∀ s ∈ Ioc a c, ContMDiffAt 𝓘(ℝ) I n α' s := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hsc
    · exact contMDiffAt_const.congr_of_eventuallyEq hright
    by_cases hst : s < t
    · exact (hα.contMDiffAt (Ioo_mem_nhds hs.1 hst)).congr_of_eventuallyEq
        (hleft.eventuallyEq_of_mem (Iic_mem_nhds hst))
    have hsl : l < s := hdl.trans_le (le_of_not_gt hst)
    have hsK := hkpos ⟨hsl, hsc⟩
    have hsymm := contMDiffWithinAt_extChartAt_symm_target (I := I) (n := n) p hsK
    have hcomp := hsymm.comp s (hk s ⟨hsl, hsc⟩).contMDiffAt.contMDiffWithinAt hkpos
    exact (hcomp.contMDiffAt (Ioo_mem_nhds hsl hsc)).congr_of_eventuallyEq (hα'germ s ⟨hsl, hsc⟩)
  have hα'cont : ContinuousOn α' (Icc a c) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · exact hαcont.congr_of_eventuallyEq
        ((hleft.eventuallyEq_of_mem (Iic_mem_nhds ht0)).filter_mono nhdsWithin_le_nhds)
        (hleft ht0.le)
    · exact (hα'd s ⟨hs0, hs.2⟩).continuousAt.continuousWithinAt
  exact ⟨α', hleft, hright, hα'cont, hα'd, hα'germ⟩

end TauCeti.Manifold
