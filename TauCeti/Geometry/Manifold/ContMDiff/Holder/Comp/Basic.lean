/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Holder
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Topology.MetricSpace.Holder

/-!
# Composition of Hölder continuous maps between manifolds

For `k = 0` the chart Hölder class `C^{0,α}` of `TauCeti.ContMDiffHolderAt` is local Hölder
continuity in the preferred charts. If `f` is `C^{0,β}` at `x` and `g` is `C^{0,γ}` at `f x`, then
`g ∘ f` is `C^{0,γβ}` at `x` (`TauCeti.ContMDiffHolderAt.comp_of_order_zero`): in the charts at
`x`, `f x` and `g (f x)`, the representative of `g ∘ f` is the composite of the representatives of
`g` and `f` near `x`, and Hölder bounds compose with the product of the exponents. If one of the
two maps is `C^1`, it is `C^{0,1}`, and the composite has the exponent of the other
(`TauCeti.ContMDiffHolderAt.comp_of_order_zero_of_contMDiffAt_left`, `…_right`). Each statement
also has a form on sets (`ContMDiffHolderOn`) and a global form (`ContMDiffHolder`).
-/

public section

open Set
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti

variable {E E' E'' H H' H'' M N P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace P] [ChartedSpace H'' P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ E'' H''}
  {β γ : ℝ≥0} {f : M → N} {g : N → P} {x : M} {s : Set M} {t : Set N}

/-- **Composition of Hölder continuous maps.** If `f` is `C^{0,β}` at `x` and `g` is `C^{0,γ}`
at `f x`, then `g ∘ f` is `C^{0,γβ}` at `x`. -/
theorem ContMDiffHolderAt.comp_of_order_zero (hg : ContMDiffHolderAt J K 0 γ g (f x))
    (hf : ContMDiffHolderAt I J 0 β f x) : ContMDiffHolderAt I K 0 (γ * β) (g ∘ f) x := by
  obtain ⟨hgc, R, hR, Cg, hgdom, hgd, hgH⟩ := contMDiffHolderAt_iff.1 hg
  obtain ⟨hfc, r, hr, Cf, hfdom, hfd, hfH⟩ := contMDiffHolderAt_iff.1 hf
  rw [holderOnWith_iteratedFDerivWithin_zero_iff] at hgH hfH
  simp only [Nat.cast_zero, contDiffOn_zero] at hgd hfd
  set z := extChartAt I x x
  set F := writtenInExtChartAt I J x f
  set G := writtenInExtChartAt J K (f x) g
  set S := range I ∩ Metric.ball z r
  set T := range J ∩ Metric.ball (extChartAt J (f x) (f x)) R
  have hzS : z ∈ S :=
    ⟨extChartAt_target_subset_range x (mem_extChartAt_target x), Metric.mem_ball_self hr⟩
  have hFz : F z = extChartAt J (f x) (f x) := by
    simp [F, z, writtenInExtChartAt]
  obtain ⟨δ, hδ, hFδ⟩ := Metric.continuousWithinAt_iff.1 (hfd z hzS) R hR
  set U := range I ∩ Metric.ball z (min r δ)
  have hUS : U ⊆ S := inter_subset_inter_right _ (Metric.ball_subset_ball (min_le_left _ _))
  have hsrc (y : E) (hy : y ∈ U) : f ((extChartAt I x).symm y) ∈ (extChartAt J (f x)).source :=
    (hfdom (hUS hy)).2
  have hmaps : MapsTo F U T := by
    intro y hy
    refine ⟨extChartAt_target_subset_range (f x)
      ((extChartAt J (f x)).map_source (hsrc y hy)), ?_⟩
    rw [Metric.mem_ball, ← hFz]
    exact hFδ (hUS hy) (lt_of_lt_of_le (Metric.mem_ball.1 hy.2) (min_le_right _ _))
  have hleft (y : E) (hy : y ∈ U) :
      (extChartAt J (f x)).symm (F y) = f ((extChartAt I x).symm y) :=
    (extChartAt J (f x)).left_inv (hsrc y hy)
  have heq : EqOn (writtenInExtChartAt I K x (g ∘ f)) (G ∘ F) U := by
    intro y hy
    simp only [writtenInExtChartAt, Function.comp_apply, G] at hleft ⊢
    rw [hleft y hy]
  refine contMDiffHolderAt_iff.2
    ⟨hgc.comp hfc, min r δ, lt_min hr hδ, Cg * Cf ^ (γ : ℝ), ?_, ?_, ?_⟩
  · intro y hy
    refine ⟨(hfdom (hUS hy)).1, ?_⟩
    have := (hgdom (hmaps hy)).2
    simp only [mem_preimage, hleft y hy] at this
    exact this
  · simp only [Nat.cast_zero, contDiffOn_zero]
    exact ((hgd.comp (hfd.mono hUS) hmaps)).congr heq
  · rw [holderOnWith_iteratedFDerivWithin_zero_iff]
    exact (hgH.comp (hfH.mono hUS) hmaps).congr heq.symm

/-- **Composition of Hölder continuous maps on sets.** -/
theorem ContMDiffHolderOn.comp_of_order_zero (hg : ContMDiffHolderOn J K 0 γ g t)
    (hf : ContMDiffHolderOn I J 0 β f s) (hst : MapsTo f s t) :
    ContMDiffHolderOn I K 0 (γ * β) (g ∘ f) s :=
  contMDiffHolderOn_iff.2 fun x hx ↦
    (contMDiffHolderOn_iff.1 hg (f x) (hst hx)).comp_of_order_zero (contMDiffHolderOn_iff.1 hf x hx)

/-- **Composition of Hölder continuous maps.** If `f` is `C^{0,β}` and `g` is `C^{0,γ}`, then
`g ∘ f` is `C^{0,γβ}`. -/
theorem ContMDiffHolder.comp_of_order_zero (hg : ContMDiffHolder J K 0 γ g)
    (hf : ContMDiffHolder I J 0 β f) : ContMDiffHolder I K 0 (γ * β) (g ∘ f) :=
  contMDiffHolder_iff.2 fun x ↦
    (contMDiffHolder_iff.1 hg (f x)).comp_of_order_zero (contMDiffHolder_iff.1 hf x)

/-- If `g` is `C^1` at `f x` and `f` is `C^{0,β}` at `x`, then `g ∘ f` is `C^{0,β}` at `x`. -/
theorem ContMDiffHolderAt.comp_of_order_zero_of_contMDiffAt_left (hg : ContMDiffAt J K 1 g (f x))
    (hf : ContMDiffHolderAt I J 0 β f x) : ContMDiffHolderAt I K 0 β (g ∘ f) x := by
  simpa using
    (ContMDiffAt.contMDiffHolderAt_one (k := 0) (by simpa using hg)).comp_of_order_zero hf

/-- If `g` is `C^{0,γ}` at `f x` and `f` is `C^1` at `x`, then `g ∘ f` is `C^{0,γ}` at `x`. -/
theorem ContMDiffHolderAt.comp_of_order_zero_of_contMDiffAt_right
    (hg : ContMDiffHolderAt J K 0 γ g (f x)) (hf : ContMDiffAt I J 1 f x) :
    ContMDiffHolderAt I K 0 γ (g ∘ f) x := by
  simpa using hg.comp_of_order_zero
    (ContMDiffAt.contMDiffHolderAt_one (k := 0) (by simpa using hf))

/-- If `g` is `C^1` on an open set `t` and `f` is `C^{0,β}` on `s` with `MapsTo f s t`, then
`g ∘ f` is `C^{0,β}` on `s`. -/
theorem ContMDiffHolderOn.comp_of_order_zero_of_contMDiffOn_left (hg : ContMDiffOn J K 1 g t)
    (ht : IsOpen t) (hf : ContMDiffHolderOn I J 0 β f s) (hst : MapsTo f s t) :
    ContMDiffHolderOn I K 0 β (g ∘ f) s :=
  contMDiffHolderOn_iff.2 fun x hx ↦
    (contMDiffHolderOn_iff.1 hf x hx).comp_of_order_zero_of_contMDiffAt_left
      (hg.contMDiffAt (ht.mem_nhds (hst hx)))

/-- If `g` is `C^{0,γ}` on `t` and `f` is `C^1` on an open set `s` with `MapsTo f s t`, then
`g ∘ f` is `C^{0,γ}` on `s`. -/
theorem ContMDiffHolderOn.comp_of_order_zero_of_contMDiffOn_right
    (hg : ContMDiffHolderOn J K 0 γ g t) (hf : ContMDiffOn I J 1 f s) (hs : IsOpen s)
    (hst : MapsTo f s t) : ContMDiffHolderOn I K 0 γ (g ∘ f) s :=
  contMDiffHolderOn_iff.2 fun x hx ↦
    (contMDiffHolderOn_iff.1 hg (f x) (hst hx)).comp_of_order_zero_of_contMDiffAt_right
      (hf.contMDiffAt (hs.mem_nhds hx))

/-- If `g` is `C^1` and `f` is `C^{0,β}`, then `g ∘ f` is `C^{0,β}`. -/
theorem ContMDiffHolder.comp_of_order_zero_of_contMDiff_left (hg : ContMDiff J K 1 g)
    (hf : ContMDiffHolder I J 0 β f) : ContMDiffHolder I K 0 β (g ∘ f) :=
  contMDiffHolder_iff.2 fun x ↦
    (contMDiffHolder_iff.1 hf x).comp_of_order_zero_of_contMDiffAt_left (hg (f x))

/-- If `g` is `C^{0,γ}` and `f` is `C^1`, then `g ∘ f` is `C^{0,γ}`. -/
theorem ContMDiffHolder.comp_of_order_zero_of_contMDiff_right (hg : ContMDiffHolder J K 0 γ g)
    (hf : ContMDiff I J 1 f) : ContMDiffHolder I K 0 γ (g ∘ f) :=
  contMDiffHolder_iff.2 fun x ↦
    (contMDiffHolder_iff.1 hg (f x)).comp_of_order_zero_of_contMDiffAt_right (hf x)

end TauCeti
