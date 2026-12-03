/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Holder
import Mathlib.Analysis.Calculus.ContDiff.Comp
import TauCeti.Analysis.Holder.FaaDiBruno
import TauCeti.Geometry.Manifold.ContMDiff.Holder.Comp

/-!
# Composition of `C^{k,α}` maps between manifolds

For `1 ≤ k` and `α ≤ 1`, if `f` is `C^{k,α}` at `x` and `g` is `C^{k,α}` at `f x`, then `g ∘ f` is
`C^{k,α}` at `x` (`TauCeti.ContMDiffHolderAt.comp`). In the preferred charts at `x`, `f x` and
`g (f x)` the representative of `g ∘ f` is the composite of the representatives of `g` and `f` on a
small relative ball, which is convex; the Euclidean Hölder chain rule
`TauCeti.exists_holderOnWith_iteratedFDerivWithin_comp_of_convex` then bounds the `k`th derivative
of the composite near the base point. Boundary and corners are allowed.

Since a `C^{k+1}` map is `C^{k,1}`, pre- and postcomposition with `C^{k+1}` maps, in particular with
smooth maps, preserve `C^{k,α}` for `1 ≤ k` and `α ≤ 1`
(`ContMDiffAt.comp_contMDiffHolderAt`, `TauCeti.ContMDiffHolderAt.comp_contMDiffAt`).
For `α ≤ 1`, simultaneous pre- and postcomposition with `C^{k+1}` maps preserves pointwise
`C^{k,α}` regularity also at order zero (`TauCeti.ContMDiffHolderAt.comp_contMDiffAt_of_succ`).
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
  {k : ℕ} {α : ℝ≥0} {f : M → N} {g : N → P} {x : M}

/-- **Composition of `C^{k,α}` maps.** For `1 ≤ k` and `α ≤ 1`, if `f` is `C^{k,α}` at `x` and
`g` is `C^{k,α}` at `f x`, then `g ∘ f` is `C^{k,α}` at `x`. -/
theorem ContMDiffHolderAt.comp (hk : 1 ≤ k) (hα : α ≤ 1)
    (hg : ContMDiffHolderAt J K k α g (f x)) (hf : ContMDiffHolderAt I J k α f x) :
    ContMDiffHolderAt I K k α (g ∘ f) x := by
  obtain ⟨hgc, R, hR, Cg, hgdom, hgd, hgH⟩ := contMDiffHolderAt_iff.1 hg
  obtain ⟨hfc, r, hr, Cf, hfdom, hfd, hfH⟩ := contMDiffHolderAt_iff.1 hf
  set z := extChartAt I x x
  set F := writtenInExtChartAt I J x f
  set G := writtenInExtChartAt J K (f x) g
  set S := range I ∩ Metric.ball z r
  set T := range J ∩ Metric.ball (extChartAt J (f x) (f x)) R
  have hzS : z ∈ S :=
    ⟨extChartAt_target_subset_range x (mem_extChartAt_target x), Metric.mem_ball_self hr⟩
  have hFz : F z = extChartAt J (f x) (f x) := by simp [F, z, writtenInExtChartAt]
  obtain ⟨δ, hδ, hFδ⟩ := Metric.continuousWithinAt_iff.1 (hfd.continuousOn z hzS) R hR
  set U := range I ∩ Metric.ball z (min r δ)
  have hUS : U ⊆ S := inter_subset_inter_right _ (Metric.ball_subset_ball (min_le_left _ _))
  have hzU : z ∈ U := ⟨hzS.1, Metric.mem_ball_self (lt_min hr hδ)⟩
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
  have hFU : ContDiffOn ℝ k F U := hfd.mono hUS
  have hFH : HolderOnWith Cf α (iteratedFDerivWithin ℝ k F U) U :=
    holderOnWith_iteratedFDerivWithin_inter_ball_of_le (min_le_left _ _) hfd (hfH.mono hUS)
  obtain ⟨ρ, hρ, L, hL⟩ := exists_holderOnWith_iteratedFDerivWithin_comp_of_convex
    (by omega) hα (I.convex_range.inter (convex_ball _ _)) hzU
    (I.uniqueDiffOn.inter Metric.isOpen_ball) (J.uniqueDiffOn.inter Metric.isOpen_ball)
    hFU hgd hmaps self_mem_nhdsWithin self_mem_nhdsWithin hFH hgH
  have hGF : ContDiffOn ℝ k (G ∘ F) U := hgd.comp hFU hmaps
  set W := range I ∩ Metric.ball z (min (min r δ) ρ)
  have hWU : W ⊆ U := inter_subset_inter_right _ (Metric.ball_subset_ball (min_le_left _ _))
  have hWρ : W ⊆ U ∩ Metric.ball z ρ := fun y hy ↦
    ⟨hWU hy, Metric.ball_subset_ball (min_le_right _ _) hy.2⟩
  refine contMDiffHolderAt_iff.2
    ⟨hgc.comp hfc, min (min r δ) ρ, lt_min (lt_min hr hδ) hρ, L, ?_, ?_, ?_⟩
  · refine fun y hy ↦ ⟨(hfdom (hUS (hWU hy))).1, ?_⟩
    simpa only [mem_preimage, Function.comp_apply, hleft y (hWU hy)] using
      (hgdom (hmaps (hWU hy))).2
  · exact (hGF.mono hWU).congr (heq.mono hWU)
  · exact (holderOnWith_iteratedFDerivWithin_inter_ball_of_le (min_le_left _ _) hGF
      (hL.mono hWρ)).congr fun a ha ↦ (iteratedFDerivWithin_congr (heq.mono hWU) ha _).symm

/-- **Composition of `C^{k,α}` maps.** For `1 ≤ k` and `α ≤ 1`, the composite of two `C^{k,α}`
maps is `C^{k,α}`. -/
theorem ContMDiffHolder.comp (hk : 1 ≤ k) (hα : α ≤ 1) (hg : ContMDiffHolder J K k α g)
    (hf : ContMDiffHolder I J k α f) : ContMDiffHolder I K k α (g ∘ f) :=
  contMDiffHolder_iff.2 fun x ↦
    (contMDiffHolder_iff.1 hg (f x)).comp hk hα (contMDiffHolder_iff.1 hf x)

/-- Postcomposition with a `C^{k+1}` map preserves `C^{k,α}` at a point, for `1 ≤ k` and
`α ≤ 1`. -/
theorem _root_.ContMDiffAt.comp_contMDiffHolderAt (hk : 1 ≤ k) (hα : α ≤ 1)
    (hg : ContMDiffAt J K (k + 1 : ℕ) g (f x)) (hf : ContMDiffHolderAt I J k α f x) :
    ContMDiffHolderAt I K k α (g ∘ f) x :=
  (hg.contMDiffHolderAt_one.of_exponent_le hα).comp hk hα hf

/-- Precomposition with a `C^{k+1}` map preserves `C^{k,α}` at a point, for `1 ≤ k` and
`α ≤ 1`. -/
theorem ContMDiffHolderAt.comp_contMDiffAt (hk : 1 ≤ k) (hα : α ≤ 1)
    (hg : ContMDiffHolderAt J K k α g (f x)) (hf : ContMDiffAt I J (k + 1 : ℕ) f x) :
    ContMDiffHolderAt I K k α (g ∘ f) x :=
  hg.comp hk hα (hf.contMDiffHolderAt_one.of_exponent_le hα)

/-- For `α ≤ 1` and any order `k`, pre- and postcomposition with `C^{k+1}` maps preserves
pointwise `C^{k,α}` regularity. -/
theorem ContMDiffHolderAt.comp_contMDiffAt_of_succ
    {E₀ H₀ L : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [TopologicalSpace H₀] [TopologicalSpace L] [ChartedSpace H₀ L]
    {I₀ : ModelWithCorners ℝ E₀ H₀} {h : L → M} {y : L}
    (hf : ContMDiffHolderAt I J k α f (h y)) (hα : α ≤ 1)
    (hg : ContMDiffAt J K (k + 1 : ℕ) g (f (h y)))
    (hh : ContMDiffAt I₀ I (k + 1 : ℕ) h y) :
    ContMDiffHolderAt I₀ K k α (g ∘ f ∘ h) y := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [zero_add, Nat.cast_one] at hg hh
    exact ContMDiffHolderAt.comp_of_order_zero_of_contMDiffAt_left hg
      (hf.comp_of_order_zero_of_contMDiffAt_right hh)
  · exact hg.comp_contMDiffHolderAt hk hα (hf.comp_contMDiffAt hk hα hh)

/-- Postcomposition with a `C^{k+1}` map, for instance a smooth map, preserves `C^{k,α}`, for
`1 ≤ k` and `α ≤ 1`. -/
theorem _root_.ContMDiff.comp_contMDiffHolder (hk : 1 ≤ k) (hα : α ≤ 1)
    (hg : ContMDiff J K (k + 1 : ℕ) g) (hf : ContMDiffHolder I J k α f) :
    ContMDiffHolder I K k α (g ∘ f) :=
  contMDiffHolder_iff.2 fun x ↦
    (hg (f x)).comp_contMDiffHolderAt hk hα (contMDiffHolder_iff.1 hf x)

/-- Precomposition with a `C^{k+1}` map, for instance a smooth map, preserves `C^{k,α}`, for
`1 ≤ k` and `α ≤ 1`. -/
theorem ContMDiffHolder.comp_contMDiff (hk : 1 ≤ k) (hα : α ≤ 1)
    (hg : ContMDiffHolder J K k α g) (hf : ContMDiff I J (k + 1 : ℕ) f) :
    ContMDiffHolder I K k α (g ∘ f) :=
  contMDiffHolder_iff.2 fun x ↦
    (contMDiffHolder_iff.1 hg (f x)).comp_contMDiffAt hk hα (hf x)

end TauCeti
