/-
Copyright (c) 2026 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Holder
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.ContMDiff.Holder.Comp
import TauCeti.Geometry.Manifold.ContMDiff.Holder.CompPositiveOrder

/-!
# Local Hölder regularity in atlas charts

`TauCeti.contMDiffHolderAt_iff_of_mem_maximalAtlas` transports local `C^{k,α}`
regularity into and out of charts of class `C^{k+1}`. It uses the composition
theorems for order zero and positive order.
-/

public section

open IsManifold
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti

variable {E E' H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {k : ℕ} {α : ℝ≥0} {f : M → N} {x : M}
  {e : OpenPartialHomeomorph M H} {e' : OpenPartialHomeomorph N H'}

/-- For `α ≤ 1`, local `C^{k,α}` regularity at `x` is equivalent to local `C^{k,α}`
regularity of the map in any pair of `C^{k+1}` charts containing `x` and `f x`.
The chart ranges are regarded as open subsets of the model spaces. The chart test also requires
continuity of `f` at `x`, since a chart's values outside its source do not determine `f`. -/
theorem contMDiffHolderAt_iff_of_mem_maximalAtlas (hα : α ≤ 1)
    (he : e ∈ maximalAtlas I (k + 1 : ℕ) M) (he' : e' ∈ maximalAtlas J (k + 1 : ℕ) N)
    (hx : x ∈ e.source) (hfx : f x ∈ e'.source) :
    ContMDiffHolderAt I J k α f x ↔
      ContinuousAt f x ∧ ContMDiffHolderAt I J k α (e' ∘ f ∘ e.symm) (e x) := by
  have hin : ContMDiffAt I I (k + 1 : ℕ) e x := contMDiffAt_of_mem_maximalAtlas he hx
  have hinv : ContMDiffAt I I (k + 1 : ℕ) e.symm (e x) :=
    contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hx)
  have hout : ContMDiffAt J J (k + 1 : ℕ) e' (f x) := contMDiffAt_of_mem_maximalAtlas he' hfx
  have houtv : ContMDiffAt J J (k + 1 : ℕ) e'.symm (e' (f x)) :=
    contMDiffAt_symm_of_mem_maximalAtlas he' (e'.map_source hfx)
  constructor
  · intro hf
    refine ⟨hf.continuousAt, ?_⟩
    have hout' : ContMDiffAt J J (k + 1 : ℕ) e' ((f ∘ e.symm) (e x)) := by
      simpa only [Function.comp_apply, e.left_inv hx] using hout
    have hf' : ContMDiffHolderAt I J k α f (e.symm (e x)) := by
      rw [e.left_inv hx]
      exact hf
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [zero_add, Nat.cast_one] at hout' hinv
      exact ContMDiffHolderAt.comp_of_order_zero_of_contMDiffAt_left hout'
        (hf'.comp_of_order_zero_of_contMDiffAt_right hinv)
    · exact hout'.comp_contMDiffHolderAt hk hα (hf'.comp_contMDiffAt hk hα hinv)
  · rintro ⟨hc, hf⟩
    have houtv' : ContMDiffAt J J (k + 1 : ℕ) e'.symm (((e' ∘ f ∘ e.symm) ∘ e) x) := by
      simpa only [Function.comp_apply, e.left_inv hx] using houtv
    have hcomp : ContMDiffHolderAt I J k α (e'.symm ∘ ((e' ∘ f ∘ e.symm) ∘ e)) x := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [zero_add, Nat.cast_one] at houtv' hin
        exact ContMDiffHolderAt.comp_of_order_zero_of_contMDiffAt_left houtv'
          (hf.comp_of_order_zero_of_contMDiffAt_right hin)
      · exact houtv'.comp_contMDiffHolderAt hk hα (hf.comp_contMDiffAt hk hα hin)
    apply hcomp.congr_of_eventuallyEq
    have htarget : ∀ᶠ y in 𝓝 x, e'.symm (e' (f y)) = f y :=
      hc (e'.eventually_left_inverse hfx)
    filter_upwards [e.eventually_left_inverse hx, htarget] with y hy hfy
    simp only [Function.comp_apply, hy, hfy]

end TauCeti
