/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.Closure
import Mathlib.Analysis.Calculus.ContDiff.Basic
import TauCeti.Analysis.Holder.CompLinear

/-!
# Linear isometric changes of variables for Hölder spaces on open sets

A linear isometry identifying two open domains induces an isometric linear equivalence of their
bounded Hölder spaces in every derivative order. It sends a function to its composition with
the isometry and preserves the Hölder seminorm of the top derivative.
-/

public noncomputable section

open Set TopologicalSpace
open scoped NNReal Topology

namespace TauCeti.CkHolderSpaceOn

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {α : ℝ≥0} {Ω : Opens E} {Ω' : Opens E'} (e : E' ≃ₗᵢ[ℝ] E)

private def precompJet (j : ℕ) : (E [×j]→L[ℝ] F) →ₗᵢ[ℝ] (E' [×j]→L[ℝ] F) where
  toLinearMap := (ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
    (fun _ : Fin j ↦ (e : E' →L[ℝ] E))).toLinearMap
  norm_map' A := A.norm_compContinuous_linearIsometryEquiv fun _ ↦ e

private theorem iteratedFDeriv_comp_isometry (j : ℕ) (g : E → F) (x : E') :
    _root_.iteratedFDeriv ℝ j (g ∘ e) x = precompJet e j (_root_.iteratedFDeriv ℝ j g (e x)) := by
  have H (A : E [×j]→L[ℝ] F) :
      precompJet e j A = A.compContinuousLinearMap (fun _ ↦ (e : E' →L[ℝ] E)) :=
    ContinuousMultilinearMap.compContinuousLinearMapL_apply _ _
  rw [H]
  simpa only [preimage_univ, iteratedFDerivWithin_univ,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
    e.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right g uniqueDiffOn_univ
      (mem_univ (e x)) j

variable (hmap : MapsTo e Ω' Ω)

include hmap in
private theorem holder_comp_isometry {g : E → F} {C : ℝ≥0}
    (h : HolderOnWith C α (_root_.iteratedFDeriv ℝ k g) Ω) :
    HolderOnWith C α (_root_.iteratedFDeriv ℝ k (g ∘ e)) Ω' := by
  intro x hx y hy
  rw [iteratedFDeriv_comp_isometry, iteratedFDeriv_comp_isometry, LinearIsometry.edist_map]
  simpa only [e.edist_map] using h (e x) (hmap hx) (e y) (hmap hy)

private def compIsometry (f : CkHolderSpaceOn k α Ω F) : CkHolderSpaceOn k α Ω' F :=
  ofContDiffOn (f.extend ∘ e) (f.contDiffOn_extend.comp e.contDiff.contDiffOn hmap)
    (fun j hj ↦ ⟨‖f‖, fun x ↦ by
      rw [e.norm_iteratedFDeriv_comp_right]
      exact f.norm_iteratedFDeriv_extend_le hj ⟨_, hmap x.property⟩⟩)
    (holder_comp_isometry e hmap f.holderOnWith_iteratedFDeriv_extend).holderWith.memHolder

private theorem compIsometry_apply (f : CkHolderSpaceOn k α Ω F) (x : Ω') :
    compIsometry e hmap f x = f ⟨e x, hmap x.property⟩ := by
  exact (ofContDiffOn_apply (Ω := Ω') (f.extend ∘ e) _ _ _ x).trans
    (f.extend_apply_of_mem (hmap x.property))

private theorem norm_compIsometry_le (f : CkHolderSpaceOn k α Ω F) :
    ‖compIsometry e hmap f‖ ≤ ‖f‖ := by
  let g := compIsometry e hmap f
  have hg (x : Ω') : (f.extend ∘ e) x = g x := by
    rw [compIsometry_apply, Function.comp_apply, f.extend_apply_of_mem (hmap x.property)]
  rw [f.norm_eq]
  change ‖g‖ ≤ _
  apply norm_le_sum_add_of_norm_iteratedFDeriv_le_of_holderWith
    (f := g) (M := fun j ↦ ‖f.iteratedFDeriv j‖) (fun j ↦ norm_nonneg (f.iteratedFDeriv j))
  · intro j x
    rw [← g.iteratedFDeriv_eq hg, e.norm_iteratedFDeriv_comp_right]
    exact f.norm_iteratedFDeriv_apply_le_norm_iteratedFDeriv f.extend_apply j ⟨_, hmap x.property⟩
  · have H := (holder_comp_isometry e hmap f.holderOnWith_iteratedFDeriv_extend).holderWith
    intro x y
    rw [← g.iteratedFDeriv_eq hg _ x, ← g.iteratedFDeriv_eq hg _ y]
    exact H x y

/-- Precomposition by a linear isometry between open domains preserves the full bounded
`C^{k,α}` norm. Both domains and the range may be infinite-dimensional. -/
def compLinearIsometryEquiv (hinv : MapsTo e.symm Ω Ω') :
    CkHolderSpaceOn k α Ω F ≃ₗᵢ[ℝ] CkHolderSpaceOn k α Ω' F where
  toFun := compIsometry e hmap
  invFun := compIsometry e.symm hinv
  left_inv f := ext fun x ↦ by simp [compIsometry_apply]
  right_inv f := ext fun x ↦ by simp [compIsometry_apply]
  map_add' f g := ext fun x ↦ by simp [compIsometry_apply, coe_add]
  map_smul' c f := ext fun x ↦ by simp [compIsometry_apply, coe_smul]
  norm_map' f := by
    refine le_antisymm (norm_compIsometry_le e hmap f) ?_
    have he : compIsometry e.symm hinv (compIsometry e hmap f) = f :=
      ext fun x ↦ by simp [compIsometry_apply]
    have H := norm_compIsometry_le e.symm hinv (compIsometry e hmap f)
    rwa [he] at H

/-- The isometric equivalence is pointwise precomposition by the original isometry. -/
@[simp] theorem compLinearIsometryEquiv_apply (hinv : MapsTo e.symm Ω Ω')
    (f : CkHolderSpaceOn k α Ω F) (x : Ω') :
    compLinearIsometryEquiv e hmap hinv f x = f ⟨e x, hmap x.property⟩ :=
  compIsometry_apply e hmap f x

/-- The continuous extensions to the closures transform by the same change of variables. -/
theorem closureExtend_compLinearIsometryEquiv [CompleteSpace F] (hinv : MapsTo e.symm Ω Ω')
    (hΩ : Convex ℝ (Ω : Set E)) (f : CkHolderSpaceOn (k + 1) α Ω F)
    {x : E'} (hx : x ∈ closure (Ω' : Set E')) :
    (compLinearIsometryEquiv e hmap hinv f).closureExtend x = f.closureExtend (e x) := by
  refine closureExtend_eq_of_continuousWithinAt _ (g := f.closureExtend ∘ e) (fun y ↦ ?_) hx ?_
  · rw [compLinearIsometryEquiv_apply, Function.comp_apply,
      ← closureExtend_apply f ⟨e y, hmap y.property⟩]
  · have H := (f.continuousOn_closureExtend hΩ).comp e.continuous.continuousOn
      (hmap.closure e.continuous)
    exact (H x hx).mono subset_closure

end TauCeti.CkHolderSpaceOn
