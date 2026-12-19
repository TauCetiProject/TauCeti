/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.Closure
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Linear isometric changes of variables for Hölder spaces on open sets

A linear isometry identifying two open domains induces an isometric linear equivalence of their
bounded Hölder spaces in every derivative order. It sends a function to its composition with
the isometry and preserves the Hölder seminorm of the top derivative.
-/

public noncomputable section

open Set TopologicalSpace
open scoped NNReal Topology BoundedContinuousFunction

namespace TauCeti.CkHolderSpaceOn

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {α : ℝ≥0} {Ω : Opens E} {Ω' : Opens E'} (e : E' ≃ₗᵢ[ℝ] E)

variable (hmap : MapsTo e Ω' Ω)

include hmap in
private theorem holderOnWith_iteratedFDeriv_extend_comp (f : CkHolderSpaceOn k α Ω F) :
    HolderOnWith (nnHolderNorm α (f.iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] F)) α
      (_root_.iteratedFDeriv ℝ k (f.extend ∘ e)) Ω' := by
  simpa only [LinearIsometryEquiv.coe_refl, Function.id_comp] using
    (e.holderOnWith_iteratedFDeriv_comp (.refl ℝ F) f.extend k
      f.holderOnWith_iteratedFDeriv_extend).mono hmap.subset_preimage

private def compIsometry (f : CkHolderSpaceOn k α Ω F) : CkHolderSpaceOn k α Ω' F :=
  ofContDiffOn (f.extend ∘ e) (f.contDiffOn_extend.comp e.contDiff.contDiffOn hmap)
    (fun j hj ↦ ⟨‖f‖, fun x ↦ by
      rw [e.norm_iteratedFDeriv_comp_right]
      exact f.norm_iteratedFDeriv_extend_le hj ⟨_, hmap x.property⟩⟩)
    (holderOnWith_iteratedFDeriv_extend_comp e hmap f).holderWith.memHolder

private theorem compIsometry_apply (f : CkHolderSpaceOn k α Ω F) (x : Ω') :
    compIsometry e hmap f x = f ⟨e x, hmap x.property⟩ := by
  exact (ofContDiffOn_apply (Ω := Ω') (f.extend ∘ e) _ _ _ x).trans
    (f.extend_apply_of_mem (hmap x.property))

private theorem norm_compIsometry_le (f : CkHolderSpaceOn k α Ω F) :
    ‖compIsometry e hmap f‖ ≤ ‖f‖ := by
  set g := compIsometry e hmap f
  have hg (x : Ω') : (f.extend ∘ e) x = g x := by
    rw [compIsometry_apply, Function.comp_apply, f.extend_apply_of_mem (hmap x.property)]
  rw [f.norm_eq]
  apply norm_le_sum_add_of_norm_iteratedFDeriv_le_of_holderWith
    (f := g) (M := fun j ↦ ‖f.iteratedFDeriv j‖) (fun j ↦ norm_nonneg (f.iteratedFDeriv j))
  · intro j x
    rw [← g.iteratedFDeriv_eq hg, e.norm_iteratedFDeriv_comp_right]
    exact f.norm_iteratedFDeriv_apply_le_norm_iteratedFDeriv f.extend_apply j ⟨_, hmap x.property⟩
  · intro x y
    rw [← g.iteratedFDeriv_eq hg _ x, ← g.iteratedFDeriv_eq hg _ y]
    exact (holderOnWith_iteratedFDeriv_extend_comp e hmap f).holderWith x y

private theorem compIsometry_symm_compIsometry (hinv : MapsTo e.symm Ω Ω')
    (f : CkHolderSpaceOn k α Ω F) :
    compIsometry e.symm hinv (compIsometry e hmap f) = f :=
  ext fun x ↦ by simp [compIsometry_apply]

/-- Precomposition by a linear isometry between open domains preserves the full bounded
`C^{k,α}` norm. Both domains and the range may be infinite-dimensional. -/
def compLinearLIE (hinv : MapsTo e.symm Ω Ω') :
    CkHolderSpaceOn k α Ω F ≃ₗᵢ[ℝ] CkHolderSpaceOn k α Ω' F :=
  LinearIsometryEquiv.ofBounds
    { toFun := compIsometry e hmap
      invFun := compIsometry e.symm hinv
      left_inv := compIsometry_symm_compIsometry e hmap hinv
      right_inv := compIsometry_symm_compIsometry e.symm hinv hmap
      map_add' f g := ext fun x ↦ by simp [compIsometry_apply, coe_add]
      map_smul' c f := ext fun x ↦ by simp [compIsometry_apply, coe_smul] }
    (norm_compIsometry_le e hmap) (norm_compIsometry_le e.symm hinv)

/-- The isometric equivalence is pointwise precomposition by the original isometry. -/
@[simp] theorem compLinearLIE_apply (hinv : MapsTo e.symm Ω Ω')
    (f : CkHolderSpaceOn k α Ω F) (x : Ω') :
    compLinearLIE e hmap hinv f x = f ⟨e x, hmap x.property⟩ :=
  compIsometry_apply e hmap f x

/-- As a function on the domain subtype, the transported coefficient is precomposition
by the isometry. -/
theorem coe_compLinearLIE (hinv : MapsTo e.symm Ω Ω') (f : CkHolderSpaceOn k α Ω F) :
    (compLinearLIE e hmap hinv f : Ω' → F) = fun x : Ω' ↦ f ⟨e x, hmap x.property⟩ :=
  funext (compLinearLIE_apply e hmap hinv f)

/-- Iterated derivatives of the transported coefficient are obtained by applying the
isometry to each argument of the original derivative. -/
@[simp] theorem iteratedFDeriv_compLinearLIE (hinv : MapsTo e.symm Ω Ω')
    (f : CkHolderSpaceOn k α Ω F) (j : Fin (k + 1)) (x : Ω') :
    (compLinearLIE e hmap hinv f).iteratedFDeriv j x =
      (f.iteratedFDeriv j ⟨e x, hmap x.property⟩).compContinuousLinearMap
        (fun _ ↦ (e : E' →L[ℝ] E)) := by
  have he (y : Ω') : (f.extend ∘ e) y = compLinearLIE e hmap hinv f y := by
    rw [Function.comp_apply, compLinearLIE_apply, f.extend_apply_of_mem (hmap y.property)]
  rw [← (compLinearLIE e hmap hinv f).iteratedFDeriv_eq he]
  simpa only [LinearIsometryEquiv.coe_coe,
    f.iteratedFDeriv_eq f.extend_apply j ⟨e x, hmap x.property⟩] using
    e.toContinuousLinearEquiv.iteratedFDeriv_comp_right f.extend (x : E') (j : ℕ)

/-- The inverse change of variables is precomposition by the inverse isometry. -/
@[simp] theorem compLinearLIE_symm (hinv : MapsTo e.symm Ω Ω') :
    (compLinearLIE (k := k) (α := α) (F := F) e hmap hinv).symm =
      compLinearLIE e.symm hinv hmap := by
  apply LinearIsometryEquiv.ext
  intro f
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext x
  rw [compLinearLIE_apply e hmap hinv, compLinearLIE_apply e.symm hinv hmap]
  congr 1
  exact Subtype.ext (e.symm_apply_apply (x : E')).symm

private theorem nnHolderNorm_iteratedFDeriv_compLinearLIE_le
    (hinv : MapsTo e.symm Ω Ω') (f : CkHolderSpaceOn k α Ω F) :
    nnHolderNorm α ((compLinearLIE e hmap hinv f).iteratedFDeriv (Fin.last k) :
      Ω' → E' [×k]→L[ℝ] F) ≤
        nnHolderNorm α (f.iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] F) := by
  have he (y : Ω') : (f.extend ∘ e) y = compLinearLIE e hmap hinv f y := by
    rw [Function.comp_apply, compLinearLIE_apply, f.extend_apply_of_mem (hmap y.property)]
  apply HolderWith.nnholderNorm_le
  intro x y
  rw [← (compLinearLIE e hmap hinv f).iteratedFDeriv_eq he _ x,
    ← (compLinearLIE e hmap hinv f).iteratedFDeriv_eq he _ y]
  exact (holderOnWith_iteratedFDeriv_extend_comp e hmap f).holderWith x y

-- Fix the bounded function space explicitly to keep dependent coercions in simp normal form.
/-- Precomposition by an isometry preserves the Hölder seminorm of the top derivative. -/
@[simp] theorem nnHolderNorm_iteratedFDeriv_compLinearLIE
    (hinv : MapsTo e.symm Ω Ω') (f : CkHolderSpaceOn k α Ω F) :
    nnHolderNorm α (DFunLike.coe (F := Ω' →ᵇ E' [×k]→L[ℝ] F)
      ((compLinearLIE e hmap hinv f).iteratedFDeriv (Fin.last k))) =
        nnHolderNorm α (DFunLike.coe (F := Ω →ᵇ E [×k]→L[ℝ] F)
          (f.iteratedFDeriv (Fin.last k))) := by
  refine le_antisymm (nnHolderNorm_iteratedFDeriv_compLinearLIE_le e hmap hinv f) ?_
  simpa only [← compLinearLIE_symm, LinearIsometryEquiv.symm_apply_apply] using
    nnHolderNorm_iteratedFDeriv_compLinearLIE_le e.symm hinv hmap (compLinearLIE e hmap hinv f)

/-- The continuous extensions to the closures transform by the same change of variables. -/
theorem closureExtend_compLinearLIE [CompleteSpace F] (hinv : MapsTo e.symm Ω Ω')
    (hΩ : Convex ℝ (Ω : Set E)) (f : CkHolderSpaceOn (k + 1) α Ω F)
    {x : E'} (hx : x ∈ closure (Ω' : Set E')) :
    (compLinearLIE e hmap hinv f).closureExtend x = f.closureExtend (e x) := by
  refine closureExtend_eq_of_continuousWithinAt _ (g := f.closureExtend ∘ e) (fun y ↦ ?_) hx ?_
  · rw [compLinearLIE_apply, Function.comp_apply,
      ← closureExtend_apply f ⟨e y, hmap y.property⟩]
  · have H := (f.continuousOn_closureExtend hΩ).comp e.continuous.continuousOn
      (hmap.closure e.continuous)
    exact (H x hx).mono subset_closure

end TauCeti.CkHolderSpaceOn
