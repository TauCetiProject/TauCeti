/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.Closure
import TauCeti.Analysis.Holder.OpenSet.Comp.Affine

/-!
# Isometric changes of variables for Hölder spaces on open sets

A linear isometry followed by a translation, `x ↦ c + e x`, that identifies two open domains
induces an isometric linear equivalence of their bounded Hölder spaces in every derivative order.
It sends a function to its composition with the change of variables, preserves the Hölder seminorm
of the top derivative and commutes with the extension to the closure of the domain. It is the
affine change of variables `TauCeti.CkHolderSpaceOn.compAffineCLE`, which preserves the norm when
its linear part is an isometry.

The API is dot notation on the isometry: use `e.ckHolderSpaceOnCongrLeft c hmap hinv`, with
`c = 0` for a linear change of variables.
-/

public noncomputable section

open Set TopologicalSpace TauCeti TauCeti.CkHolderSpaceOn
open scoped NNReal BoundedContinuousFunction

namespace LinearIsometryEquiv

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {α : ℝ≥0} {Ω : Opens E} {Ω' : Opens E'} (e : E' ≃ₗᵢ[ℝ] E) (c : E)

private theorem holderWith_iteratedFDeriv_compAffineL
    (hmap : MapsTo (fun x ↦ c + (e : E' →L[ℝ] E) x) Ω' Ω) (f : CkHolderSpaceOn k α Ω F) :
    HolderWith (nnHolderNorm α (f.iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] F)) α
      ((compAffineL (e : E' →L[ℝ] E) c hmap f).iteratedFDeriv (Fin.last k) :
        Ω' → E' [×k]→L[ℝ] F) := fun x y ↦ by
  have hiso (A B : E [×k]→L[ℝ] F) : edist (A.compContinuousLinearMap fun _ ↦ (e : E' →L[ℝ] E))
      (B.compContinuousLinearMap fun _ ↦ (e : E' →L[ℝ] E)) = edist A B := by
    simpa only [ContinuousMultilinearMap.compContinuousLinearMapL_apply] using
      (AddMonoidHomClass.isometry_of_norm (ContinuousMultilinearMap.compContinuousLinearMapL
        (F := F) fun _ : Fin k ↦ (e : E' →L[ℝ] E))
        fun A ↦ A.norm_compContinuous_linearIsometryEquiv fun _ ↦ e).edist_eq A B
  rw [iteratedFDeriv_compAffineL, iteratedFDeriv_compAffineL]
  refine (hiso _ _).trans_le ?_
  simpa [Subtype.edist_eq] using
    f.memHolder_iteratedFDeriv.holderWith ⟨_, hmap x.property⟩ ⟨_, hmap y.property⟩

private theorem norm_compAffineL_apply_le
    (hmap : MapsTo (fun x ↦ c + (e : E' →L[ℝ] E) x) Ω' Ω) (f : CkHolderSpaceOn k α Ω F) :
    ‖compAffineL (e : E' →L[ℝ] E) c hmap f‖ ≤ ‖f‖ := by
  rw [f.norm_eq]
  refine norm_le_sum_add_of_norm_iteratedFDeriv_le_of_holderWith
    (M := fun j ↦ ‖f.iteratedFDeriv j‖) (fun j ↦ norm_nonneg (f.iteratedFDeriv j))
    (fun j x ↦ ?_) (e.holderWith_iteratedFDeriv_compAffineL c hmap f)
  rw [iteratedFDeriv_compAffineL,
    ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv _ fun _ ↦ e]
  exact (f.iteratedFDeriv j).norm_coe_le_norm _

variable (hmap : MapsTo (fun x ↦ c + e x) Ω' Ω)
  (hinv : MapsTo (fun y ↦ -e.symm c + e.symm y) Ω Ω')

/-- Precomposition by `x ↦ c + e x`, for a linear isometry `e`, between open domains preserves the
full bounded `C^{k,α}` norm. Both domains and the range may be infinite-dimensional. -/
def ckHolderSpaceOnCongrLeft : CkHolderSpaceOn k α Ω F ≃ₗᵢ[ℝ] CkHolderSpaceOn k α Ω' F :=
  LinearIsometryEquiv.ofBounds
    (compAffineCLE e.toContinuousLinearEquiv c (by simpa using hmap)
      (by simpa using hinv)).toLinearEquiv
    (fun f ↦ by
      rw [ContinuousLinearEquiv.coe_toLinearEquiv, ← ContinuousLinearEquiv.coe_coe,
        toContinuousLinearMap_compAffineCLE]
      exact e.norm_compAffineL_apply_le c _ f)
    (fun f ↦ by
      rw [← ContinuousLinearEquiv.toLinearEquiv_symm, ContinuousLinearEquiv.coe_toLinearEquiv,
        ← ContinuousLinearEquiv.coe_coe, toContinuousLinearMap_compAffineCLE_symm]
      exact e.symm.norm_compAffineL_apply_le _ _ f)

private theorem ckHolderSpaceOnCongrLeft_eq_compAffineCLE (f : CkHolderSpaceOn k α Ω F) :
    e.ckHolderSpaceOnCongrLeft c hmap hinv f =
      compAffineCLE e.toContinuousLinearEquiv c (by simpa using hmap) (by simpa using hinv) f :=
  (rfl)

/-- The isometric equivalence is pointwise precomposition by the change of variables. -/
@[simp] theorem ckHolderSpaceOnCongrLeft_apply (f : CkHolderSpaceOn k α Ω F) (x : Ω') :
    e.ckHolderSpaceOnCongrLeft c hmap hinv f x = f ⟨c + e x, hmap x.property⟩ := by
  rw [ckHolderSpaceOnCongrLeft_eq_compAffineCLE, compAffineCLE_apply]
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv]

/-- As a function on the domain subtype, the transported coefficient is precomposition
by the change of variables. -/
theorem coe_ckHolderSpaceOnCongrLeft (f : CkHolderSpaceOn k α Ω F) :
    (e.ckHolderSpaceOnCongrLeft c hmap hinv f : Ω' → F) =
      fun x : Ω' ↦ f ⟨c + e x, hmap x.property⟩ :=
  funext (e.ckHolderSpaceOnCongrLeft_apply c hmap hinv f)

/-- Iterated derivatives of the transported coefficient are obtained by applying the
isometry to each argument of the original derivative. -/
@[simp] theorem iteratedFDeriv_ckHolderSpaceOnCongrLeft (f : CkHolderSpaceOn k α Ω F)
    (j : Fin (k + 1)) (x : Ω') :
    (e.ckHolderSpaceOnCongrLeft c hmap hinv f).iteratedFDeriv j x =
      (f.iteratedFDeriv j ⟨c + e x, hmap x.property⟩).compContinuousLinearMap
        (fun _ ↦ (e : E' →L[ℝ] E)) := by
  rw [ckHolderSpaceOnCongrLeft_eq_compAffineCLE, ← ContinuousLinearEquiv.coe_coe,
    toContinuousLinearMap_compAffineCLE, iteratedFDeriv_compAffineL]
  simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]

/-- The inverse change of variables is precomposition by the inverse isometry and the
corresponding translation. -/
@[simp] theorem ckHolderSpaceOnCongrLeft_symm :
    (e.ckHolderSpaceOnCongrLeft (k := k) (α := α) (F := F) c hmap hinv).symm =
      e.symm.ckHolderSpaceOnCongrLeft (-e.symm c) hinv (by simpa using hmap) := by
  refine LinearIsometryEquiv.ext fun f ↦ ?_
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext x
  simp

private theorem holderWith_iteratedFDeriv_ckHolderSpaceOnCongrLeft (f : CkHolderSpaceOn k α Ω F) :
    HolderWith (nnHolderNorm α (f.iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] F)) α
      ((e.ckHolderSpaceOnCongrLeft c hmap hinv f).iteratedFDeriv (Fin.last k) :
        Ω' → E' [×k]→L[ℝ] F) := by
  rw [ckHolderSpaceOnCongrLeft_eq_compAffineCLE, ← ContinuousLinearEquiv.coe_coe,
    toContinuousLinearMap_compAffineCLE]
  exact e.holderWith_iteratedFDeriv_compAffineL c _ f

-- Fix the bounded function space explicitly to keep dependent coercions in simp normal form.
/-- Precomposition by an isometry preserves the Hölder seminorm of the top derivative. -/
@[simp] theorem nnHolderNorm_iteratedFDeriv_ckHolderSpaceOnCongrLeft
    (f : CkHolderSpaceOn k α Ω F) :
    nnHolderNorm α (DFunLike.coe (F := Ω' →ᵇ E' [×k]→L[ℝ] F)
      ((e.ckHolderSpaceOnCongrLeft c hmap hinv f).iteratedFDeriv (Fin.last k))) =
        nnHolderNorm α (DFunLike.coe (F := Ω →ᵇ E [×k]→L[ℝ] F)
          (f.iteratedFDeriv (Fin.last k))) := by
  refine le_antisymm
    (e.holderWith_iteratedFDeriv_ckHolderSpaceOnCongrLeft c hmap hinv f).nnholderNorm_le ?_
  have h := e.symm.holderWith_iteratedFDeriv_ckHolderSpaceOnCongrLeft (-e.symm c) hinv
    (by simpa using hmap) (e.ckHolderSpaceOnCongrLeft c hmap hinv f)
  rw [← e.ckHolderSpaceOnCongrLeft_symm c hmap hinv, LinearIsometryEquiv.symm_apply_apply] at h
  exact h.nnholderNorm_le

/-- The extensions to the closures transform by the same change of variables. This holds at every
point and needs neither convexity nor completeness. -/
@[simp] theorem closureExtend_ckHolderSpaceOnCongrLeft (f : CkHolderSpaceOn k α Ω F) (x : E') :
    (e.ckHolderSpaceOnCongrLeft c hmap hinv f).closureExtend x = f.closureExtend (c + e x) := by
  rw [ckHolderSpaceOnCongrLeft_eq_compAffineCLE, closureExtend_compAffineCLE,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]

end LinearIsometryEquiv
