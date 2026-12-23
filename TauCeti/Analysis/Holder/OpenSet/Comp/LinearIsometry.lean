/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.Closure
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Topology.LimUnder

/-!
# Linear isometric changes of variables for Hölder spaces on open sets

A linear isometry identifying two open domains induces an isometric linear equivalence of their
bounded Hölder spaces in every derivative order. It sends a function to its composition with
the isometry, preserves the Hölder seminorm of the top derivative and commutes with the extension
to the closure of the domain.

The API is dot notation on the isometry: use `e.ckHolderSpaceOnCongrLeft hmap hinv`.
-/

public noncomputable section

open Set TopologicalSpace TauCeti TauCeti.CkHolderSpaceOn
open scoped NNReal Topology BoundedContinuousFunction

namespace LinearIsometryEquiv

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

private theorem iteratedFDeriv_compIsometry (f : CkHolderSpaceOn k α Ω F) (j : Fin (k + 1))
    (x : Ω') :
    (compIsometry e hmap f).iteratedFDeriv j x = _root_.iteratedFDeriv ℝ j (f.extend ∘ e) x := by
  exact iteratedFDeriv_ofContDiffOn (f.extend ∘ e) _ _ _ j x

private theorem holderWith_iteratedFDeriv_compIsometry (f : CkHolderSpaceOn k α Ω F) :
    HolderWith (nnHolderNorm α (f.iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] F)) α
      ((compIsometry e hmap f).iteratedFDeriv (Fin.last k) : Ω' → E' [×k]→L[ℝ] F) := fun x y ↦ by
  rw [iteratedFDeriv_compIsometry, iteratedFDeriv_compIsometry]
  exact (holderOnWith_iteratedFDeriv_extend_comp e hmap f).holderWith x y

private theorem norm_compIsometry_le (f : CkHolderSpaceOn k α Ω F) :
    ‖compIsometry e hmap f‖ ≤ ‖f‖ := by
  rw [f.norm_eq]
  refine norm_le_sum_add_of_norm_iteratedFDeriv_le_of_holderWith
    (M := fun j ↦ ‖f.iteratedFDeriv j‖) (fun j ↦ norm_nonneg (f.iteratedFDeriv j))
    (fun j x ↦ ?_) (holderWith_iteratedFDeriv_compIsometry e hmap f)
  rw [iteratedFDeriv_compIsometry, e.norm_iteratedFDeriv_comp_right]
  exact f.norm_iteratedFDeriv_apply_le_norm_iteratedFDeriv f.extend_apply j ⟨_, hmap x.property⟩

private theorem compIsometry_symm_compIsometry (hinv : MapsTo e.symm Ω Ω')
    (f : CkHolderSpaceOn k α Ω F) :
    compIsometry e.symm hinv (compIsometry e hmap f) = f :=
  CkHolderSpaceOn.ext fun x ↦ by simp [compIsometry_apply]

/-- Precomposition by a linear isometry between open domains preserves the full bounded
`C^{k,α}` norm. Both domains and the range may be infinite-dimensional. -/
def ckHolderSpaceOnCongrLeft (hinv : MapsTo e.symm Ω Ω') :
    CkHolderSpaceOn k α Ω F ≃ₗᵢ[ℝ] CkHolderSpaceOn k α Ω' F :=
  LinearIsometryEquiv.ofBounds
    { toFun := compIsometry e hmap
      invFun := compIsometry e.symm hinv
      left_inv := compIsometry_symm_compIsometry e hmap hinv
      right_inv := compIsometry_symm_compIsometry e.symm hinv hmap
      map_add' f g := CkHolderSpaceOn.ext fun x ↦ by simp [compIsometry_apply, coe_add]
      map_smul' c f := CkHolderSpaceOn.ext fun x ↦ by simp [compIsometry_apply, coe_smul] }
    (norm_compIsometry_le e hmap) (norm_compIsometry_le e.symm hinv)

private theorem ckHolderSpaceOnCongrLeft_eq_compIsometry (hinv : MapsTo e.symm Ω Ω')
    (f : CkHolderSpaceOn k α Ω F) :
    e.ckHolderSpaceOnCongrLeft hmap hinv f = compIsometry e hmap f :=
  (rfl)

/-- The isometric equivalence is pointwise precomposition by the original isometry. -/
@[simp] theorem ckHolderSpaceOnCongrLeft_apply (hinv : MapsTo e.symm Ω Ω')
    (f : CkHolderSpaceOn k α Ω F) (x : Ω') :
    e.ckHolderSpaceOnCongrLeft hmap hinv f x = f ⟨e x, hmap x.property⟩ := by
  rw [ckHolderSpaceOnCongrLeft_eq_compIsometry, compIsometry_apply]

/-- As a function on the domain subtype, the transported coefficient is precomposition
by the isometry. -/
theorem coe_ckHolderSpaceOnCongrLeft (hinv : MapsTo e.symm Ω Ω') (f : CkHolderSpaceOn k α Ω F) :
    (e.ckHolderSpaceOnCongrLeft hmap hinv f : Ω' → F) = fun x : Ω' ↦ f ⟨e x, hmap x.property⟩ :=
  funext (e.ckHolderSpaceOnCongrLeft_apply hmap hinv f)

/-- Iterated derivatives of the transported coefficient are obtained by applying the
isometry to each argument of the original derivative. -/
@[simp] theorem iteratedFDeriv_ckHolderSpaceOnCongrLeft (hinv : MapsTo e.symm Ω Ω')
    (f : CkHolderSpaceOn k α Ω F) (j : Fin (k + 1)) (x : Ω') :
    (e.ckHolderSpaceOnCongrLeft hmap hinv f).iteratedFDeriv j x =
      (f.iteratedFDeriv j ⟨e x, hmap x.property⟩).compContinuousLinearMap
        (fun _ ↦ (e : E' →L[ℝ] E)) := by
  rw [ckHolderSpaceOnCongrLeft_eq_compIsometry, iteratedFDeriv_compIsometry]
  simpa only [LinearIsometryEquiv.coe_coe,
    f.iteratedFDeriv_extend j ⟨e x, hmap x.property⟩] using
    e.toContinuousLinearEquiv.iteratedFDeriv_comp_right f.extend (x : E') (j : ℕ)

/-- The inverse change of variables is precomposition by the inverse isometry. -/
@[simp] theorem ckHolderSpaceOnCongrLeft_symm (hinv : MapsTo e.symm Ω Ω') :
    (e.ckHolderSpaceOnCongrLeft (k := k) (α := α) (F := F) hmap hinv).symm =
      e.symm.ckHolderSpaceOnCongrLeft hinv hmap := by
  refine LinearIsometryEquiv.ext fun f ↦ ?_
  rw [LinearIsometryEquiv.symm_apply_eq, ckHolderSpaceOnCongrLeft_eq_compIsometry e.symm hinv hmap,
    ckHolderSpaceOnCongrLeft_eq_compIsometry e hmap hinv]
  exact (compIsometry_symm_compIsometry e.symm hinv hmap f).symm

-- Fix the bounded function space explicitly to keep dependent coercions in simp normal form.
/-- Precomposition by an isometry preserves the Hölder seminorm of the top derivative. -/
@[simp] theorem nnHolderNorm_iteratedFDeriv_ckHolderSpaceOnCongrLeft
    (hinv : MapsTo e.symm Ω Ω') (f : CkHolderSpaceOn k α Ω F) :
    nnHolderNorm α (DFunLike.coe (F := Ω' →ᵇ E' [×k]→L[ℝ] F)
      ((e.ckHolderSpaceOnCongrLeft hmap hinv f).iteratedFDeriv (Fin.last k))) =
        nnHolderNorm α (DFunLike.coe (F := Ω →ᵇ E [×k]→L[ℝ] F)
          (f.iteratedFDeriv (Fin.last k))) := by
  rw [ckHolderSpaceOnCongrLeft_eq_compIsometry]
  refine le_antisymm (holderWith_iteratedFDeriv_compIsometry e hmap f).nnholderNorm_le ?_
  have h := holderWith_iteratedFDeriv_compIsometry e.symm hinv (compIsometry e hmap f)
  rw [compIsometry_symm_compIsometry e hmap hinv f] at h
  exact h.nnholderNorm_le

/-- The extensions to the closures transform by the same change of variables. This holds at every
point and needs neither convexity nor completeness, because the isometry carries the neighbourhoods
of `x` within `Ω'` onto those of `e x` within `Ω`. -/
@[simp] theorem closureExtend_ckHolderSpaceOnCongrLeft (hinv : MapsTo e.symm Ω Ω')
    (f : CkHolderSpaceOn k α Ω F) (x : E') :
    (e.ckHolderSpaceOnCongrLeft hmap hinv f).closureExtend x = f.closureExtend (e x) := by
  have himage : e '' (Ω' : Set E') = Ω :=
    (e.toEquiv.bijOn' hmap hinv).image_eq
  simp only [closureExtend_def, extendFrom]
  rw [← himage, ← e.isometry.isEmbedding.map_nhdsWithin_eq, ← Filter.limUnder_comp]
  refine Filter.limUnder_congr ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [(e.ckHolderSpaceOnCongrLeft hmap hinv f).extend_apply_of_mem hy,
    ckHolderSpaceOnCongrLeft_apply, Function.comp_apply, f.extend_apply_of_mem (hmap hy)]

end LinearIsometryEquiv
