/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Involution.Pairing.Basic
import Mathlib.Algebra.Category.Grp.Zero

/-!
# Pairings of modules placed in degree zero

Let `J` be a module with involution on `M` over a ring `R`, and let `P` and `Q` be left `R`-modules,
regarded as chain complexes concentrated in degree `0`. The complex of pairings `Hom_R(P, DQ)`
(`TauCeti.ModuleWithInvolution.pairingComplex`) is then concentrated in degree `0`, and its term of
degree `0` is the group of `M`-valued forms `P → DQ`
(`TauCeti.ModuleWithInvolution.singlePairingEquiv`). Under this identification transposition of
pairings is transposition of forms, and the pullback of pairings along linear maps is the pullback
of forms.

## Main definitions

* `TauCeti.ModuleWithInvolution.singlePairingEquiv`: forms on `P` and `Q` are the pairings of degree
  `0` of the complexes with `P` and `Q` in degree `0`.

## Main results

* `TauCeti.ModuleWithInvolution.isZero_pairingComplex_single_X`: there are no nonzero pairings in
  the other degrees.
* `TauCeti.ModuleWithInvolution.pairingTranspose_singlePairingEquiv`: transposition.
* `TauCeti.ModuleWithInvolution.pairingComplexMap_singlePairingEquiv`: pullback along linear maps.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex ComplexShape

universe u v

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  (J : ModuleWithInvolution R M) {P Q P' Q' : ModuleCat.{v} R}

/-- Pairings of degree `n ≠ 0` of the complexes with `P` and `Q` in degree `0` vanish. -/
lemma isZero_pairingComplex_single_X {n : ℤ} (hn : n ≠ 0) :
    IsZero ((J.pairingComplex ((single (ModuleCat.{v} R) (down ℤ) 0).obj P)
      ((single (ModuleCat.{v} R) (down ℤ) 0).obj Q)).X n) := by
  have : Subsingleton ((J.pairingComplex ((single (ModuleCat.{v} R) (down ℤ) 0).obj P)
      ((single (ModuleCat.{v} R) (down ℤ) 0).obj Q)).X n) := by
    refine ⟨fun f g ↦ pairingComplex_X_ext fun p q h x y ↦ ?_⟩
    by_cases hp : p = 0
    · have := ModuleCat.subsingleton_of_isZero
        (isZero_single_obj_X (down ℤ) 0 Q q (by omega))
      rw [Subsingleton.elim y 0, map_zero, map_zero]
    · have := ModuleCat.subsingleton_of_isZero (isZero_single_obj_X (down ℤ) 0 P p hp)
      rw [Subsingleton.elim x 0, map_zero, map_zero]
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- The complex of pairings of the complexes with `P` and `Q` in degree `0` has no nonzero
differential. -/
@[simp]
lemma pairingComplex_single_d_eq_zero (n m : ℤ) :
    (J.pairingComplex ((single (ModuleCat.{v} R) (down ℤ) 0).obj P)
      ((single (ModuleCat.{v} R) (down ℤ) 0).obj Q)).d n m = 0 := by
  by_cases hm : m = 0
  · by_cases hn : n = 0
    · exact (J.pairingComplex _ _).shape _ _ (by simp [hm, hn])
    · exact (J.isZero_pairingComplex_single_X hn).eq_zero_of_src _
  · exact (J.isZero_pairingComplex_single_X hm).eq_zero_of_tgt _

variable {J} in
/-- Pairings of degree `0` of the complexes with `P` and `Q` in degree `0` agree when they agree in
degrees `(0, 0)`. -/
lemma pairingComplex_single_X_zero_ext
    {f g : (J.pairingComplex ((single (ModuleCat.{v} R) (down ℤ) 0).obj P)
      ((single (ModuleCat.{v} R) (down ℤ) 0).obj Q)).X 0}
    (hfg : ∀ x y, f 0 0 ⟨by simp⟩ x y = g 0 0 ⟨by simp⟩ x y) : f = g :=
  pairingComplex_X_ext fun p q h x y ↦ by
    by_cases hp : p = 0
    · subst hp
      obtain rfl : q = 0 := by omega
      exact hfg x y
    · have := ModuleCat.subsingleton_of_isZero (isZero_single_obj_X (down ℤ) 0 P p hp)
      rw [Subsingleton.elim x 0, map_zero, map_zero]

variable (P Q) in
/-- Forms `P → DQ` are the pairings of degree `0` of the complexes with `P` and `Q` in degree `0`.
-/
def singlePairingEquiv :
    (P →ₗ[R] J.FormDual Q) ≃+ (J.pairingComplex ((single (ModuleCat.{v} R) (down ℤ) 0).obj P)
      ((single (ModuleCat.{v} R) (down ℤ) 0).obj Q)).X 0 where
  toFun b := J.formPairing _ _ (J.formDualMap (singleObjXSelf (down ℤ) 0 Q).hom.hom ∘ₗ b ∘ₗ
    (singleObjXSelf (down ℤ) 0 P).hom.hom)
  invFun f := J.formDualMap (singleObjXSelf (down ℤ) 0 Q).inv.hom ∘ₗ f 0 0 ⟨by simp⟩ ∘ₗ
    (singleObjXSelf (down ℤ) 0 P).inv.hom
  left_inv b := by
    ext x y
    simp only [LinearMap.comp_apply, formDualMap_apply]
    rw [formPairing_apply]
    simp
  right_inv f := pairingComplex_single_X_zero_ext fun x y ↦ by
    rw [formPairing_apply]
    simp
  map_add' b b' := pairingComplex_single_X_zero_ext fun x y ↦ by
    rw [pairingComplex_X_add_apply, LinearMap.add_apply, add_apply]
    iterate 3 rw [formPairing_apply]
    simp

/-- The pairing given by a form `b` is the pairing given by the corresponding form on the terms of
degree `0`. -/
lemma singlePairingEquiv_apply (b : P →ₗ[R] J.FormDual Q) :
    J.singlePairingEquiv P Q b =
      J.formPairing _ _ (J.formDualMap (singleObjXSelf (down ℤ) 0 Q).hom.hom ∘ₗ b ∘ₗ
        (singleObjXSelf (down ℤ) 0 P).hom.hom) :=
  (rfl)

/-- The values of the pairing given by a form `b` are those of `b`. -/
@[simp]
lemma singlePairingEquiv_apply_apply (b : P →ₗ[R] J.FormDual Q) (h : (0 : ℤ) + 0 + 0 = 0)
    (x : ((single (ModuleCat.{v} R) (down ℤ) 0).obj P).X 0)
    (y : ((single (ModuleCat.{v} R) (down ℤ) 0).obj Q).X 0) :
    J.singlePairingEquiv P Q b 0 0 ⟨h⟩ x y =
      b ((singleObjXSelf (down ℤ) 0 P).hom.hom x) ((singleObjXSelf (down ℤ) 0 Q).hom.hom y) := by
  rw [singlePairingEquiv_apply, formPairing_apply]
  simp

/-- The values of the form given by a pairing `f` of degree `0` are those of `f`. -/
@[simp]
lemma singlePairingEquiv_symm_apply_apply
    (f : (J.pairingComplex ((single (ModuleCat.{v} R) (down ℤ) 0).obj P)
      ((single (ModuleCat.{v} R) (down ℤ) 0).obj Q)).X 0) (x : P) (y : Q) :
    (J.singlePairingEquiv P Q).symm f x y =
      f 0 0 ⟨by simp⟩ ((singleObjXSelf (down ℤ) 0 P).inv.hom x)
        ((singleObjXSelf (down ℤ) 0 Q).inv.hom y) := by
  obtain ⟨b, rfl⟩ := (J.singlePairingEquiv P Q).surjective f
  rw [AddEquiv.symm_apply_apply, singlePairingEquiv_apply_apply]
  simp

/-- The transpose of the pairing given by a form is the pairing given by the transposed form. -/
@[simp]
lemma pairingTranspose_singlePairingEquiv (b : P →ₗ[R] J.FormDual Q) :
    ((J.pairingTranspose _ _).f 0).hom (J.singlePairingEquiv P Q b) =
      J.singlePairingEquiv Q P (J.formTranspose b) :=
  pairingComplex_single_X_zero_ext fun x y ↦ by
    rw [pairingTranspose_f_apply, singlePairingEquiv_apply_apply, singlePairingEquiv_apply_apply]
    simp

/-- The pullback of the pairing given by a form is the pairing given by the pullback of the form. -/
@[simp]
lemma pairingComplexMap_singlePairingEquiv (g : P' ⟶ P) (g' : Q' ⟶ Q)
    (b : P →ₗ[R] J.FormDual Q) :
    ((J.pairingComplexMap ((single (ModuleCat.{v} R) (down ℤ) 0).map g)
        ((single (ModuleCat.{v} R) (down ℤ) 0).map g')).f 0).hom (J.singlePairingEquiv P Q b) =
      J.singlePairingEquiv P' Q' (J.formDualMap g'.hom ∘ₗ b ∘ₗ g.hom) :=
  pairingComplex_single_X_zero_ext fun x y ↦ by
    rw [pairingComplexMap_f_apply, singlePairingEquiv_apply_apply, singlePairingEquiv_apply_apply]
    simp [single_map_f_self]

end TauCeti.ModuleWithInvolution
