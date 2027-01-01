/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Algebra.Module.Submodule.Map

/-!
# Isomorphisms in full subcategories of modules

An isomorphism in a full subcategory of `ModuleCat K` transports one `R`-submodule to another
exactly when its forward and inverse maps preserve membership. This criterion is used to compare
local lattices after restricting scalars.

Isomorphisms in such a subcategory are the linear equivalences of the underlying modules: two
objects are isomorphic exactly when they are linearly equivalent
(`ModuleCat.nonempty_iso_fullSubcategory_iff`), and the automorphism group of an object is the group
of linear automorphisms of its module (`ModuleCat.autMulEquivFullSubcategory`), so the two have the
same number of elements (`ModuleCat.natCard_aut_fullSubcategory`).

Composites and zero morphisms in such a subcategory are evaluated on elements by
`ModuleCat.fullSubcategory_comp_hom_hom_apply` and `ModuleCat.fullSubcategory_zero_hom_hom_apply`.
Natural transformations between functors to such a subcategory are compared on elements by
`ModuleCat.fullSubcategory_natTrans_ext_iff`.
-/

public section

open CategoryTheory

namespace ModuleCat

variable {K : Type*} [Ring K] {C : ObjectProperty (ModuleCat K)} {P Q : C.FullSubcategory}

/-- A composite in a full subcategory of modules is evaluated as the composite of the maps. -/
theorem fullSubcategory_comp_hom_hom_apply {S : C.FullSubcategory} (f : P ⟶ Q) (g : Q ⟶ S)
    (x : P.obj) : (f ≫ g).hom.hom x = g.hom.hom (f.hom.hom x) := by
  rw [ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_comp, LinearMap.comp_apply]

variable (P Q) in
/-- The zero morphism in a full subcategory of modules is evaluated as the zero map. -/
theorem fullSubcategory_zero_hom_hom_apply (x : P.obj) : (0 : P ⟶ Q).hom.hom x = 0 := by
  rw [ObjectProperty.zero_hom, ModuleCat.hom_zero, LinearMap.zero_apply]

/-- Two natural transformations between functors to a full subcategory of modules are equal exactly
when their components agree on elements. -/
theorem fullSubcategory_natTrans_ext_iff {D : Type*} [Category* D] {F G : D ⥤ C.FullSubcategory}
    {α β : F ⟶ G} : α = β ↔
      ∀ (M : D) (m : (F.obj M).obj), (α.app M).hom.hom m = (β.app M).hom.hom m := by
  refine ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ ?_⟩
  ext M : 3
  exact ModuleCat.hom_ext (LinearMap.ext (h M))

/-- Two objects of a full subcategory of modules are isomorphic exactly when the underlying modules
are linearly equivalent. -/
theorem nonempty_iso_fullSubcategory_iff : Nonempty (P ≅ Q) ↔ Nonempty (P.obj ≃ₗ[K] Q.obj) :=
  ⟨fun ⟨e⟩ ↦ ⟨(C.ι.mapIso e).toLinearEquiv⟩, fun ⟨e⟩ ↦ ⟨C.isoMk e.toModuleIso⟩⟩

/-- The automorphism group of an object of a full subcategory of modules is the group of linear
automorphisms of the underlying module. -/
def autMulEquivFullSubcategory (P : C.FullSubcategory) : Aut P ≃* (P.obj ≃ₗ[K] P.obj) where
  toFun e := (C.ι.mapIso e.asIso).toLinearEquiv
  invFun e := .of (C.isoMk e.toModuleIso)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem autMulEquivFullSubcategory_apply (e : Aut P) (x : P.obj) :
    autMulEquivFullSubcategory P e x = e.asIso.hom.hom.hom x :=
  (rfl)

@[simp]
theorem autMulEquivFullSubcategory_symm_apply_asIso (e : P.obj ≃ₗ[K] P.obj) :
    ((autMulEquivFullSubcategory P).symm e).asIso = C.isoMk e.toModuleIso :=
  (rfl)

/-- An object of a full subcategory of modules has as many automorphisms as the underlying module
has linear automorphisms. -/
theorem natCard_aut_fullSubcategory (P : C.FullSubcategory) :
    Nat.card (Aut P) = Nat.card (P.obj ≃ₗ[K] P.obj) :=
  Nat.card_congr (autMulEquivFullSubcategory P).toEquiv

/-- The isomorphism induced by a linear equivalence has the same underlying linear map
after restriction of scalars. -/
theorem fullSubcategory_isoMk_restrictScalars (e : P.obj ≃ₗ[K] Q.obj)
    (R : Type*) [Semiring R] [SMul R K] [Module R P.obj] [Module R Q.obj]
    [IsScalarTower R K P.obj] [IsScalarTower R K Q.obj] :
    (C.isoMk e.toModuleIso : P ≅ Q).hom.hom.hom.restrictScalars R =
      (e.restrictScalars R).toLinearMap := by
  rw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, LinearEquiv.toModuleIso_hom,
    ModuleCat.hom_ofHom, LinearEquiv.restrictScalars_toLinearMap]

/-- Restricting the linear equivalence underlying an isomorphism restricts its forward map. -/
theorem fullSubcategory_toLinearEquiv_restrictScalars (g : P ≅ Q)
    (R : Type*) [Semiring R] [SMul R K] [Module R P.obj] [Module R Q.obj]
    [IsScalarTower R K P.obj] [IsScalarTower R K Q.obj] :
    (LinearEquiv.restrictScalars (M := P.obj) (M₂ := Q.obj) R
      (C.ι.mapIso g).toLinearEquiv).toLinearMap =
      g.hom.hom.hom.restrictScalars R := by
  rw [LinearEquiv.restrictScalars_toLinearMap, Iso.toLinearMap_toLinearEquiv,
    Functor.mapIso_hom, ObjectProperty.ι_map]

/-- Inverting the equivalence attached to the inverse isomorphism recovers the original. -/
theorem fullSubcategory_toLinearEquiv_symm (g : P ≅ Q) :
    (C.ι.mapIso g.symm).toLinearEquiv.symm = (C.ι.mapIso g).toLinearEquiv := by
  rw [Iso.toLinearEquiv_symm, ← Functor.mapIso_symm, Iso.symm_symm_eq]

/-- The equivalence underlying a composite is the composite of the underlying equivalences. -/
theorem fullSubcategory_toLinearEquiv_trans {S : C.FullSubcategory} (g : P ≅ Q) (h : Q ≅ S) :
    (C.ι.mapIso (g ≪≫ h)).toLinearEquiv =
      (C.ι.mapIso g).toLinearEquiv.trans (C.ι.mapIso h).toLinearEquiv := by
  ext v
  simp only [LinearEquiv.trans_apply, Iso.toLinearEquiv_apply, Functor.mapIso_hom, Iso.trans_hom,
    Functor.map_comp, ModuleCat.comp_apply]

/-- An isomorphism identifies submodules after restricting scalars precisely when both maps
preserve membership. -/
theorem fullSubcategory_map_submodule_eq_iff (e : P ≅ Q) {R : Type*} [Semiring R]
    [SMul R K] [Module R P.obj] [Module R Q.obj] [IsScalarTower R K P.obj]
    [IsScalarTower R K Q.obj] (L : Submodule R P.obj) (M : Submodule R Q.obj) :
    L.map (e.hom.hom.hom.restrictScalars R) = M ↔
      (∀ v ∈ L, e.hom.hom v ∈ M) ∧ (∀ w ∈ M, e.inv.hom w ∈ L) := by
  have h := Submodule.map_equiv_eq_iff_mapsTo (M := P.obj) (M₂ := Q.obj)
    (LinearEquiv.restrictScalars (M := P.obj) (M₂ := Q.obj) R (C.ι.mapIso e).toLinearEquiv) L M
  simpa only [LinearEquiv.restrictScalars_toLinearMap, Iso.toLinearMap_toLinearEquiv,
    LinearEquiv.restrictScalars_symm_apply, LinearEquiv.restrictScalars_apply,
    Iso.toLinearEquiv_symm, Iso.toLinearEquiv_apply, Iso.symm_hom, Functor.mapIso_hom,
    Functor.mapIso_inv, ObjectProperty.ι_map] using h

end ModuleCat
