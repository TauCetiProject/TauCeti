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
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton

/-!
# Isomorphisms and central elements in full subcategories of modules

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

If the subcategory contains the regular module `R`, the morphisms from `R` to an object are the
elements of its module, by evaluation at `1` (`ModuleCat.fullSubcategoryHomSelfAddEquiv`).

If the subcategory contains a copy of the regular module, a natural endomorphism of its identity
functor is multiplication by a central element of the ring
(`LinearEquiv.fullSubcategory_natTrans_id_app_hom_hom_apply`,
`LinearEquiv.fullSubcategory_natTrans_id_app_mem_center`). This element does not depend on the copy
of the regular module (`LinearEquiv.symm_fullSubcategory_natTrans_id_app_hom_hom_apply_one`), and it
is a unit if the endomorphism is an automorphism
(`LinearEquiv.fullSubcategory_natIso_id_inv_app_mul_hom_app`,
`LinearEquiv.fullSubcategory_natIso_id_hom_app_mul_inv_app`).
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

/-! ### Morphisms out of the regular module -/

section HomSelf

universe u

variable {R : Type u} [Ring R] {S : ObjectProperty (ModuleCat.{u} R)} (hR : S (of R R))

/-- In a full subcategory of modules which contains the regular module `R`, the morphisms `R ⟶ P`
are the elements of `P`, by evaluation at `1`. This is `ModuleCat.homSelfLinearEquiv` for full
subcategories. -/
noncomputable def fullSubcategoryHomSelfAddEquiv (P : S.FullSubcategory) :
    ((⟨of R R, hR⟩ : S.FullSubcategory) ⟶ P) ≃+ P.obj :=
  InducedCategory.homAddEquiv.trans (homSelfLinearEquiv ℕ P.obj).toAddEquiv

/-- `ModuleCat.fullSubcategoryHomSelfAddEquiv` evaluates a morphism `R ⟶ P` at `1`. -/
@[simp]
theorem fullSubcategoryHomSelfAddEquiv_apply {P : S.FullSubcategory}
    (f : (⟨of R R, hR⟩ : S.FullSubcategory) ⟶ P) :
    fullSubcategoryHomSelfAddEquiv hR P f = f.hom.hom (1 : R) :=
  -- By definition, this equivalence is `homSelfLinearEquiv` after taking the underlying morphism.
  homSelfLinearEquiv_apply f.hom

/-- The linear map underlying the morphism `R ⟶ P` given by an element `v` of `P` is
`r ↦ r • v`. -/
@[simp]
theorem fullSubcategoryHomSelfAddEquiv_symm_apply_hom_hom {P : S.FullSubcategory} (v : P.obj) :
    ((fullSubcategoryHomSelfAddEquiv hR P).symm v).hom.hom = LinearMap.toSpanSingleton R P.obj v :=
  -- As above, by the definition of the equivalence.
  congrArg Hom.hom (homSelfLinearEquiv_symm_apply v)

/-- Following the morphism `R ⟶ P` given by `v` by a morphism `f` gives the one given by `f v`. -/
@[reassoc (attr := simp)]
theorem fullSubcategoryHomSelfAddEquiv_symm_comp {P Q : S.FullSubcategory} (v : P.obj)
    (f : P ⟶ Q) : (fullSubcategoryHomSelfAddEquiv hR P).symm v ≫ f =
      (fullSubcategoryHomSelfAddEquiv hR Q).symm (f.hom.hom v) := by
  ext : 2
  simp [LinearMap.comp_toSpanSingleton]

/-- The morphism `R ⟶ R` given by `1` is the identity. -/
@[simp]
theorem fullSubcategoryHomSelfAddEquiv_symm_one :
    (fullSubcategoryHomSelfAddEquiv hR ⟨of R R, hR⟩).symm (1 : R) = 𝟙 _ := by
  rw [AddEquiv.symm_apply_eq, fullSubcategoryHomSelfAddEquiv_apply,
    ObjectProperty.FullSubcategory.id_hom, hom_id, LinearMap.id_apply]

end HomSelf

end ModuleCat

/-! ### Natural endomorphisms of the identity functor -/

namespace LinearEquiv

variable {K : Type*} [Ring K] {C : ObjectProperty (ModuleCat K)} {A : C.FullSubcategory}
  (e : K ≃ₗ[K] A.obj) (τ : 𝟭 C.FullSubcategory ⟶ 𝟭 C.FullSubcategory)

/-- A natural endomorphism `τ` of the identity functor of a full subcategory of modules that
contains a copy `A` of the regular module is multiplication by one element of the ring on every
object: the value of `τ` at `1` on `A`. -/
theorem fullSubcategory_natTrans_id_app_hom_hom_apply (M : C.FullSubcategory) (m : M.obj) :
    (τ.app M).hom.hom m = e.symm ((τ.app A).hom.hom (e 1)) • m := by
  -- Naturality of `τ` along the map `A ⟶ M` that sends `e 1` to `m`, evaluated at `e 1`.
  let f : A ⟶ M := ObjectProperty.homMk (ModuleCat.ofHom (e.symm.toLinearMap.smulRight m))
  have h := congrArg (fun φ => φ.hom.hom (e 1)) (τ.naturality f)
  simpa [f] using h

/-- The element of the ring by which a natural endomorphism of the identity functor of a full
subcategory of modules acts does not depend on the copy of the regular module on which it is
computed. -/
theorem symm_fullSubcategory_natTrans_id_app_hom_hom_apply_one {A' : C.FullSubcategory}
    (e' : K ≃ₗ[K] A'.obj) :
    e'.symm ((τ.app A').hom.hom (e' 1)) = e.symm ((τ.app A).hom.hom (e 1)) := by
  rw [e.fullSubcategory_natTrans_id_app_hom_hom_apply τ A' (e' 1), map_smul, e'.symm_apply_apply,
    smul_eq_mul, mul_one]

/-- The element of the ring by which a natural endomorphism of the identity functor of a full
subcategory of modules acts is central, if the subcategory contains a copy `A` of the regular
module. -/
theorem fullSubcategory_natTrans_id_app_mem_center :
    e.symm ((τ.app A).hom.hom (e 1)) ∈ Set.center K := by
  refine Semigroup.mem_center_iff.2 fun a => ?_
  -- Both sides are the value of `τ` at `a • e 1`, in the coordinate `e`.
  have h := congrArg e.symm (e.fullSubcategory_natTrans_id_app_hom_hom_apply τ A (a • e 1))
  simpa only [_root_.map_smul, e.symm_apply_apply, smul_eq_mul, mul_one] using h

/-- The elements of the ring by which a natural automorphism of the identity functor of a full
subcategory of modules and its inverse act are inverse to each other, if the subcategory contains a
copy `A` of the regular module. -/
theorem fullSubcategory_natIso_id_inv_app_mul_hom_app
    (σ : 𝟭 C.FullSubcategory ≅ 𝟭 C.FullSubcategory) :
    e.symm ((σ.inv.app A).hom.hom (e 1)) * e.symm ((σ.hom.app A).hom.hom (e 1)) = 1 := by
  refine e.injective ?_
  have h := ModuleCat.fullSubcategory_comp_hom_hom_apply (σ.hom.app A) (σ.inv.app A) (e 1)
  rw [Iso.hom_inv_id_app] at h
  rw [← smul_eq_mul, map_smul, e.apply_symm_apply,
    ← e.fullSubcategory_natTrans_id_app_hom_hom_apply σ.inv A, ← h]
  simp

/-- The elements of the ring by which a natural automorphism of the identity functor of a full
subcategory of modules and its inverse act are inverse to each other, in the other order. -/
theorem fullSubcategory_natIso_id_hom_app_mul_inv_app
    (σ : 𝟭 C.FullSubcategory ≅ 𝟭 C.FullSubcategory) :
    e.symm ((σ.hom.app A).hom.hom (e 1)) * e.symm ((σ.inv.app A).hom.hom (e 1)) = 1 := by
  simpa only [Iso.symm_inv, Iso.symm_hom] using
    e.fullSubcategory_natIso_id_inv_app_mul_hom_app σ.symm

end LinearEquiv
