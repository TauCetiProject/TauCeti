/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FullSubcategory
public import TauCeti.Algebra.Module.Involution.FormParameter.HermitianForm.Basic
public import TauCeti.Algebra.Module.Involution.QuadraticFunctor.Basic

/-!
# The form parameter of a quadratic functor

Let `J` be a module with involution on `M` over a ring `R`, and `F` a quadratic functor on a class
of `R`-modules which contains `R`, with cross-effect the `M`-valued pairings. Its value `F(R)`
carries a form parameter for `J`: a scalar `r` acts through the endomorphism `s ↦ s * r` of `R`, and
the pairings of `R` with itself are `M`.

An element `x` of `F(P)` has a hermitian form with values in this form parameter. Its pairing is the
restriction of `x`, and its value at a vector `v` is the pullback of `x` along the map `r ↦ r • v`
from `R` to `P`. When `P` is finitely generated projective, every hermitian form on `P` is the form
of a unique `x`; this is proved in
`TauCeti.Algebra.Module.Involution.QuadraticFunctor.Equivalence`.

## Main definitions

* `TauCeti.ModuleWithInvolution.QuadraticStructure.formParameter`: the form parameter on `F(R)`.
* `TauCeti.ModuleWithInvolution.QuadraticStructure.toHermitianForm`: the hermitian form of an
  element of `F(P)`.
* `TauCeti.ModuleWithInvolution.QuadraticFunctor.Hom.formParameter`: the morphism of form parameters
  induced by a morphism of quadratic functors.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus,
  W. Steimle, *Hermitian K-theory for stable ∞-categories I: Foundations*, Definition 4.2.26 and
  the discussion following it.
* M. Schlichting, *Higher K-theory of forms I. From rings to exact categories*, J. Inst. Math.
  Jussieu 20 (2021), 1205–1273, Lemma A.16.
-/

public section

universe w v u

open CategoryTheory Opposite

open ModuleCat (fullSubcategoryHomSelfAddEquiv fullSubcategoryHomSelfAddEquiv_symm_comp
  fullSubcategoryHomSelfAddEquiv_symm_apply_hom_hom fullSubcategoryHomSelfAddEquiv_symm_one)

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommMonoid M] [Module R M]
  {J : ModuleWithInvolution R M} {S : ObjectProperty (ModuleCat.{u} R)}
  (hR : S (ModuleCat.of R R))

/-! ### The form parameter of a quadratic functor -/

variable {F : S.FullSubcategoryᵒᵖ ⥤ AddCommGrpCat.{w}}

variable (F) in
/-- The pullback along `u` followed by the pullback along the map `R ⟶ P` given by `v` is the
pullback along the map given by `u v`. -/
private theorem map_symm_map_apply {P Q : S.FullSubcategory} (u : P ⟶ Q) (v : P.obj)
    (x : F.obj (op Q)) :
    F.map ((fullSubcategoryHomSelfAddEquiv hR P).symm v).op (F.map u.op x) =
      F.map ((fullSubcategoryHomSelfAddEquiv hR Q).symm (u.hom.hom v)).op x := by
  rw [← fullSubcategoryHomSelfAddEquiv_symm_comp, op_comp, Functor.map_comp,
    ConcreteCategory.comp_apply]

/-- The pullback of a pairing `φ` along two vectors `v` and `w` is the pairing of `R` with itself
given by `φ (v, w)`. -/
private theorem formDualMap_symm_comp_comp_symm {P : S.FullSubcategory}
    (φ : P.obj →ₗ[R] J.FormDual P.obj) (v w : P.obj) :
    J.formDualMap ((fullSubcategoryHomSelfAddEquiv hR P).symm w).hom.hom ∘ₗ φ ∘ₗ
      ((fullSubcategoryHomSelfAddEquiv hR P).symm v).hom.hom = J.pairingSelfEquiv (φ v w) := by
  rw [fullSubcategoryHomSelfAddEquiv_symm_apply_hom_hom,
    fullSubcategoryHomSelfAddEquiv_symm_apply_hom_hom,
    formDualMap_toSpanSingleton_comp_comp_toSpanSingleton]

namespace QuadraticStructure

variable (q : J.QuadraticStructure F)

/-! The following two maps are the transfer and the restriction at `R`, with types which mention `R`
itself and not the type underlying `ModuleCat.of R R`. The two types are equal by definition, but
their module structures are not syntactically equal, so that lemmas about pairings of `R` with
itself do not apply to `q.transfer` and `q.restriction` directly. Each of the lemmas after them is
the lemma about `q.transfer` and `q.restriction` in its proof, read with these types. -/

private def transferSelf : (R →ₗ[R] J.FormDual R) →+ F.obj (op ⟨ModuleCat.of R R, hR⟩) :=
  q.transfer ⟨ModuleCat.of R R, hR⟩

private def restrictionSelf : F.obj (op ⟨ModuleCat.of R R, hR⟩) →+ (R →ₗ[R] J.FormDual R) :=
  q.restriction ⟨ModuleCat.of R R, hR⟩

private theorem transferSelf_formTranspose (φ : R →ₗ[R] J.FormDual R) :
    q.transferSelf hR (J.formTranspose φ) = q.transferSelf hR φ :=
  q.transfer_formTranspose ⟨ModuleCat.of R R, hR⟩ φ

private theorem formTranspose_restrictionSelf (x : F.obj (op ⟨ModuleCat.of R R, hR⟩)) :
    J.formTranspose (q.restrictionSelf hR x) = q.restrictionSelf hR x :=
  q.formTranspose_restriction ⟨ModuleCat.of R R, hR⟩ x

private theorem restrictionSelf_transferSelf (φ : R →ₗ[R] J.FormDual R) :
    q.restrictionSelf hR (q.transferSelf hR φ) = φ + J.formTranspose φ :=
  q.restriction_transfer ⟨ModuleCat.of R R, hR⟩ φ

variable (F) in
/-- The endomorphism of `F(R)` induced by the endomorphism `s ↦ s * r` of `R`. -/
private noncomputable def mapSelf (r : R) : AddMonoid.End (F.obj (op ⟨ModuleCat.of R R, hR⟩)) :=
  (F.map ((fullSubcategoryHomSelfAddEquiv hR ⟨ModuleCat.of R R, hR⟩).symm r).op).hom

/-- This holds by definition, since `AddMonoid.End A` is the type of additive maps `A →+ A`. -/
private theorem mapSelf_apply (r : R) (x : F.obj (op ⟨ModuleCat.of R R, hR⟩)) : mapSelf hR F r x =
    F.map ((fullSubcategoryHomSelfAddEquiv hR ⟨ModuleCat.of R R, hR⟩).symm r).op x :=
  rfl

private theorem mapSelf_transferSelf (r : R) (φ : R →ₗ[R] J.FormDual R) :
    mapSelf hR F r (q.transferSelf hR φ) = q.transferSelf hR (J.pairingSelfEquiv (φ r r)) :=
  (q.map_transfer ((fullSubcategoryHomSelfAddEquiv hR ⟨ModuleCat.of R R, hR⟩).symm r) φ).trans <|
    congrArg (q.transferSelf hR)
      (formDualMap_symm_comp_comp_symm hR (P := ⟨ModuleCat.of R R, hR⟩) φ r r)

private theorem restrictionSelf_mapSelf (r : R) (x : F.obj (op ⟨ModuleCat.of R R, hR⟩)) :
    q.restrictionSelf hR (mapSelf hR F r x) = J.pairingSelfEquiv (q.restrictionSelf hR x r r) :=
  (q.restriction_map _ x).trans <|
    formDualMap_symm_comp_comp_symm hR (P := ⟨ModuleCat.of R R, hR⟩) (q.restrictionSelf hR x) r r

/-- The expansion of the pullback along a sum of two vectors. -/
private theorem map_symm_add_apply {P : S.FullSubcategory} (v w : P.obj) (x : F.obj (op P)) :
    F.map ((fullSubcategoryHomSelfAddEquiv hR P).symm (v + w)).op x =
      F.map ((fullSubcategoryHomSelfAddEquiv hR P).symm v).op x +
        F.map ((fullSubcategoryHomSelfAddEquiv hR P).symm w).op x +
          q.transferSelf hR (J.pairingSelfEquiv (q.restriction P x v w)) := by
  rw [map_add, q.map_add_apply, formDualMap_symm_comp_comp_symm, transferSelf]

private theorem mapSelf_add_apply (r s : R) (x : F.obj (op ⟨ModuleCat.of R R, hR⟩)) :
    mapSelf hR F (r + s) x = mapSelf hR F r x + mapSelf hR F s x +
      q.transferSelf hR (J.pairingSelfEquiv (q.restrictionSelf hR x r s)) :=
  q.map_symm_add_apply hR (P := ⟨ModuleCat.of R R, hR⟩) r s x

/-- **The form parameter of a quadratic functor** `F`, on the abelian group `F(R)`. A scalar `r`
acts through the endomorphism `s ↦ s * r` of `R`. The transfer and the restriction are those of `F`
at `R`, where the pairings of `R` with itself are identified with `M` by the value at `(1, 1)`. -/
noncomputable def formParameter : J.FormParameter (F.obj (op ⟨ModuleCat.of R R, hR⟩)) where
  action :=
    { toFun := mapSelf hR F
      map_zero' := DFunLike.ext _ _ fun x ↦ by
        rw [mapSelf_apply, map_zero, q.map_zero_apply, AddMonoid.End.zero_apply]
      map_one' := DFunLike.ext _ _ fun x ↦ by
        rw [mapSelf_apply, fullSubcategoryHomSelfAddEquiv_symm_one, op_id,
          CategoryTheory.Functor.map_id, ConcreteCategory.id_apply, AddMonoid.End.one_apply]
      map_mul' r s := DFunLike.ext _ _ fun x ↦ by
        rw [AddMonoid.End.coe_mul, Function.comp_apply, mapSelf_apply, mapSelf_apply,
          mapSelf_apply, map_symm_map_apply, fullSubcategoryHomSelfAddEquiv_symm_apply_hom_hom,
          LinearMap.toSpanSingleton_apply, smul_eq_mul] }
  transfer := (q.transferSelf hR).comp J.pairingSelfEquiv.toAddMonoidHom
  restriction := J.pairingSelfEquiv.symm.toAddMonoidHom.comp (q.restrictionSelf hR)
  transfer_involution m := by
    simpa using q.transferSelf_formTranspose hR (J.pairingSelfEquiv m)
  apply_restriction x := by
    simpa using congrArg (fun φ : R →ₗ[R] J.FormDual R ↦ φ 1 1)
      (q.formTranspose_restrictionSelf hR x)
  restriction_transfer m := by
    simp [restrictionSelf_transferSelf, norm_apply]
  transfer_diagonalAction r m := by
    simp [mapSelf_transferSelf, diagonalAction_apply]
  restriction_action r x := by
    simp [restrictionSelf_mapSelf, diagonalAction_apply, ← pairing_self_apply]
  action_add_apply r s x := by
    rw [add_comm r]
    simp [q.mapSelf_add_apply hR s r x, pairing_self_apply (q.restrictionSelf hR x) s r,
      add_comm (mapSelf hR F s x)]

@[simp]
theorem formParameter_action_apply (r : R) (x : F.obj (op ⟨ModuleCat.of R R, hR⟩)) :
    (q.formParameter hR).action r x =
      F.map ((fullSubcategoryHomSelfAddEquiv hR ⟨ModuleCat.of R R, hR⟩).symm r).op x :=
  (rfl)

@[simp]
theorem formParameter_transfer_apply (m : M) :
    (q.formParameter hR).transfer m =
      q.transfer ⟨ModuleCat.of R R, hR⟩ (J.pairingSelfEquiv m) :=
  (rfl)

@[simp]
theorem formParameter_restriction_apply (x : F.obj (op ⟨ModuleCat.of R R, hR⟩)) :
    (q.formParameter hR).restriction x =
      J.pairingSelfEquiv.symm (q.restriction ⟨ModuleCat.of R R, hR⟩ x) :=
  (rfl)

/-- The hermitian form of an element `x` of `F(P)`, with values in the form parameter of `F`. Its
pairing is the restriction of `x`, and its value at a vector `v` is the pullback of `x` along the
map `r ↦ r • v` from `R` to `P`. -/
noncomputable def toHermitianForm (P : S.FullSubcategory) :
    F.obj (op P) →+ (q.formParameter hR).HermitianForm P.obj where
  toFun x :=
    { pairing := q.restriction P x
      toFun v := F.map ((fullSubcategoryHomSelfAddEquiv hR P).symm v).op x
      formTranspose_pairing := q.formTranspose_restriction P x
      apply_smul' r v := by
        rw [formParameter_action_apply, map_symm_map_apply,
          fullSubcategoryHomSelfAddEquiv_symm_apply_hom_hom, LinearMap.toSpanSingleton_apply]
      apply_add' v w := by
        rw [q.map_symm_add_apply, formParameter_transfer_apply, transferSelf]
      restriction_toFun' v := by
        rw [formParameter_restriction_apply, q.restriction_map, formDualMap_symm_comp_comp_symm,
          AddEquiv.symm_apply_apply] }
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

@[simp]
theorem pairing_toHermitianForm (P : S.FullSubcategory) (x : F.obj (op P)) :
    (q.toHermitianForm hR P x).pairing = q.restriction P x :=
  (rfl)

@[simp]
theorem toHermitianForm_apply (P : S.FullSubcategory) (x : F.obj (op P)) (v : P.obj) :
    q.toHermitianForm hR P x v =
      F.map ((fullSubcategoryHomSelfAddEquiv hR P).symm v).op x :=
  (rfl)

/-- The hermitian form of `x` is natural in the module. -/
@[simp]
theorem toHermitianForm_map {P P' : S.FullSubcategory} (u : P ⟶ P') (x : F.obj (op P')) :
    q.toHermitianForm hR P (F.map u.op x) =
      FormParameter.HermitianForm.comap u.hom.hom (q.toHermitianForm hR P' x) := by
  refine FormParameter.HermitianForm.ext (by
    rw [FormParameter.HermitianForm.pairing_comap, pairing_toHermitianForm,
      pairing_toHermitianForm, q.restriction_map]) fun v ↦ ?_
  rw [FormParameter.HermitianForm.comap_apply, toHermitianForm_apply, toHermitianForm_apply,
    map_symm_map_apply]

/-- The hermitian form of the transfer of a pairing is the hermitian form of the pairing. -/
@[simp]
theorem toHermitianForm_transfer (P : S.FullSubcategory) (φ : P.obj →ₗ[R] J.FormDual P.obj) :
    q.toHermitianForm hR P (q.transfer P φ) =
      FormParameter.HermitianForm.ofPairing (q.formParameter hR) φ := by
  refine FormParameter.HermitianForm.ext (by
    rw [pairing_toHermitianForm, q.restriction_transfer,
      FormParameter.HermitianForm.pairing_ofPairing]) fun v ↦ ?_
  rw [toHermitianForm_apply, q.map_transfer,
    formDualMap_symm_comp_comp_symm, FormParameter.HermitianForm.ofPairing_apply,
    formParameter_transfer_apply]

/-- The value at `1` of the hermitian form on `R` of an element `x` of `F(R)` is `x`. -/
@[simp]
theorem toHermitianForm_self_apply_one (x : F.obj (op ⟨ModuleCat.of R R, hR⟩)) :
    (q.toHermitianForm hR ⟨ModuleCat.of R R, hR⟩ x).toFun (1 : R) = x := by
  rw [toHermitianForm_apply, fullSubcategoryHomSelfAddEquiv_symm_one, op_id,
    CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]

end QuadraticStructure

/-- The morphism between the form parameters on `F(R)` and `G(R)` induced by a morphism of quadratic
functors. -/
noncomputable def QuadraticFunctor.Hom.formParameter {F G : QuadraticFunctor.{w} J S}
    (α : F.Hom G) : (F.str.formParameter hR).Hom (G.str.formParameter hR) where
  toAddMonoidHom := (α.hom.app (op ⟨ModuleCat.of R R, hR⟩)).hom
  map_action' r x := by
    simp [NatTrans.naturality_apply]
  map_transfer' m := by
    rw [QuadraticStructure.formParameter_transfer_apply,
      QuadraticStructure.formParameter_transfer_apply, AddMonoidHom.toFun_eq_coe, α.app_transfer]
  restriction_map' x := by
    rw [QuadraticStructure.formParameter_restriction_apply,
      QuadraticStructure.formParameter_restriction_apply, AddMonoidHom.toFun_eq_coe,
      α.restriction_app]

@[simp]
theorem QuadraticFunctor.Hom.formParameter_apply {F G : QuadraticFunctor.{w} J S} (α : F.Hom G)
    (x : F.functor.obj (op ⟨ModuleCat.of R R, hR⟩)) :
    α.formParameter hR x = α.hom.app (op ⟨ModuleCat.of R R, hR⟩) x :=
  (rfl)

@[simp]
theorem QuadraticFunctor.Hom.formParameter_id (F : QuadraticFunctor.{w} J S) :
    QuadraticFunctor.Hom.formParameter hR (𝟙 F) = .id (F.str.formParameter hR) := by
  ext x
  simp

@[simp]
theorem QuadraticFunctor.Hom.formParameter_comp {F G H : QuadraticFunctor.{w} J S} (α : F ⟶ G)
    (β : G ⟶ H) : QuadraticFunctor.Hom.formParameter hR (α ≫ β) =
      (QuadraticFunctor.Hom.formParameter hR β).comp (QuadraticFunctor.Hom.formParameter hR α) := by
  ext x
  simp

/-- The hermitian form of an element of `F(P)` is natural in the functor. -/
@[simp]
theorem QuadraticStructure.toHermitianForm_app {F G : QuadraticFunctor.{w} J S} (α : F ⟶ G)
    (P : S.FullSubcategory) (x : F.functor.obj (op P)) :
    G.str.toHermitianForm hR P (α.hom.app (op P) x) =
      FormParameter.HermitianForm.map (α.formParameter hR) (F.str.toHermitianForm hR P x) := by
  refine FormParameter.HermitianForm.ext (by simp) fun v ↦ ?_
  rw [FormParameter.HermitianForm.map_apply, QuadraticFunctor.Hom.formParameter_apply,
    toHermitianForm_apply, toHermitianForm_apply, NatTrans.naturality_apply]

end TauCeti.ModuleWithInvolution
