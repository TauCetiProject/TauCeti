/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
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

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommMonoid M] [Module R M]
  {J : ModuleWithInvolution R M} {S : ObjectProperty (ModuleCat.{u} R)}
  (hR : S (ModuleCat.of R R))

/-- The linear map `r ↦ r • v` from `R` to a module `P` given by a vector `v`, as a morphism in a
class of modules which contains `R`. -/
private def vectorHom {P : S.FullSubcategory} (v : P.obj) :
    (⟨ModuleCat.of R R, hR⟩ : S.FullSubcategory) ⟶ P :=
  ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton R P.obj v))

@[simp]
private theorem vectorHom_hom_hom {P : S.FullSubcategory} (v : P.obj) :
    (vectorHom hR v).hom.hom = LinearMap.toSpanSingleton R P.obj v :=
  (rfl)

@[simp]
private theorem vectorHom_comp {P Q : S.FullSubcategory} (v : P.obj) (u : P ⟶ Q) :
    vectorHom hR v ≫ u = vectorHom hR (u.hom.hom v) :=
  ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.comp_toSpanSingleton _ _

private theorem vectorHom_add {P : S.FullSubcategory} (v w : P.obj) :
    vectorHom hR (v + w) = vectorHom hR v + vectorHom hR w :=
  ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.toSpanSingleton_add _ _

@[simp]
private theorem vectorHom_zero {P : S.FullSubcategory} : vectorHom hR (0 : P.obj) = 0 :=
  ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.toSpanSingleton_zero _ _

@[simp]
private theorem vectorHom_one : vectorHom hR (P := ⟨ModuleCat.of R R, hR⟩) (1 : R) = 𝟙 _ :=
  ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext_ring (one_smul R (1 : R))

/-! ### The form parameter of a quadratic functor -/

variable {F : S.FullSubcategoryᵒᵖ ⥤ AddCommGrpCat.{w}}

/-- The pullback of a pairing `φ` along two vectors `v` and `w` is the pairing of `R` with itself
given by `φ (v, w)`. -/
private theorem formDualMap_vectorHom_comp_comp {P : S.FullSubcategory}
    (φ : P.obj →ₗ[R] J.FormDual P.obj) (v w : P.obj) :
    J.formDualMap (vectorHom hR w).hom.hom ∘ₗ φ ∘ₗ (vectorHom hR v).hom.hom =
      J.pairingSelfEquiv (φ v w) := by
  rw [vectorHom_hom_hom, vectorHom_hom_hom, formDualMap_toSpanSingleton_comp_comp_toSpanSingleton]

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

private theorem map_transferSelf (r : R) (φ : R →ₗ[R] J.FormDual R) :
    F.map (vectorHom hR (P := ⟨ModuleCat.of R R, hR⟩) r).op (q.transferSelf hR φ) =
      q.transferSelf hR (J.pairingSelfEquiv (φ r r)) :=
  (q.map_transfer (vectorHom hR (P := ⟨ModuleCat.of R R, hR⟩) r) φ).trans <|
    congrArg (q.transferSelf hR)
      (formDualMap_vectorHom_comp_comp hR (P := ⟨ModuleCat.of R R, hR⟩) φ r r)

private theorem restrictionSelf_map (r : R) (x : F.obj (op ⟨ModuleCat.of R R, hR⟩)) :
    q.restrictionSelf hR (F.map (vectorHom hR (P := ⟨ModuleCat.of R R, hR⟩) r).op x) =
      J.pairingSelfEquiv (q.restrictionSelf hR x r r) :=
  (q.restriction_map (vectorHom hR (P := ⟨ModuleCat.of R R, hR⟩) r) x).trans <|
    formDualMap_vectorHom_comp_comp hR (P := ⟨ModuleCat.of R R, hR⟩) (q.restrictionSelf hR x) r r

/-- The expansion of the pullback along a sum of two vectors. -/
private theorem map_vectorHom_add_apply {P : S.FullSubcategory} (v w : P.obj) (x : F.obj (op P)) :
    F.map (vectorHom hR (v + w)).op x =
      F.map (vectorHom hR v).op x + F.map (vectorHom hR w).op x +
        q.transferSelf hR (J.pairingSelfEquiv (q.restriction P x v w)) := by
  rw [vectorHom_add, q.map_add_apply, formDualMap_vectorHom_comp_comp, transferSelf]

variable (F) in
/-- The endomorphism of `F(R)` induced by the endomorphism `s ↦ s * r` of `R`. -/
private def mapSelf (r : R) : AddMonoid.End (F.obj (op ⟨ModuleCat.of R R, hR⟩)) :=
  (F.map (vectorHom hR (P := ⟨ModuleCat.of R R, hR⟩) r).op).hom

/-- This holds by definition, since `AddMonoid.End A` is the type of additive maps `A →+ A`. -/
private theorem mapSelf_apply (r : R) (x : F.obj (op ⟨ModuleCat.of R R, hR⟩)) :
    mapSelf hR F r x = F.map (vectorHom hR (P := ⟨ModuleCat.of R R, hR⟩) r).op x :=
  rfl

private theorem mapSelf_add_apply (r s : R) (x : F.obj (op ⟨ModuleCat.of R R, hR⟩)) :
    mapSelf hR F (r + s) x = mapSelf hR F r x + mapSelf hR F s x +
      q.transferSelf hR (J.pairingSelfEquiv (q.restrictionSelf hR x r s)) :=
  q.map_vectorHom_add_apply hR (P := ⟨ModuleCat.of R R, hR⟩) r s x

/-- **The form parameter of a quadratic functor** `F`, on the abelian group `F(R)`. A scalar `r`
acts through the endomorphism `s ↦ s * r` of `R`. The transfer and the restriction are those of `F`
at `R`, where the pairings of `R` with itself are identified with `M` by the value at `(1, 1)`. -/
def formParameter : J.FormParameter (F.obj (op ⟨ModuleCat.of R R, hR⟩)) where
  action :=
    { toFun := mapSelf hR F
      map_zero' := DFunLike.ext _ _ fun x ↦ by
        rw [mapSelf_apply, vectorHom_zero, q.map_zero_apply, AddMonoid.End.zero_apply]
      map_one' := DFunLike.ext _ _ fun x ↦ by
        rw [mapSelf_apply, vectorHom_one, op_id, CategoryTheory.Functor.map_id,
          ConcreteCategory.id_apply, AddMonoid.End.one_apply]
      map_mul' r s := DFunLike.ext _ _ fun x ↦ by
        have h : vectorHom hR (P := ⟨ModuleCat.of R R, hR⟩) (r * s) =
            vectorHom hR (P := ⟨ModuleCat.of R R, hR⟩) r ≫ vectorHom hR s := by
          simp
        rw [AddMonoid.End.coe_mul, Function.comp_apply, mapSelf_apply, mapSelf_apply,
          mapSelf_apply, h, op_comp, Functor.map_comp, ConcreteCategory.comp_apply] }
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
    simp [mapSelf_apply, map_transferSelf, diagonalAction_apply]
  restriction_action r x := by
    simp [mapSelf_apply, restrictionSelf_map, diagonalAction_apply, ← pairing_self_apply]
  action_add_apply r s x := by
    rw [add_comm r]
    simp [q.mapSelf_add_apply hR s r x, pairing_self_apply (q.restrictionSelf hR x) s r,
      add_comm (mapSelf hR F s x)]

@[simp]
theorem formParameter_action_apply (r : R) (x : F.obj (op ⟨ModuleCat.of R R, hR⟩)) :
    (q.formParameter hR).action r x =
      F.map (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton R R r)) :
        (⟨ModuleCat.of R R, hR⟩ : S.FullSubcategory) ⟶ ⟨ModuleCat.of R R, hR⟩).op x :=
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

/-- `formParameter_action_apply` in terms of `vectorHom`, to which the lemmas on `vectorHom`
apply. -/
private theorem formParameter_action_apply_eq_map_vectorHom (r : R)
    (x : F.obj (op ⟨ModuleCat.of R R, hR⟩)) : (q.formParameter hR).action r x =
      F.map (vectorHom hR (P := ⟨ModuleCat.of R R, hR⟩) r).op x := by
  rw [formParameter_action_apply, vectorHom]

/-- The hermitian form of an element `x` of `F(P)`, with values in the form parameter of `F`. Its
pairing is the restriction of `x`, and its value at a vector `v` is the pullback of `x` along the
map `r ↦ r • v` from `R` to `P`. -/
def toHermitianForm (P : S.FullSubcategory) :
    F.obj (op P) →+ (q.formParameter hR).HermitianForm P.obj where
  toFun x :=
    { pairing := q.restriction P x
      toFun v := F.map (vectorHom hR v).op x
      formTranspose_pairing := q.formTranspose_restriction P x
      apply_smul' r v := by
        have h : vectorHom hR (r • v) =
            vectorHom hR (P := ⟨ModuleCat.of R R, hR⟩) r ≫ vectorHom hR v := by
          simp
        rw [h, op_comp, Functor.map_comp, ConcreteCategory.comp_apply,
          formParameter_action_apply_eq_map_vectorHom]
      apply_add' v w := by
        rw [q.map_vectorHom_add_apply, formParameter_transfer_apply, transferSelf]
      restriction_toFun' v := by
        rw [formParameter_restriction_apply, q.restriction_map, formDualMap_vectorHom_comp_comp,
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
      F.map (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton R P.obj v)) :
        (⟨ModuleCat.of R R, hR⟩ : S.FullSubcategory) ⟶ P).op x :=
  (rfl)

/-- `toHermitianForm_apply` in terms of `vectorHom`, to which the lemmas on `vectorHom` apply. -/
private theorem toHermitianForm_apply_eq_map_vectorHom (P : S.FullSubcategory) (x : F.obj (op P))
    (v : P.obj) : q.toHermitianForm hR P x v = F.map (vectorHom hR v).op x :=
  rfl

/-- The hermitian form of `x` is natural in the module. -/
theorem toHermitianForm_map {P P' : S.FullSubcategory} (u : P ⟶ P') (x : F.obj (op P')) :
    q.toHermitianForm hR P (F.map u.op x) =
      FormParameter.HermitianForm.comap u.hom.hom (q.toHermitianForm hR P' x) := by
  refine FormParameter.HermitianForm.ext (by
    rw [FormParameter.HermitianForm.pairing_comap, pairing_toHermitianForm,
      pairing_toHermitianForm, q.restriction_map]) fun v ↦ ?_
  rw [FormParameter.HermitianForm.comap_apply, toHermitianForm_apply_eq_map_vectorHom,
    toHermitianForm_apply_eq_map_vectorHom, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← op_comp, vectorHom_comp]

/-- The hermitian form of the transfer of a pairing is the hermitian form of the pairing. -/
@[simp]
theorem toHermitianForm_transfer (P : S.FullSubcategory) (φ : P.obj →ₗ[R] J.FormDual P.obj) :
    q.toHermitianForm hR P (q.transfer P φ) =
      FormParameter.HermitianForm.ofPairing (q.formParameter hR) φ := by
  refine FormParameter.HermitianForm.ext (by
    rw [pairing_toHermitianForm, q.restriction_transfer,
      FormParameter.HermitianForm.pairing_ofPairing]) fun v ↦ ?_
  rw [toHermitianForm_apply_eq_map_vectorHom, q.map_transfer,
    formDualMap_vectorHom_comp_comp, FormParameter.HermitianForm.ofPairing_apply,
    formParameter_transfer_apply]

/-- The value at `1` of the hermitian form on `R` of an element `x` of `F(R)` is `x`. -/
@[simp]
theorem toHermitianForm_self_apply_one (x : F.obj (op ⟨ModuleCat.of R R, hR⟩)) :
    (q.toHermitianForm hR ⟨ModuleCat.of R R, hR⟩ x).toFun (1 : R) = x := by
  rw [toHermitianForm_apply_eq_map_vectorHom, vectorHom_one, op_id, CategoryTheory.Functor.map_id,
    ConcreteCategory.id_apply]

end QuadraticStructure

/-- The morphism between the form parameters on `F(R)` and `G(R)` induced by a morphism of quadratic
functors. -/
def QuadraticFunctor.Hom.formParameter {F G : QuadraticFunctor.{w} J S} (α : F.Hom G) :
    (F.str.formParameter hR).Hom (G.str.formParameter hR) where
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
theorem QuadraticStructure.toHermitianForm_app {F G : QuadraticFunctor.{w} J S} (α : F ⟶ G)
    (P : S.FullSubcategory) (x : F.functor.obj (op P)) :
    G.str.toHermitianForm hR P (α.hom.app (op P) x) =
      FormParameter.HermitianForm.map (α.formParameter hR) (F.str.toHermitianForm hR P x) := by
  refine FormParameter.HermitianForm.ext (by simp) fun v ↦ ?_
  rw [FormParameter.HermitianForm.map_apply, QuadraticFunctor.Hom.formParameter_apply,
    toHermitianForm_apply, toHermitianForm_apply, NatTrans.naturality_apply]

end TauCeti.ModuleWithInvolution
