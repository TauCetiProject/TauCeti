/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Preadditive
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Tilde.Basic
public import TauCeti.CategoryTheory.Sites.Descent.Representation.Basic

/-!
# Comodules as representations on quasi-coherent modules

Let `H` be a commutative Hopf algebra over a commutative ring `R`. The presheaf of points of the
affine group scheme `Spec H` over `Spec R` acts on the quasi-coherent module `V~` of a comodule `V`
(`TauCeti.Comodule.tildeAction`). This file packages the action as a representation of the presheaf
of points in quasi-coherent modules (`CategoryTheory.Pseudofunctor.Representation`), functorially
in the comodule. When descent is effective, twisting this representation by a torsor cocycle
gives the associated quasi-coherent module.

There is no finiteness, projectivity or flatness hypothesis on `V` or on `H`.

## Main definitions

* `TauCeti.Comodule.qcohRepresentation R H V`: the representation of the points of `Spec H` on
  `V~`.
* `TauCeti.Comodule.qcohRepresentationMap φ`: the morphism of representations given by a morphism
  of comodules.
* `TauCeti.ComoduleCat.qcohRepresentation R H`: the resulting functor on the category of
  comodules.
* `TauCeti.ComoduleCat.qcohRepresentationCompForgetIso R H`: forgetting the action gives the
  quasi-coherent module of the underlying module.

## Main results

* `TauCeti.Comodule.qcohRepresentation_action_hom_hom`: a point `g : T ⟶ Spec H` over
  `q : T ⟶ Spec R` acts on `q^* V~` by `TauCeti.Comodule.tildeEnd V g`.
* `TauCeti.Comodule.qcohRepresentation_action_inv_hom`: its inverse acts by
  `TauCeti.Comodule.tildeEnd V g⁻¹`.

* `BialgHom.qcohRepresentation_obj_corestrict_action_hom`: a point acts on a
  corestricted comodule through its image under the homomorphism of group schemes.

## Reference

M. Demazure and A. Grothendieck, *Schémas en groupes I*, SGA 3, Springer (1970), Exposé I,
Proposition 4.7.2 (the direction from comodules to equivariant modules).
-/

public section

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped CategoryTheory.MonObj

namespace TauCeti

variable (R : Type u) [CommRing R] (H : Type u) [CommRing H] [HopfAlgebra R H]

namespace Comodule

variable (V : Type u) [AddCommGroup V] [Module R V] [Comodule R H V]

/-- **The representation given by a comodule.** The presheaf of points of the affine group scheme
`Spec H` acts on the quasi-coherent module `V~` on `Spec R` of a comodule `V`. -/
@[expose, simps obj]
def qcohRepresentation : qcohPseudofunctor.{u}.Representation
    (yonedaGrp.obj ((hopfSpec (.of R)).obj (op (.of R H)))) where
  obj := (tildeEquiv (R := .of R)).functor.obj (.of R V)
  ρ := tildeAction H V

variable {R} in
/-- A point `g : T ⟶ Spec H` over `q : T ⟶ Spec R` acts on `q^* V~` by `tildeEnd V g`. -/
@[simp]
theorem qcohRepresentation_action_hom_hom {T : Scheme.{u}} (q : T ⟶ Spec (.of R))
    (g : Over.mk q ⟶ (Spec (.of H)).asOver (Spec (.of R))) :
    ((qcohRepresentation R H V).action q g).hom.hom = tildeEnd V g := by
  have h := (qcohRepresentation R H V).action_def q g
  -- The field ρ of qcohRepresentation R H V is tildeAction H V by definition.
  exact congr(($h).hom.hom).trans (tildeAction_app_hom_hom H V (T := Over.mk q) g)

variable {R} in
/-- The inverse action of a point `g` on `q^* V~` is given by `tildeEnd V g⁻¹`. -/
@[simp]
theorem qcohRepresentation_action_inv_hom {T : Scheme.{u}} (q : T ⟶ Spec (.of R))
    (g : Over.mk q ⟶ (Spec (.of H)).asOver (Spec (.of R))) :
    ((qcohRepresentation R H V).action q g).inv.hom = tildeEnd V g⁻¹ := by
  have h := (qcohRepresentation R H V).action_def q g
  -- The field ρ of qcohRepresentation R H V is tildeAction H V by definition.
  exact congr(($h).inv.hom).trans (tildeAction_app_inv_hom H V (T := Over.mk q) g)

variable {R H V} {W : Type u} [AddCommGroup W] [Module R W] [Comodule R H W]

/-- A morphism of comodules gives a morphism of the representations on quasi-coherent modules. -/
def qcohRepresentationMap (φ : Comodule.Hom R H V W) :
    qcohRepresentation R H V ⟶ qcohRepresentation R H W where
  hom := (tildeEquiv (R := .of R)).functor.map (ModuleCat.ofHom φ.toLinearMap)
  comm _ q g := by
    apply InducedCategory.hom_ext
    have h := qcohPseudofunctor_map_toFunctor_map_hom q.op.toLoc
      ((tildeEquiv (R := .of R)).functor.map (ModuleCat.ofHom φ.toLinearMap))
    -- The underlying map of tildeEquiv.functor.map f is tilde.map f by definition.
    refine (ObjectProperty.FullSubcategory.comp_hom _ _ _).trans ?_
    refine (congrArg₂ (· ≫ ·) (qcohRepresentation_action_hom_hom H V q g) h).trans ?_
    refine (tildeEnd_naturality (T := Over.mk q) φ g).trans ?_
    exact ((ObjectProperty.FullSubcategory.comp_hom _ _ _).trans
      (congrArg₂ (· ≫ ·) h (qcohRepresentation_action_hom_hom H W q g))).symm

/-- The underlying map of quasi-coherent modules is induced by the underlying linear map. -/
@[simp]
theorem qcohRepresentationMap_hom (φ : Comodule.Hom R H V W) :
    (qcohRepresentationMap φ).hom =
      (tildeEquiv (R := .of R)).functor.map (ModuleCat.ofHom φ.toLinearMap) := by
  unfold qcohRepresentationMap
  rfl

end Comodule

namespace ComoduleCat

/-- The functor sending a comodule `V` over `H` to the representation of the points of `Spec H` on
the quasi-coherent module `V~`. -/
@[expose, simps]
def qcohRepresentation : ComoduleCat.{u, u, u} R H ⥤ qcohPseudofunctor.{u}.Representation
    (yonedaGrp.obj ((hopfSpec (.of R)).obj (op (.of R H)))) where
  obj V := Comodule.qcohRepresentation R H V
  map φ := Comodule.qcohRepresentationMap φ
  map_id V := by
    apply Pseudofunctor.Representation.hom_ext
    rw [Comodule.qcohRepresentationMap_hom, Pseudofunctor.Representation.id_hom]
    rw [toLinearMap_id, ModuleCat.ofHom_id]
    -- Rewriting by map_id leaves identities on different presentations of the same object.
    -- The fibre is QuasicoherentSheaf and (Comodule.qcohRepresentation R H V).obj is
    -- tildeEquiv.functor.obj (.of R V), both by definition.
    exact (tildeEquiv (R := .of R)).functor.map_id (.of R V)
  map_comp φ ψ := by
    apply Pseudofunctor.Representation.hom_ext
    simp only [Pseudofunctor.Representation.comp_hom, Comodule.qcohRepresentationMap_hom,
      toLinearMap_comp, ModuleCat.ofHom_comp]
    -- Rewriting by map_comp leaves composites in different presentations of the category.
    -- The fibre of qcohPseudofunctor is QuasicoherentSheaf and the representation objects
    -- are the images under tildeEquiv.functor, both by definition.
    exact (tildeEquiv (R := .of R)).functor.map_comp (ModuleCat.ofHom φ.toLinearMap)
      (ModuleCat.ofHom ψ.toLinearMap)

/-- Forgetting the action on the representation of a comodule `V` gives the quasi-coherent module
`V~` of the underlying module. -/
def qcohRepresentationCompForgetIso :
    qcohRepresentation R H ⋙ Pseudofunctor.Representation.forget qcohPseudofunctor.{u}
        (yonedaGrp.obj ((hopfSpec (.of R)).obj (op (.of R H)))) ≅
      forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R) ⋙ (tildeEquiv (R := .of R)).functor :=
  -- Both functors send `V` to `tildeEquiv.functor.obj (.of R V)` by definition.
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun φ ↦ (Category.comp_id _).trans
    ((Comodule.qcohRepresentationMap_hom φ).trans (Category.id_comp _).symm)

-- The next two lemmas are not `simp` lemmas. If `simp` replaced the components by identities, then
-- `Iso.hom_inv_id_app` and `Iso.inv_hom_id_app` would no longer apply.
/-- The components of `qcohRepresentationCompForgetIso R H` are identities. -/
theorem qcohRepresentationCompForgetIso_hom_app (V : ComoduleCat.{u, u, u} R H) :
    (qcohRepresentationCompForgetIso R H).hom.app V =
      𝟙 ((tildeEquiv (R := .of R)).functor.obj (.of R V)) :=
  (rfl)

/-- The inverse components of `qcohRepresentationCompForgetIso R H` are identities. -/
theorem qcohRepresentationCompForgetIso_inv_app (V : ComoduleCat.{u, u, u} R H) :
    (qcohRepresentationCompForgetIso R H).inv.app V =
      𝟙 ((tildeEquiv (R := .of R)).functor.obj (.of R V)) :=
  (rfl)

variable {R H} in
/-- **Corestriction.** For a comodule `V` over `A` and a homomorphism `π : A ⟶ H`, a point `g` of
`Spec H` acts on the corestricted comodule as its image under `Spec π` acts on `V`. -/
theorem _root_.BialgHom.qcohRepresentation_obj_corestrict_action_hom
    {A : Type u} [CommRing A] [HopfAlgebra R A]
    (π : A →ₐc[R] H) (V : ComoduleCat.{u, u, u} R A) {T : Scheme.{u}} (q : T ⟶ Spec (.of R))
    (g : Over.mk q ⟶ (Spec (.of H)).asOver (Spec (.of R))) :
    (((qcohRepresentation R H).obj ((corestrict π.toCoalgHom).obj V)).action q g).hom =
      (((qcohRepresentation R A).obj V).action q
        (g ≫ ((hopfSpec (.of R)).map (CommHopfAlgCat.ofHom π).op).hom.hom)).hom := by
  have point : ((hopfSpec (.of R)).map (CommHopfAlgCat.ofHom π).op).hom.hom =
      (Spec.map (CommRingCat.ofHom (π : A →ₐ[R] H).toRingHom)).asOver (Spec (.of R)) := by
    ext1
    exact hopfSpec_map_hom_hom_left (S := .of R) (CommHopfAlgCat.ofHom π)
  erw [point]
  exact InducedCategory.hom_ext <| (Comodule.qcohRepresentation_action_hom_hom H _ q g).trans <|
    (Comodule.tildeEnd_corestrict V π (T := Over.mk q) g).trans
      (Comodule.qcohRepresentation_action_hom_hom A V q _).symm

end ComoduleCat

end TauCeti
