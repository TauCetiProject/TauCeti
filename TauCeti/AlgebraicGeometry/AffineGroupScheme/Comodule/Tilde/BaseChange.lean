/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Tilde.Representation
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange.Representation

/-!
# The representation of a comodule after base change

Let `H` be a commutative Hopf algebra over a commutative ring `R`, `s : S ⟶ Spec R` a morphism of
schemes and `V` a right comodule over `H`. The points of the base change of `Spec H` to `S` act on
the quasi-coherent module `s^* V~`. This is a left action: if the coaction sends `v` to
`∑ vᵢ ⊗ hᵢ`, a point `g` sends `v` to `∑ g(hᵢ) vᵢ`.

The scheme `S` need not be affine, and there is no finiteness, projectivity or flatness hypothesis
on `V` or on `H`.

## Main definitions

* `TauCeti.ComoduleCat.qcohRepresentationOver H s`: the functor sending a comodule `V` to the
  representation of `TauCeti.GroupScheme.hopfSpecOver H s` on `s^* V~`.
* `TauCeti.ComoduleCat.qcohRepresentationOverCompForgetIso H s`: forgetting the action gives the
  functor `V ↦ s^* V~`.
* `TauCeti.ComoduleCat.qcohRepresentationOverCompForgetCompToModulesIso H s`: the same
  comparison in the category of all modules on `S`.

## Main results

* `TauCeti.ComoduleCat.qcohRepresentationOver_obj_action_hom_hom` and
  `TauCeti.ComoduleCat.qcohRepresentationOver_obj_action_inv_hom`: a point of the base change acts
  as the point of `Spec H` that it gives by projection.
-/

public section

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry Pseudofunctor
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped MonObj

namespace TauCeti

variable {R : Type u} [CommRing R] (H : Type u) [CommRing H] [HopfAlgebra R H]
  {S : Scheme.{u}} (s : S ⟶ Spec (.of R))

/-- The functor sending a comodule `V` over `H` to the representation of the points of the base
change of `Spec H` along `s : S ⟶ Spec R` on the pullback `s^* V~`. -/
-- The action formula below uses the underlying module of the representation in the type of
-- a morphism.
@[expose]
def ComoduleCat.qcohRepresentationOver : ComoduleCat.{u, u, u} R H ⥤
    qcohPseudofunctor.{u}.Representation (yonedaGrp.obj (GroupScheme.hopfSpecOver H s)) :=
  ComoduleCat.qcohRepresentation R H ⋙
    Representation.pullback s ((Over.mapPullbackAdj s).compYonedaGrpIso.hom.app _)

/-- The module of the representation of a comodule `V` is `s^* V~`. -/
-- The proof is a bare `rfl` so that `simp` also rewrites the objects in the types of morphisms.
@[simp]
theorem ComoduleCat.qcohRepresentationOver_obj_obj (V : ComoduleCat.{u, u, u} R H) :
    ((ComoduleCat.qcohRepresentationOver H s).obj V).obj =
      (qcohPseudofunctor.map s.op.toLoc).toFunctor.obj
        ((tildeEquiv (R := .of R)).functor.obj (.of R V)) :=
  rfl

/-- A morphism of comodules `f` acts on the modules of the representations by `s^* f~`. -/
@[simp]
theorem ComoduleCat.qcohRepresentationOver_map_hom {V W : ComoduleCat.{u, u, u} R H} (f : V ⟶ W) :
    ((ComoduleCat.qcohRepresentationOver H s).map f).hom =
      (qcohPseudofunctor.map s.op.toLoc).toFunctor.map
        ((tildeEquiv (R := .of R)).functor.map (ModuleCat.ofHom f.toLinearMap)) :=
  (Representation.pullback_map_hom s ((Over.mapPullbackAdj s).compYonedaGrpIso.hom.app _)
    ((ComoduleCat.qcohRepresentation R H).map f)).trans
    (congrArg (qcohPseudofunctor.map s.op.toLoc).toFunctor.map
      (Comodule.qcohRepresentationMap_hom f))

/-- A point `g` of the base change of `Spec H` over `q : Y ⟶ S` acts on `q^* s^* V~ ≅ (q ≫ s)^* V~`
as the point of `Spec H` over `q ≫ s` given by `g`. -/
@[simp]
theorem ComoduleCat.qcohRepresentationOver_obj_action_hom_hom (V : ComoduleCat.{u, u, u} R H)
    {Y : Scheme.{u}} (q : Y ⟶ S) (g : Over.mk q ⟶ (GroupScheme.hopfSpecOver H s).X) :
    (((ComoduleCat.qcohRepresentationOver H s).obj V).action q g).hom.hom =
      (Scheme.Modules.pullbackComp q s).hom.app (tilde (ModuleCat.of R V)) ≫
        Comodule.tildeEnd (H := H) (T := Over.mk (q ≫ s)) V
            (((Over.mapPullbackAdj s).homEquiv (Over.mk q)
              ((Spec (.of H)).asOver (Spec (.of R)))).symm g) ≫
          (Scheme.Modules.pullbackComp q s).inv.app (tilde (ModuleCat.of R V)) := by
  -- `qcohRepresentationOver` is this pullback by definition.
  -- `GroupScheme.hopfSpecOver H s` is the image of `hopfSpec` under `(Over.pullback s).mapGrp`. Its
  -- underlying object is the pullback of `Spec H` used in the adjunction, by
  -- `Functor.mapGrp_obj_X` and `hopfSpec_obj_eq_asOver`.
  refine (s.representationPullback_obj_action_hom_hom
    ((ComoduleCat.qcohRepresentation R H).obj V) q g).trans ?_
  exact congr(_ ≫ $(Comodule.qcohRepresentation_action_hom_hom H V (q ≫ s) _) ≫ _)

/-- The inverse of the action of a point `g` of the base change of `Spec H` is the action of the
inverse of the point of `Spec H` given by `g`. -/
@[simp]
theorem ComoduleCat.qcohRepresentationOver_obj_action_inv_hom (V : ComoduleCat.{u, u, u} R H)
    {Y : Scheme.{u}} (q : Y ⟶ S) (g : Over.mk q ⟶ (GroupScheme.hopfSpecOver H s).X) :
    (((ComoduleCat.qcohRepresentationOver H s).obj V).action q g).inv.hom =
      (Scheme.Modules.pullbackComp q s).hom.app (tilde (ModuleCat.of R V)) ≫
        Comodule.tildeEnd (H := H) (T := Over.mk (q ≫ s)) V
            (((Over.mapPullbackAdj s).homEquiv (Over.mk q)
              ((Spec (.of H)).asOver (Spec (.of R)))).symm g)⁻¹ ≫
          (Scheme.Modules.pullbackComp q s).inv.app (tilde (ModuleCat.of R V)) := by
  -- The same definitions as in `qcohRepresentationOver_obj_action_hom_hom` are used here.
  refine (s.representationPullback_obj_action_inv_hom
    ((ComoduleCat.qcohRepresentation R H).obj V) q g).trans ?_
  exact congr(_ ≫ $(Comodule.qcohRepresentation_action_inv_hom H V (q ≫ s) _) ≫ _)

/-- Forgetting the action on the representation of a comodule `V` after base change gives the
pullback `s^* V~`, naturally in `V`. -/
def ComoduleCat.qcohRepresentationOverCompForgetIso :
    ComoduleCat.qcohRepresentationOver H s ⋙ Representation.forget qcohPseudofunctor.{u} _ ≅
      forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R) ⋙ (tildeEquiv (R := .of R)).functor ⋙
        (qcohPseudofunctor.map s.op.toLoc).toFunctor :=
  -- Both functors send `V` to `s^* V~` by definition, see `qcohRepresentationOver_obj_obj`.
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ (Category.comp_id _).trans
    ((ComoduleCat.qcohRepresentationOver_map_hom H s f).trans (Category.id_comp _).symm)

-- The next two lemmas are not `simp` lemmas. If `simp` replaced the components by identities, then
-- `Iso.hom_inv_id_app` and `Iso.inv_hom_id_app` would no longer apply.
/-- The components of `qcohRepresentationOverCompForgetIso H s` are identities. -/
theorem ComoduleCat.qcohRepresentationOverCompForgetIso_hom_app (V : ComoduleCat.{u, u, u} R H) :
    (ComoduleCat.qcohRepresentationOverCompForgetIso H s).hom.app V =
      𝟙 ((qcohPseudofunctor.map s.op.toLoc).toFunctor.obj
        ((tildeEquiv (R := .of R)).functor.obj (.of R V))) :=
  (rfl)

/-- The components of the inverse of `qcohRepresentationOverCompForgetIso H s` are identities. -/
theorem ComoduleCat.qcohRepresentationOverCompForgetIso_inv_app (V : ComoduleCat.{u, u, u} R H) :
    (ComoduleCat.qcohRepresentationOverCompForgetIso H s).inv.app V =
      𝟙 ((qcohPseudofunctor.map s.op.toLoc).toFunctor.obj
        ((tildeEquiv (R := .of R)).functor.obj (.of R V))) :=
  (rfl)

/-- The underlying module of the representation of a comodule `V` after base change is the
pullback `s^* V~`, naturally in `V`. -/
def ComoduleCat.qcohRepresentationOverCompForgetCompToModulesIso :
    ComoduleCat.qcohRepresentationOver H s ⋙ Representation.forget qcohPseudofunctor.{u} _ ⋙
      QuasicoherentSheaf.toModules S ≅
      forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R) ⋙ tilde.functor (.of R) ⋙
        Scheme.Modules.pullback s :=
  -- The functor of `tildeEquiv` lifts `tilde.functor` to quasi-coherent sheaves, and the
  -- transition of `qcohPseudofunctor` lifts pullback. After inclusion into all modules and
  -- reassociation, the target is thus forgetful followed by tilde and pullback by definition.
  Functor.isoWhiskerRight (ComoduleCat.qcohRepresentationOverCompForgetIso H s)
    (QuasicoherentSheaf.toModules S)

-- As above, leave both components intact for cancellation by `Iso.hom_inv_id_app` and
-- `Iso.inv_hom_id_app`.
/-- The comparison on underlying modules at `V` is the identity on `s^* V~`. -/
theorem ComoduleCat.qcohRepresentationOverCompForgetCompToModulesIso_hom_app
    (V : ComoduleCat.{u, u, u} R H) :
    (ComoduleCat.qcohRepresentationOverCompForgetCompToModulesIso H s).hom.app V =
      𝟙 ((Scheme.Modules.pullback s).obj (tilde (ModuleCat.of R V))) :=
  -- Whiskering applies the inclusion to the identity of the quasi-coherent pullback.
  (congrArg (QuasicoherentSheaf.toModules S).map
    (ComoduleCat.qcohRepresentationOverCompForgetIso_hom_app H s V)).trans
      (CategoryTheory.Functor.map_id _ _)

/-- The inverse comparison on underlying modules at `V` is the identity on `s^* V~`. -/
theorem ComoduleCat.qcohRepresentationOverCompForgetCompToModulesIso_inv_app
    (V : ComoduleCat.{u, u, u} R H) :
    (ComoduleCat.qcohRepresentationOverCompForgetCompToModulesIso H s).inv.app V =
      𝟙 ((Scheme.Modules.pullback s).obj (tilde (ModuleCat.of R V))) :=
  -- Whiskering applies the inclusion to the identity of the quasi-coherent pullback.
  (congrArg (QuasicoherentSheaf.toModules S).map
    (ComoduleCat.qcohRepresentationOverCompForgetIso_inv_app H s V)).trans
      (CategoryTheory.Functor.map_id _ _)

end TauCeti
