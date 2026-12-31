/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Tilde.BaseChange
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Pullback

/-!
# Corestriction of comodules and restriction of representations

Let `π : A ⟶ B` be a homomorphism of commutative Hopf algebras over `R`, and let `f : X ⟶ S`
be a morphism over `Spec R`, with structure maps `x` and `s`. For an `A`-comodule `V`, the
pullback of `s^* V~` along `f` with the action through `Spec π` is the representation of
`Spec B` over `X` obtained from the corestricted comodule. On underlying modules the comparison
is the composition isomorphism `f^* s^* V~ ≅ x^* V~`.

## Main definition

* `BialgHom.qcohRepresentationOverCorestrictIso`: the natural comparison.
-/

public section

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry Pseudofunctor
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open Pseudofunctor.LocallyDiscreteOpToCat

namespace BialgHom

variable {R : Type u} [CommRing R] {A B : Type u} [CommRing A] [HopfAlgebra R A] [CommRing B]
  [HopfAlgebra R B] {S X : Scheme.{u}} {s : S ⟶ Spec (.of R)} {x : X ⟶ Spec (.of R)}

open TauCeti TauCeti.ComoduleCat TauCeti.GroupScheme

-- The typed abbreviation keeps the two point functors fixed during elaboration of the
-- equivariance proof. The public comparison uses `Over.pullbackYonedaGrpMap` directly.
/-- The homomorphism `Spec π` on points: for `f ≫ s = x`, a point of `Spec B` with values in a
scheme `T` over `X` gives a point of `Spec A` with values in `T` over `S`. -/
private abbrev hopfSpecOverMap (π : A →ₐc[R] B) (f : X ⟶ S) (w : f ≫ s = x) :
    yonedaGrp.obj (hopfSpecOver B x) ⟶ (Over.map f).op ⋙ yonedaGrp.obj (hopfSpecOver A s) :=
  Over.pullbackYonedaGrpMap ((hopfSpec (.of R)).map (CommHopfAlgCat.ofHom π).op) f w

/-- The iterated pullback comparison on underlying modules. -/
private def underlyingIso (π : A →ₐc[R] B) (f : X ⟶ S) (w : f ≫ s = x)
    (V : ComoduleCat.{u, u, u} R A) :
    ((qcohRepresentationOver A s ⋙ Representation.pullback f (hopfSpecOverMap π f w)).obj V).obj ≅
      ((corestrict π.toCoalgHom ⋙ qcohRepresentationOver B x).obj V).obj :=
  (qcohPseudofunctor.compIso s.op f.op x.op (by rw [← op_comp, w])
    ((qcohRepresentation R A).obj V).obj).symm

-- These two component equations name the maps of the underlying comparison before
-- `Representation.isoMk` supplies equivariance. Its projections then apply without reducing
-- the group scheme actions on both sides.
/-- The forward map uses the inverse compositor. -/
private lemma underlyingIso_hom (π : A →ₐc[R] B) (f : X ⟶ S) (w : f ≫ s = x)
    (V : ComoduleCat.{u, u, u} R A) :
    (underlyingIso π f w V).hom =
      (qcohPseudofunctor.compIso s.op f.op x.op (by rw [← op_comp, w])
        ((qcohRepresentation R A).obj V).obj).inv := by
  unfold underlyingIso
  exact Iso.symm_hom _

/-- The reverse map uses the forward compositor. -/
private lemma underlyingIso_inv (π : A →ₐc[R] B) (f : X ⟶ S) (w : f ≫ s = x)
    (V : ComoduleCat.{u, u, u} R A) :
    (underlyingIso π f w V).inv =
      (qcohPseudofunctor.compIso s.op f.op x.op (by rw [← op_comp, w])
        ((qcohRepresentation R A).obj V).obj).hom := by
  unfold underlyingIso
  exact Iso.symm_inv _

/-- The isomorphism `f^* s^* V~ ≅ x^* V~` is equivariant for the points of `Spec B` over `X`. -/
private theorem action_hom_comp_map_underlyingIso_hom (π : A →ₐc[R] B) (f : X ⟶ S) (w : f ≫ s = x)
    (V : ComoduleCat.{u, u, u} R A) ⦃Y : Scheme.{u}⦄ (q : Y ⟶ X)
    (g : (yonedaGrp.obj (hopfSpecOver B x)).obj (op (Over.mk q))) :
    (((qcohRepresentationOver A s ⋙ Representation.pullback f (hopfSpecOverMap π f w)).obj V).action
          q g).hom ≫ (qcohPseudofunctor.map q.op.toLoc).toFunctor.map
        (underlyingIso π f w V).hom =
      (qcohPseudofunctor.map q.op.toLoc).toFunctor.map
          (underlyingIso π f w V).hom ≫
        (((corestrict π.toCoalgHom ⋙ qcohRepresentationOver B x).obj V).action q g).hom := by
  rw [underlyingIso_hom]
  subst w
  let χ := (Over.mapPullbackAdj (f ≫ s)).compYonedaGrpIso.hom.app
      ((hopfSpec (.of R)).obj (op (.of R B))) ≫
    Functor.whiskerLeft (Over.map (f ≫ s)).op
      (yonedaGrp.map ((hopfSpec (.of R)).map (CommHopfAlgCat.ofHom π).op))
  have χ_apply (T : Over X) (b : (yonedaGrp.obj (hopfSpecOver B (f ≫ s))).obj (op T)) :
      χ.app (op T) b =
        ((Over.mapPullbackAdj (f ≫ s)).compYonedaGrpIso.hom.app
          ((hopfSpec (.of R)).obj (op (.of R B)))).app (op T) b ≫
            ((hopfSpec (.of R)).map (CommHopfAlgCat.ofHom π).op).hom.hom := by
    -- Yoneda acts by postcomposition with the underlying morphism.
    simp only [χ, NatTrans.comp_app, Functor.whiskerLeft_app, GrpCat.comp_apply]
    rfl
  have hχ : ∀ ⦃T : Over X⦄ (b : (yonedaGrp.obj (hopfSpecOver B (f ≫ s))).obj (op T)),
      ((Over.mapPullbackAdj s).compYonedaGrpIso.hom.app _).app (op ((Over.map f).obj T))
          ((hopfSpecOverMap π f rfl).app (op T) b) =
        (yonedaGrp.obj ((hopfSpec (.of R)).obj (op (.of R A)))).map
          ((Over.mapCompOfHom (Over.homMk f rfl : Over.mk (f ≫ s) ⟶ Over.mk s)).inv.app T).op
          (χ.app (op T) b) := by
    intro T b
    rw [χ_apply]
    -- The presheaf of points acts by precomposition with the slice comparison.
    exact Over.compYonedaGrpIso_hom_app_app_pullbackYonedaGrpMap_apply
      ((hopfSpec (.of R)).map (CommHopfAlgCat.ofHom π).op) f rfl (T := T) b
  have equivariance := ((Representation.pullbackCompIso (F := qcohPseudofunctor.{u}) s
    ((Over.mapPullbackAdj s).compYonedaGrpIso.hom.app _) f (hopfSpecOverMap π f rfl) rfl χ
    hχ).inv.app ((qcohRepresentation R A).obj V)).comm q g
  have underlying :=
    Representation.pullbackCompIso_inv_app_hom (F := qcohPseudofunctor.{u}) s
      ((Over.mapPullbackAdj s).compYonedaGrpIso.hom.app _) f (hopfSpecOverMap π f rfl) rfl χ
      hχ ((qcohRepresentation R A).obj V)
  rw [underlying] at equivariance
  have act : (((Representation.pullback (f ≫ s) χ).obj ((qcohRepresentation R A).obj V)).action
      q g).hom = (((corestrict π.toCoalgHom ⋙ qcohRepresentationOver B (f ≫ s)).obj V).action
        q g).hom := by
    rw [Representation.pullback_obj_action_hom, χ_apply]
    -- The target representation `qcohRepresentationOver` is the pullback along `f ≫ s`.
    exact (congrArg _
      (qcohRepresentation_obj_corestrict_action_hom π V (q ≫ f ≫ s) _).symm).trans
        (Representation.pullback_obj_action_hom (f ≫ s)
          ((Over.mapPullbackAdj (f ≫ s)).compYonedaGrpIso.hom.app _)
          ((qcohRepresentation R B).obj ((corestrict π.toCoalgHom).obj V)) q g).symm
  exact equivariance.trans (congrArg _ act)

/-- The components of `qcohRepresentationOverCorestrictIso`. -/
private def qcohRepresentationOverCorestrictIsoApp (π : A →ₐc[R] B) (f : X ⟶ S) (w : f ≫ s = x)
    (V : ComoduleCat.{u, u, u} R A) :
    (qcohRepresentationOver A s ⋙ Representation.pullback f (hopfSpecOverMap π f w)).obj V ≅
      (corestrict π.toCoalgHom ⋙ qcohRepresentationOver B x).obj V :=
  Representation.isoMk (underlyingIso π f w V) (action_hom_comp_map_underlyingIso_hom π f w V)

/-- Forgetting equivariance gives the inverse compositor. -/
private theorem qcohRepresentationOverCorestrictIsoApp_hom_hom (π : A →ₐc[R] B) (f : X ⟶ S)
    (w : f ≫ s = x) (V : ComoduleCat.{u, u, u} R A) :
    (qcohRepresentationOverCorestrictIsoApp π f w V).hom.hom =
      (qcohPseudofunctor.compIso s.op f.op x.op (by rw [← op_comp, w])
        ((qcohRepresentation R A).obj V).obj).inv :=
  (Representation.isoMk_hom_hom (F := qcohPseudofunctor.{u}) (underlyingIso π f w V)
    (action_hom_comp_map_underlyingIso_hom π f w V)).trans (underlyingIso_hom π f w V)

/-- **Restriction of representations along `Spec π`.** For `f ≫ s = x` and `π : A ⟶ B`, the
representation of `Spec B` over `X` obtained from the representation `s^* V~` of `Spec A` over `S`
is the one given by the corestricted comodule, naturally in `V`. The isomorphism of modules is
`f^* s^* V~ ≅ x^* V~`. -/
def qcohRepresentationOverCorestrictIso (π : A →ₐc[R] B) (f : X ⟶ S) (w : f ≫ s = x) :
    qcohRepresentationOver A s ⋙ Representation.pullback f
        (Over.pullbackYonedaGrpMap ((hopfSpec (.of R)).map (CommHopfAlgCat.ofHom π).op) f w) ≅
      corestrict π.toCoalgHom ⋙ qcohRepresentationOver B x :=
  NatIso.ofComponents (qcohRepresentationOverCorestrictIsoApp π f w)
    fun {V W} a ↦ Representation.hom_ext <|
      (congrArg₂ (· ≫ ·)
        ((Representation.pullback_map_hom f (hopfSpecOverMap π f w) _).trans
          (congrArg (qcohPseudofunctor.map f.op.toLoc).toFunctor.map
            (qcohRepresentationOver_map_hom A s a)))
        (qcohRepresentationOverCorestrictIsoApp_hom_hom π f w W)).trans <|
      (qcohPseudofunctor.compIso_inv_naturality s.op f.op x.op (by rw [← op_comp, w])
        ((tildeEquiv (R := .of R)).functor.map (ModuleCat.ofHom a.toLinearMap))).trans
          (congrArg₂ (· ≫ ·) (qcohRepresentationOverCorestrictIsoApp_hom_hom π f w V).symm
            ((qcohRepresentationOver_map_hom B x ((corestrict π.toCoalgHom).map a)).trans
              (congrArg (qcohPseudofunctor.map x.op.toLoc).toFunctor.map
                (congrArg (fun u ↦ (tildeEquiv (R := .of R)).functor.map (ModuleCat.ofHom u))
                  (corestrict_map_toLinearMap π.toCoalgHom a)))).symm)

/-- The underlying isomorphism of modules is the composition isomorphism `f^* s^* V~ ≅ x^* V~`. -/
@[simp]
theorem qcohRepresentationOverCorestrictIso_hom_app_hom (π : A →ₐc[R] B) (f : X ⟶ S) (w : f ≫ s = x)
    (V : ComoduleCat.{u, u, u} R A) :
    ((qcohRepresentationOverCorestrictIso π f w).hom.app V).hom =
      (qcohPseudofunctor.compIso s.op f.op x.op (by rw [← op_comp, w])
        ((qcohRepresentation R A).obj V).obj).inv :=
  qcohRepresentationOverCorestrictIsoApp_hom_hom π f w V

/-- The inverse of the corestriction comparison has underlying map `x^* V~ ⟶ f^* s^* V~`. -/
@[simp]
theorem qcohRepresentationOverCorestrictIso_inv_app_hom (π : A →ₐc[R] B) (f : X ⟶ S) (w : f ≫ s = x)
    (V : ComoduleCat.{u, u, u} R A) :
    ((qcohRepresentationOverCorestrictIso π f w).inv.app V).hom =
      (qcohPseudofunctor.compIso s.op f.op x.op (by rw [← op_comp, w])
        ((qcohRepresentation R A).obj V).obj).hom :=
  (Representation.isoMk_inv_hom (F := qcohPseudofunctor.{u}) (underlyingIso π f w V)
    (action_hom_comp_map_underlyingIso_hom π f w V)).trans (underlyingIso_inv π f w V)

end BialgHom
