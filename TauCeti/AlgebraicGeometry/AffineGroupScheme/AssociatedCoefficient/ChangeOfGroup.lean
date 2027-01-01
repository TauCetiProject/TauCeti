/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.AssociatedCoefficient.Basic
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Tilde.Corestrict
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsor.AssociatedModule.ChangeOfGroup

/-!
# Change of group for the module associated with a comodule

Let `π : A ⟶ B` be a homomorphism of commutative Hopf algebras over `R`, and let `f : X ⟶ S` be a
morphism of schemes over `Spec R`. Let `P` be a torsor over `S` under `G = S ×_{Spec R} Spec A` and
`Q` a torsor over `X` under `H = X ×_{Spec R} Spec B`. Let `t : Q ⟶ P` over `f` be equivariant along
the map on points induced by `Spec π`. For a comodule `V` over `A`, the pullback `f^* (P ×^G V)`
is `Q ×^H V`, where `H` acts on
`V` through `G`, naturally in `V`. On `Q`, composing the comparison with the frame
of `Q` gives the frame of `P` pulled back along `t`, followed by the pullback of the compositor
`f^* s^* V~ ≅ x^* V~` for the structure maps `s` and `x`. This determines the comparison.

The torsor topologies `J` for `P` and `K` for `Q` satisfy `J ≤ Scheme.fpqcTopology` and
`K ≤ Scheme.fpqcTopology`. For `f = 𝟙 S` this is change of group. For base change take `π = id`,
the induced canonical map on points, `Q = X ×_S P` with the pulled-back action and `t` the
projection `X ×_S P ⟶ P`.

## Main definitions

* `TauCeti.GroupScheme.associatedCoefficientChangeOfGroupIso`: the isomorphism, naturally in `V`.

## Main results

* `TauCeti.GroupScheme.map_associatedCoefficientChangeOfGroupIso_hom_app_comp`: the
  characterization on `Q`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups I*, MPIM preprint 1985/9, 5.16(1), for the
  torsors `G ⟶ G/H` and `G' ⟶ G'/H'` and a homomorphism `G' ⟶ G` that maps `H'` to `H`.
-/

public section

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry Pseudofunctor
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open Pseudofunctor.LocallyDiscreteOpToCat
open scoped MonObj

namespace TauCeti

variable {R : Type u} [CommRing R] {A B : Type u} [CommRing A] [HopfAlgebra R A] [CommRing B]
  [HopfAlgebra R B] {S X : Scheme.{u}} {s : S ⟶ Spec (.of R)} {x : X ⟶ Spec (.of R)}

namespace GroupScheme

variable {J K : GrothendieckTopology Scheme.{u}} {P : Over S} {Q : Over X}
  [ModObj (hopfSpecOver A s).X P] [ModObj (hopfSpecOver B x).X Q]
  (h : (J.over S).IsTorsor (hopfSpecOver A s) P) (hJ : J ≤ Scheme.fpqcTopology)
  (h' : (K.over X).IsTorsor (hopfSpecOver B x) Q) (hK : K ≤ Scheme.fpqcTopology)
  {π : A →ₐc[R] B} {f : X ⟶ S} {w : f ≫ s = x}
  {t : (Over.map f).obj Q ⟶ P}
  (ht : Over.IsEquivariantAlong
    (G := (hopfSpecOver A s).toMon) (H := (hopfSpecOver B x).toMon)
    (Functor.whiskerRight (G := yonedaGrp.obj (hopfSpecOver B x))
      (H := (Over.map f).op ⋙ yonedaGrp.obj (hopfSpecOver A s))
      (Over.pullbackYonedaGrpMap ((hopfSpec (.of R)).map (CommHopfAlgCat.ofHom π).op) f w)
      (forget₂ GrpCat MonCat)) t)

/-- **Change of group for comodules**, `f^* (P ×^G V) ≅ Q ×^H V`. Here `P` is a torsor under
`G = S ×_{Spec R} Spec A` over `S` and `Q` a torsor under `H = X ×_{Spec R} Spec B` over `X`.
The morphism `Q ⟶ P` over `f : X ⟶ S` is equivariant along the map on points induced by `Spec π`,
where `f` is over `Spec R` and `π : A ⟶ B` is a Hopf algebra map. The group `H` acts through `G`.
The torsor topologies `J` for `P` and `K` for `Q` satisfy `J ≤ Scheme.fpqcTopology` and
`K ≤ Scheme.fpqcTopology`. -/
def associatedCoefficientChangeOfGroupIso :
    associatedCoefficient h hJ ⋙ (qcohPseudofunctor.map f.op.toLoc).toFunctor ≅
      ComoduleCat.corestrict π.toCoalgHom ⋙ associatedCoefficient h' hK :=
  Functor.isoWhiskerLeft (ComoduleCat.qcohRepresentationOver A s)
      (associatedModuleChangeOfGroupIso h hJ h' hK ht) ≪≫
    Functor.isoWhiskerRight (π.qcohRepresentationOverCorestrictIso f w)
      (associatedModule h' hK)

-- Keep the comparison intact for the frame formula and for cancellation with its inverse.
/-- Change of group for comodules is change of group for representations, followed by the
identification of the restricted representation with that of the corestricted comodule. -/
theorem associatedCoefficientChangeOfGroupIso_hom_app (V : ComoduleCat.{u, u, u} R A) :
    (associatedCoefficientChangeOfGroupIso h hJ h' hK ht).hom.app V =
      (associatedModuleChangeOfGroupIso h hJ h' hK ht).hom.app
          ((ComoduleCat.qcohRepresentationOver A s).obj V) ≫
        (associatedModule h' hK).map
          ((π.qcohRepresentationOverCorestrictIso f w).hom.app V) := by
  -- The codomain is written both as quasi-coherent sheaves and as a pseudofunctor value.
  erw [associatedCoefficientChangeOfGroupIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  rfl

/-- The inverse component first undoes the comparison with corestriction, then undoes the
change of group for representations. -/
theorem associatedCoefficientChangeOfGroupIso_inv_app (V : ComoduleCat.{u, u, u} R A) :
    (associatedCoefficientChangeOfGroupIso h hJ h' hK ht).inv.app V =
      (associatedModule h' hK).map
          ((π.qcohRepresentationOverCorestrictIso f w).inv.app V) ≫
        (associatedModuleChangeOfGroupIso h hJ h' hK ht).inv.app
          ((ComoduleCat.qcohRepresentationOver A s).obj V) := by
  -- The codomain is written both as quasi-coherent sheaves and as a pseudofunctor value.
  erw [associatedCoefficientChangeOfGroupIso, Iso.trans_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  rfl

/-- On `Q`, composing the pullback of `associatedCoefficientChangeOfGroupIso` with the frame
`associatedCoefficientPullbackIso` of `Q` gives the frame of `P` pulled back along `t : Q ⟶ P`,
followed by the pullback of the compositor `f^* s^* V~ ≅ x^* V~`. -/
@[reassoc (attr := simp↓)]
theorem map_associatedCoefficientChangeOfGroupIso_hom_app_comp (V : ComoduleCat.{u, u, u} R A) :
    (qcohPseudofunctor.map Q.hom.op.toLoc).toFunctor.map
          ((associatedCoefficientChangeOfGroupIso h hJ h' hK ht).hom.app V) ≫
        (associatedCoefficientPullbackIso h' hK).hom.app
          ((ComoduleCat.corestrict π.toCoalgHom).obj V) =
      pullHomMapObj f (N := ((ComoduleCat.qcohRepresentationOver A s).obj V).obj)
          ((associatedCoefficientPullbackIso h hJ).hom.app V)
          t.left Q.hom Q.hom (Over.w t) (Over.w t) ≫
        (qcohPseudofunctor.map Q.hom.op.toLoc).toFunctor.map
          (qcohPseudofunctor.compIso s.op f.op x.op (by rw [← op_comp, w])
            ((ComoduleCat.qcohRepresentation R A).obj V).obj).inv := by
  have naturality := (associatedModulePullbackIso h' hK).hom.naturality
    ((π.qcohRepresentationOverCorestrictIso f w).hom.app V)
  have comparison := map_associatedModuleChangeOfGroupIso_hom_app_comp h hJ h' hK ht
    ((ComoduleCat.qcohRepresentationOver A s).obj V)
  have projection := congrArg (fun k ↦ (qcohPseudofunctor.map Q.hom.op.toLoc).toFunctor.map k)
    (π.qcohRepresentationOverCorestrictIso_hom_app_hom f w V)
  -- Rewriting fails since `QuasicoherentSheaf S` and the value of `qcohPseudofunctor` at `S`,
  -- equal by definition, both occur in the types.
  have frame := (congrArg (_ ≫ ·) naturality).trans <|
    (Category.assoc _ _ _).symm.trans <| congrArg₂ (· ≫ ·) comparison projection
  rw [associatedCoefficientChangeOfGroupIso_hom_app, associatedCoefficientPullbackIso_hom_app,
    associatedCoefficientPullbackIso_hom_app]
  exact (Functor.map_comp_assoc _ _ _ _).trans frame

/-- On `Q`, compose the pulled-back inverse comparison with the frame of `P` pulled back along
`t` and then with the pullback of the compositor `f^* s^* V~ ≅ x^* V~`. This gives the frame
of `Q`. -/
@[reassoc (attr := simp↓)]
theorem map_associatedCoefficientChangeOfGroupIso_inv_app_comp (V : ComoduleCat.{u, u, u} R A) :
    (qcohPseudofunctor.map Q.hom.op.toLoc).toFunctor.map
          ((associatedCoefficientChangeOfGroupIso h hJ h' hK ht).inv.app V) ≫
      pullHomMapObj f (N := ((ComoduleCat.qcohRepresentationOver A s).obj V).obj)
          ((associatedCoefficientPullbackIso h hJ).hom.app V)
          t.left Q.hom Q.hom (Over.w t) (Over.w t) ≫
        (qcohPseudofunctor.map Q.hom.op.toLoc).toFunctor.map
          (qcohPseudofunctor.compIso s.op f.op x.op (by rw [← op_comp, w])
            ((ComoduleCat.qcohRepresentation R A).obj V).obj).inv =
        (associatedCoefficientPullbackIso h' hK).hom.app
          ((ComoduleCat.corestrict π.toCoalgHom).obj V) := by
  rw [← map_associatedCoefficientChangeOfGroupIso_hom_app_comp h hJ h' hK ht]
  exact ((associatedCoefficientChangeOfGroupIso h hJ h' hK ht).app V).inv_hom_id_map_assoc
    (qcohPseudofunctor.map Q.hom.op.toLoc).toFunctor _

end GroupScheme

end TauCeti
