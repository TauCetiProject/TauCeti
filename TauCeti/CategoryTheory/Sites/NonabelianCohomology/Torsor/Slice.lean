/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Equivalence
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.PseudofunctorMap
public import TauCeti.CategoryTheory.Sites.Over.Iterated

/-!
# Torsor stacks on slice sites and functoriality in the target torsor

Let `G` be a sheaf of groups on a site `(C, J)` and `U : C`. The restriction
`(torsorPseudofunctor G).over U` of the stack of `G`-torsors to the slice site `(Over U, J.over U)`
has over `X : Over U` the torsors under `G.over X.left`, while `torsorPseudofunctor (G.over U)` has
over `X` the torsors under `(G.over U).over X`. Restricting along the iterated slice functor
`X.iteratedSliceForward : Over X ⥤ Over X.left` gives a strong transformation
`torsorPseudofunctorOverHom G U` between them whose components are equivalences
(`isEquivalence_torsorPseudofunctorOverHom_app`), hence a bicategorical equivalence
`torsorPseudofunctorOverEquivalence G U`.

This comparison commutes with extension of structure group along `φ : B ⟶ D`
(`torsorPseudofunctorOverHomMapIso`) and with the sections given by a global torsor `P`
(`torsorPseudofunctorOverHomCompToTorsorPseudofunctor`). In addition, an isomorphism of torsors
`e : P ≅ P'` induces an invertible modification `Torsor.toTorsorPseudofunctorMapIso e` between
their sections.
-/

public noncomputable section

universe w v u

namespace CategoryTheory.Sheaf

open Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section MapIso

variable {G : Sheaf J GrpCat.{w}} {P P' : Torsor G}

/-- An isomorphism of `G`-torsors induces an invertible modification between the corresponding
sections of the stack of torsors, obtained by restricting the isomorphism to each slice site. -/
def Torsor.toTorsorPseudofunctorMapIso (e : P ≅ P') :
    Iso (C := (TauCeti.Stack.terminal.{max u v (w + 1), max u v w} (C := C) ⟶
        torsorPseudofunctor G))
      P.toTorsorPseudofunctor P'.toTorsorPseudofunctor :=
  Pseudofunctor.StrongTrans.isoMk
    (fun U ↦ Cat.Hom.isoMk (NatIso.ofComponents
      (fun _ ↦
        { hom := Torsor.restrictMap (J.over U.as.unop) (Over.forget U.as.unop) e.hom
          inv := Torsor.restrictMap (J.over U.as.unop) (Over.forget U.as.unop) e.inv
          hom_inv_id := (Torsor.restrictMap_comp _ _ e.hom e.inv).symm.trans
            ((congrArg (Torsor.restrictMap _ _) e.hom_inv_id).trans (Torsor.restrictMap_id _ _ _))
          inv_hom_id := (Torsor.restrictMap_comp _ _ e.inv e.hom).symm.trans
            ((congrArg (Torsor.restrictMap _ _) e.inv_hom_id).trans
              (Torsor.restrictMap_id _ _ _)) })
      (fun _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm)))
    (fun {U V} f ↦ by
      ext x
      rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
        Torsor.toTorsorPseudofunctor_naturality_hom_toNatTrans_app,
        Torsor.toTorsorPseudofunctor_naturality_hom_toNatTrans_app]
      -- The left whiskering and right whiskering act by `𝟙` and `overMapPullback f.as.unop`.
      change Torsor.restrictMap (J.over V.as.unop) (Over.forget V.as.unop) e.hom ≫ 𝟙 _ =
        𝟙 _ ≫ (Torsor.overMapPullback f.as.unop).map
          (Torsor.restrictMap (J.over U.as.unop) (Over.forget U.as.unop) e.hom)
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      apply Torsor.hom_ext
      apply ObjectProperty.hom_ext
      ext T p
      exact (Torsor.restrictMap_hom_hom_app (J.over V.as.unop)
          (Over.forget V.as.unop) e.hom T p).trans
        ((Torsor.restrictMap_hom_hom_app (J.over U.as.unop) (Over.forget U.as.unop) e.hom
          ((Over.map f.as.unop).op.obj T) p).symm.trans
          (Torsor.overMapPullback_map_hom_hom_app f.as.unop
            (Torsor.restrictMap (J.over U.as.unop) (Over.forget U.as.unop) e.hom) T p).symm))

/-- The forward component of `toTorsorPseudofunctorMapIso e` is the restriction of `e.hom`. -/
@[simp]
lemma Torsor.toTorsorPseudofunctorMapIso_hom_as_app_toNatTrans_app (e : P ≅ P')
    (U : LocallyDiscrete Cᵒᵖ)
    (x : TauCeti.Stack.terminal.{max u v (w + 1), max u v w}.obj U) :
    ((Torsor.toTorsorPseudofunctorMapIso e).hom.as.app U).toNatTrans.app x =
      Torsor.restrictMap (J.over U.as.unop) (Over.forget U.as.unop) e.hom :=
  (rfl)

/-- The inverse component of `toTorsorPseudofunctorMapIso e` is the restriction of `e.inv`. -/
@[simp]
lemma Torsor.toTorsorPseudofunctorMapIso_inv_as_app_toNatTrans_app (e : P ≅ P')
    (U : LocallyDiscrete Cᵒᵖ)
    (x : TauCeti.Stack.terminal.{max u v (w + 1), max u v w}.obj U) :
    ((Torsor.toTorsorPseudofunctorMapIso e).inv.as.app U).toNatTrans.app x =
      Torsor.restrictMap (J.over U.as.unop) (Over.forget U.as.unop) e.inv :=
  (rfl)

end MapIso

section Over

variable (G : Sheaf J GrpCat.{w}) (U : C)

/-- The component functor of `torsorPseudofunctorOverHom G U` at `X : Over U`. -/
@[expose] def torsorPseudofunctorOverHomObj (X : Over U) :
    Torsor (G.over X.left) ⥤ Torsor ((G.over U).over X) :=
  Torsor.restrictFunctor ((J.over U).over X) X.iteratedSliceForward (G.over X.left)

/-- The unit law for `torsorPseudofunctorOverHom`: restricting along `X.iteratedSliceForward`
commutes with `Torsor.overMapPullbackId`. -/
lemma iteratedSliceForward_mapId (X : Over U) (Q : Torsor (G.over X.left)) :
    (Torsor.overMapPullbackId (G.over U) X).hom.app
        (Q.restrict ((J.over U).over X) X.iteratedSliceForward) =
      Torsor.restrictMap ((J.over U).over X) X.iteratedSliceForward
        ((Torsor.overMapPullbackId G X.left).hom.app Q) := by
  apply Torsor.hom_ext
  apply ObjectProperty.hom_ext
  ext T p
  exact (Torsor.overMapPullbackId_hom_app_hom_hom_app (G := G.over U) X
    (Q.restrict ((J.over U).over X) X.iteratedSliceForward) T p).trans
    ((Torsor.overMapPullbackId_hom_app_hom_hom_app (G := G) X.left Q
      (X.iteratedSliceForward.op.obj T) p).symm.trans
      (Torsor.restrictMap_hom_hom_app ((J.over U).over X) X.iteratedSliceForward
        ((Torsor.overMapPullbackId G X.left).hom.app Q) T p).symm)

/-- The composition law for `torsorPseudofunctorOverHom`: restricting along
`Z.iteratedSliceForward` commutes with `Torsor.overMapPullbackCompSymm`. -/
lemma iteratedSliceForward_mapComp {X Y Z : Over U} (f : Y ⟶ X) (g : Z ⟶ Y)
    (Q : Torsor (G.over X.left)) :
    (Torsor.overMapPullbackCompSymm (G.over U) f g (g ≫ f) rfl).hom.app
        (Q.restrict ((J.over U).over X) X.iteratedSliceForward) =
      Torsor.restrictMap ((J.over U).over Z) Z.iteratedSliceForward
        ((Torsor.overMapPullbackCompSymm G f.left g.left (g ≫ f).left rfl).hom.app Q) := by
  apply Torsor.hom_ext
  apply ObjectProperty.hom_ext
  ext T p
  exact (Torsor.overMapPullbackCompSymm_hom_app_hom_hom_app (G := G.over U) f g (g ≫ f) rfl
    (Q.restrict ((J.over U).over X) X.iteratedSliceForward) T p).trans
    ((Torsor.overMapPullbackCompSymm_hom_app_hom_hom_app (G := G) f.left g.left (g ≫ f).left rfl
      Q (Z.iteratedSliceForward.op.obj T) p).symm.trans
      (Torsor.restrictMap_hom_hom_app ((J.over U).over Z) Z.iteratedSliceForward
        ((Torsor.overMapPullbackCompSymm G f.left g.left (g ≫ f).left rfl).hom.app Q) T p).symm)

/-- **The comparison from the restriction of the stack of torsors to the stack of torsors on a
slice site.** Over `X : Over U`, it sends a torsor under `G.over X.left` to its restriction along
the iterated slice functor `X.iteratedSliceForward : Over X ⥤ Over X.left`. Because
`X.iteratedSliceForward` is strictly natural in `X`, its naturality isomorphisms are
identities. -/
-- Exposed so that the component functors and naturality isomorphisms reduce definitionally
-- to `torsorPseudofunctorOverHomObj` and `Iso.refl` in downstream compatibility squares.
@[expose] def torsorPseudofunctorOverHom :
    Pseudofunctor.StrongTrans ((torsorPseudofunctor G).over U) (torsorPseudofunctor (G.over U)) :=
  Pseudofunctor.StrongTrans.ofComponents
    (F := (torsorPseudofunctor G).over U) (H := torsorPseudofunctor (G.over U))
    (fun X ↦ torsorPseudofunctorOverHomObj G U X.as.unop)
    (fun {X Y} p ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {Q Q'} f ↦ by
      -- Both composites restrict `f` along the same underlying morphism in `C`; the components
      -- are identities, so `Category.comp_id` and `Category.id_comp` are applied directly because
      -- the fibre of `(torsorPseudofunctor G).over U` agrees with `Torsor (G.over X.left)` only
      -- up to unfolding `Pseudofunctor.comp`.
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      apply Torsor.hom_ext
      apply ObjectProperty.hom_ext
      ext T q
      refine (Torsor.restrictMap_hom_hom_app ((J.over U).over Y.as.unop)
        Y.as.unop.iteratedSliceForward ((Torsor.overMapPullback p.as.unop.left).map f) T q).trans ?_
      refine (Torsor.overMapPullback_map_hom_hom_app (G := G) p.as.unop.left f
        (Y.as.unop.iteratedSliceForward.op.obj T) q).trans ?_
      refine Eq.symm ?_
      refine (Torsor.overMapPullback_map_hom_hom_app (G := G.over U) p.as.unop
        (Torsor.restrictMap ((J.over U).over X.as.unop) (K := J.over X.as.unop.left)
          X.as.unop.iteratedSliceForward f) T q).trans ?_
      exact Torsor.restrictMap_hom_hom_app ((J.over U).over X.as.unop) (K := J.over X.as.unop.left)
        X.as.unop.iteratedSliceForward f ((Over.map p.as.unop).op.obj T) q))
    (fun X Q ↦ (Category.id_comp _).trans (iteratedSliceForward_mapId G U X.as.unop Q))
    (fun f g Q ↦ by
      refine (Category.id_comp _).trans
        ((iteratedSliceForward_mapComp G U f.as.unop g.as.unop Q).trans ?_)
      -- The naturality isomorphisms are identities, whose functor images are identities.
      exact (Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) ((Category.id_comp _).symm.trans
          (congrArg (𝟙 _ ≫ ·)
            (((torsorPseudofunctor (G.over U)).map g).toFunctor.map_id
              ((((torsorPseudofunctor G).over U).map f).toFunctor ⋙
                torsorPseudofunctorOverHomObj G U _ |>.obj Q)).symm))))

/-- The component of `torsorPseudofunctorOverHom G U` over `X` is restriction along
`X.iteratedSliceForward`. -/
lemma torsorPseudofunctorOverHom_app_toFunctor (X : LocallyDiscrete (Over U)ᵒᵖ) :
    ((torsorPseudofunctorOverHom G U).app X).toFunctor =
      torsorPseudofunctorOverHomObj G U X.as.unop :=
  (rfl)

/-- On objects, the component of `torsorPseudofunctorOverHom G U` over `X` restricts a torsor along
`X.iteratedSliceForward`. -/
@[simp]
lemma torsorPseudofunctorOverHom_app_obj (X : LocallyDiscrete (Over U)ᵒᵖ)
    (Q : Torsor (G.over X.as.unop.left)) :
    ((torsorPseudofunctorOverHom G U).app X).toFunctor.obj Q =
      Q.restrict ((J.over U).over X.as.unop) X.as.unop.iteratedSliceForward :=
  (rfl)

/-- On morphisms, the component of `torsorPseudofunctorOverHom G U` over `X` restricts a morphism of
torsors along `X.iteratedSliceForward`. -/
@[simp]
lemma torsorPseudofunctorOverHom_app_map (X : LocallyDiscrete (Over U)ᵒᵖ)
    {Q Q' : Torsor (G.over X.as.unop.left)} (f : Q ⟶ Q') :
    ((torsorPseudofunctorOverHom G U).app X).toFunctor.map f =
      Torsor.restrictMap ((J.over U).over X.as.unop) X.as.unop.iteratedSliceForward f :=
  (rfl)

/-- The naturality isomorphisms of `torsorPseudofunctorOverHom G U` are identities. -/
@[simp]
lemma torsorPseudofunctorOverHom_naturality_hom_toNatTrans_app {X Y : LocallyDiscrete (Over U)ᵒᵖ}
    (f : X ⟶ Y) (Q : Torsor (G.over X.as.unop.left)) :
    ((torsorPseudofunctorOverHom G U).naturality f).hom.toNatTrans.app Q =
      𝟙 ((Torsor.overMapPullback (G := G.over U) f.as.unop).obj
        (Q.restrict ((J.over U).over X.as.unop) X.as.unop.iteratedSliceForward)) :=
  (rfl)

/-- The inverse naturality isomorphisms of `torsorPseudofunctorOverHom G U` are identities. -/
@[simp]
lemma torsorPseudofunctorOverHom_naturality_inv_toNatTrans_app {X Y : LocallyDiscrete (Over U)ᵒᵖ}
    (f : X ⟶ Y) (Q : Torsor (G.over X.as.unop.left)) :
    ((torsorPseudofunctorOverHom G U).naturality f).inv.toNatTrans.app Q =
      𝟙 ((Torsor.overMapPullback (G := G.over U) f.as.unop).obj
        (Q.restrict ((J.over U).over X.as.unop) X.as.unop.iteratedSliceForward)) :=
  (rfl)

/-- Every component of `torsorPseudofunctorOverHom G U` is an equivalence of categories, since
`X.iteratedSliceEquiv` is an equivalence of sites. -/
instance isEquivalence_torsorPseudofunctorOverHom_app (X : LocallyDiscrete (Over U)ᵒᵖ) :
    ((torsorPseudofunctorOverHom G U).app X).toFunctor.IsEquivalence :=
  Torsor.isEquivalence_restrictFunctor (J := (J.over U).over X.as.unop)
    (K := J.over X.as.unop.left) (e := X.as.unop.iteratedSliceEquiv) (H := G.over X.as.unop.left)

/-- The restriction of the stack of `G`-torsors to the slice site over `U` is equivalent to the
stack of `G.over U`-torsors. -/
def torsorPseudofunctorOverEquivalence :
    Bicategory.Equivalence ((torsorPseudofunctor G).over U) (torsorPseudofunctor (G.over U)) :=
  (torsorPseudofunctorOverHom G U).equivalenceOfIsEquivalence

/-- The forward transformation of `torsorPseudofunctorOverEquivalence` is
`torsorPseudofunctorOverHom`. -/
@[simp]
lemma torsorPseudofunctorOverEquivalence_hom :
    (torsorPseudofunctorOverEquivalence G U).hom = torsorPseudofunctorOverHom G U :=
  (rfl)

section Compatibility

variable [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
  [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]

/-- The component of `torsorPseudofunctorOverHomMapIso` at `X : Over U` and a torsor `Q`:
extension of structure group commutes with restriction along `X.iteratedSliceForward`. -/
private def mapRestrictIteratedSliceIso {B D : Sheaf J GrpCat.{w}} (φ : B ⟶ D) (X : Over U)
    (Q : Torsor (B.over X.left)) :
    (Q.restrict ((J.over U).over X) X.iteratedSliceForward).map
        (((J.over U).overPullback GrpCat.{w} X).map ((J.overPullback GrpCat.{w} U).map φ)) ≅
      (Q.map ((J.overPullback GrpCat.{w} X.left).map φ)).restrict
        ((J.over U).over X) X.iteratedSliceForward :=
  Q.mapRestrictCanonicalIso (K := (J.over U).over X) (J := J.over X.left)
    X.iteratedSliceForward ((J.overPullback GrpCat.{w} X.left).map φ)

/-- The naturality square of `mapRestrictIteratedSliceIso` along a morphism `p : Y ⟶ X` in
`Over U`. -/
private lemma mapRestrictIteratedSliceIso_naturality {B D : Sheaf J GrpCat.{w}} (φ : B ⟶ D)
    {X Y : Over U} (p : Y ⟶ X) (Q : Torsor (B.over X.left)) :
    (mapRestrictIteratedSliceIso U φ Y ((Torsor.overMapPullback p.left).obj Q)).hom ≫
        Torsor.restrictMap ((J.over U).over Y) Y.iteratedSliceForward
          (Q.mapRestrictCanonicalIso (K := J.over Y.left) (J := J.over X.left)
            (Over.map p.left) ((J.overPullback GrpCat.{w} X.left).map φ)).hom =
      ((Q.restrict ((J.over U).over X) X.iteratedSliceForward).mapRestrictCanonicalIso
          (K := (J.over U).over Y) (J := (J.over U).over X) (Over.map p)
          (((J.over U).overPullback GrpCat.{w} X).map ((J.overPullback GrpCat.{w} U).map φ))).hom ≫
        (Torsor.overMapPullback p).map (mapRestrictIteratedSliceIso U φ X Q).hom := by
  apply Torsor.map_hom_ext
  let uY := Y.iteratedSliceForward
  let uX := X.iteratedSliceForward
  let pO := Over.map p
  let pL := Over.map p.left
  let φX := (J.overPullback GrpCat.{w} X.left).map φ
  let φY := (J.overPullback GrpCat.{w} Y.left).map φ
  let φXO := ((J.over U).overPullback GrpCat.{w} X).map ((J.overPullback GrpCat.{w} U).map φ)
  let FY := uY.sheafPushforwardContinuous (Type w) ((J.over U).over Y) (J.over Y.left)
  let FpO := pO.sheafPushforwardContinuous (Type w) ((J.over U).over Y) ((J.over U).over X)
  let FpL := pL.sheafPushforwardContinuous (Type w) (J.over Y.left) (J.over X.left)
  refine Eq.trans
    (b := FY.map (FpL.map (Q.toMap φX))) ?_ (Eq.symm ?_)
  · exact (Torsor.toMap_mapRestrictCanonicalIso_hom_assoc (K := (J.over U).over Y)
      (J := J.over Y.left) uY _ φY _).trans <|
      (congrArg (FY.map _ ≫ ·) (Torsor.restrictMap_hom _ uY _)).trans <|
      (FY.map_comp _ _).symm.trans <|
      congrArg FY.map (Torsor.toMap_mapRestrictCanonicalIso_hom (K := J.over Y.left)
        (J := J.over X.left) pL Q φX)
  · exact (Torsor.toMap_mapRestrictCanonicalIso_hom_assoc (K := (J.over U).over Y)
      (J := (J.over U).over X) pO _ φXO _).trans <|
      (congrArg (FpO.map _ ≫ ·) (Torsor.overMapPullback_map_hom p _)).trans <|
      (FpO.map_comp _ _).symm.trans <|
      congrArg FpO.map (Torsor.toMap_mapRestrictCanonicalIso_hom (K := (J.over U).over X)
        (J := J.over X.left) uX Q φX)

/-- The slice comparison `torsorPseudofunctorOverHom` commutes with extension of structure group
along `φ : B ⟶ D`, through the comparisons `Torsor.mapRestrictCanonicalIso` along the iterated
slice functors. -/
def torsorPseudofunctorOverHomMapIso {B D : Sheaf J GrpCat.{w}} (φ : B ⟶ D) :
    Iso (C := ((torsorPseudofunctor B).over U ⟶ torsorPseudofunctor (D.over U)))
      (torsorPseudofunctorOverHom B U ≫
        torsorPseudofunctorMap ((J.overPullback GrpCat.{w} U).map φ))
      (((Over.forget U).op.toPseudofunctor.whiskerLeft (torsorPseudofunctorMap φ)) ≫
        torsorPseudofunctorOverHom D U) :=
  Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ Cat.Hom.isoMk (NatIso.ofComponents
      (fun Q ↦ mapRestrictIteratedSliceIso U φ X.as.unop Q)
      (fun {Q Q'} f ↦ Torsor.mapRestrictCanonicalIso_hom_naturality
        (K := (J.over U).over X.as.unop) (J := J.over X.as.unop.left)
        X.as.unop.iteratedSliceForward Q ((J.overPullback GrpCat.{w} X.as.unop.left).map φ) f)))
    (fun {X Y} p ↦ by
      ext Q
      rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
        Pseudofunctor.StrongTrans.comp_naturality_hom_app,
        Pseudofunctor.StrongTrans.comp_naturality_hom_app]
      -- The naturality isomorphisms of `torsorPseudofunctorOverHom` are identities.
      refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_
      refine Eq.trans ?_ (congrArg (· ≫ _) ((congrArg (· ≫ _)
        ((Torsor.mapFunctor _).map_id _)).trans (Category.id_comp _))).symm
      rw [Cat.whiskerLeft_app, Cat.whiskerRight_app]
      -- Bridge the two `overMapPullbackCompMapFunctorIso` terms without unfolding
      -- semireducible `torsorPseudofunctor` definitions under implicit transparency.
      refine Eq.trans ?_ (Eq.trans (mapRestrictIteratedSliceIso_naturality U φ p.as.unop Q) ?_)
      · exact congrArg (_ ≫ ·) (congrArg _
          (Torsor.overMapPullbackCompMapFunctorIso_hom_app φ p.as.unop.left Q))
      · exact congrArg (· ≫ _)
          (Torsor.overMapPullbackCompMapFunctorIso_hom_app
            ((J.overPullback GrpCat.{w} U).map φ) p.as.unop
            (Q.restrict ((J.over U).over X.as.unop) (K := J.over X.as.unop.left)
              X.as.unop.iteratedSliceForward)).symm)

/-- The forward component of `torsorPseudofunctorOverHomMapIso` is `mapRestrictCanonicalIso`. -/
@[simp]
lemma torsorPseudofunctorOverHomMapIso_hom_as_app_toNatTrans_app {B D : Sheaf J GrpCat.{w}}
    (φ : B ⟶ D) (X : LocallyDiscrete (Over U)ᵒᵖ) (Q : Torsor (B.over X.as.unop.left)) :
    ((torsorPseudofunctorOverHomMapIso U φ).hom.as.app X).toNatTrans.app Q =
      (Q.mapRestrictCanonicalIso (K := (J.over U).over X.as.unop) (J := J.over X.as.unop.left)
        X.as.unop.iteratedSliceForward ((J.overPullback GrpCat.{w} X.as.unop.left).map φ)).hom :=
  (rfl)

/-- The inverse component of `torsorPseudofunctorOverHomMapIso` is the inverse of
`mapRestrictCanonicalIso`. -/
@[simp]
lemma torsorPseudofunctorOverHomMapIso_inv_as_app_toNatTrans_app {B D : Sheaf J GrpCat.{w}}
    (φ : B ⟶ D) (X : LocallyDiscrete (Over U)ᵒᵖ) (Q : Torsor (B.over X.as.unop.left)) :
    ((torsorPseudofunctorOverHomMapIso U φ).inv.as.app X).toNatTrans.app Q =
      (Q.mapRestrictCanonicalIso (K := (J.over U).over X.as.unop) (J := J.over X.as.unop.left)
        X.as.unop.iteratedSliceForward ((J.overPullback GrpCat.{w} X.as.unop.left).map φ)).inv :=
  (rfl)

end Compatibility

/-- The slice comparison `torsorPseudofunctorOverHom` sends the restriction of the section given by
a global torsor `P` to the section given by the restriction of `P` to the slice site over `U`,
through identity isomorphisms. -/
def torsorPseudofunctorOverHomCompToTorsorPseudofunctor (P : Torsor G) :
    Iso (C := ((TauCeti.Stack.terminal.{max u v (w + 1), max u v w} (C := C)).over U ⟶
        torsorPseudofunctor (G.over U)))
      (TauCeti.Stack.terminal.lift
          ((TauCeti.Stack.terminal.{max u v (w + 1), max u v w} (C := C)).over U) ≫
        (P.restrict (J.over U) (Over.forget U)).toTorsorPseudofunctor)
      (((Over.forget U).op.toPseudofunctor.whiskerLeft P.toTorsorPseudofunctor) ≫
        torsorPseudofunctorOverHom G U) :=
  Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ Cat.Hom.isoMk (NatIso.ofComponents
      (fun _ ↦ Iso.refl ((P.restrict (J.over U) (Over.forget U)).restrict
        ((J.over U).over X.as.unop) (Over.forget X.as.unop)))
      (fun {a b} f ↦ by
        -- Every object and morphism in the terminal stack is unique, so both images are
        -- identities.
        have hab : a = b := funext fun i ↦ i.elim
        subst hab
        have hf : f = 𝟙 a := funext fun i ↦ i.elim
        subst hf
        exact (congrArg (· ≫ _) (Functor.map_id _ _)).trans <|
          (Category.id_comp _).trans <|
          (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (Functor.map_id _ _).symm))))
    (fun {X Y} p ↦ by
      ext x
      rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
        Pseudofunctor.StrongTrans.comp_naturality_hom_app,
        Pseudofunctor.StrongTrans.comp_naturality_hom_app,
        Cat.whiskerLeft_app, Cat.whiskerRight_app]
      -- All naturality isomorphisms and component isomorphisms involved are identities.
      have hterm : ((TauCeti.Stack.terminal.lift
          ((TauCeti.Stack.terminal.{max u v (w + 1), max u v w} (C := C)).over U)).naturality
          p).hom.toNatTrans.app x = eqToHom (funext fun i ↦ i.elim) := funext fun i ↦ i.elim
      refine (Category.id_comp _).trans <| (Category.comp_id _).trans ?_
      refine ((congrArg
        (Torsor.restrictMap ((J.over U).over Y.as.unop) (K := J.over Y.as.unop.left)
          Y.as.unop.iteratedSliceForward)
        (Torsor.toTorsorPseudofunctor_naturality_hom_toNatTrans_app P _ x)).trans
        (Torsor.restrictMap_id ((J.over U).over Y.as.unop) Y.as.unop.iteratedSliceForward _)).trans
        ?_
      refine Eq.symm <| (congrArg (· ≫ _) ?_).trans <| (Category.id_comp _).trans ?_
      · exact (congrArg (· ≫ _) ((congrArg _ hterm).trans (eqToHom_map _ _))).trans <|
          (Category.id_comp _).trans
            (Torsor.toTorsorPseudofunctor_naturality_hom_toNatTrans_app _ p _)
      · exact (Torsor.overMapPullback (G := G.over U) p.as.unop).map_id _)

/-- The forward component of `torsorPseudofunctorOverHomCompToTorsorPseudofunctor` is the
identity. -/
@[simp]
lemma torsorPseudofunctorOverHomCompToTorsorPseudofunctor_hom_as_app_toNatTrans_app (P : Torsor G)
    (X : LocallyDiscrete (Over U)ᵒᵖ)
    (x : ((TauCeti.Stack.terminal.{max u v (w + 1), max u v w} (C := C)).over U).obj X) :
    ((torsorPseudofunctorOverHomCompToTorsorPseudofunctor G U P).hom.as.app X).toNatTrans.app x =
      𝟙 _ :=
  (rfl)

/-- The inverse component of `torsorPseudofunctorOverHomCompToTorsorPseudofunctor` is the
identity. -/
@[simp]
lemma torsorPseudofunctorOverHomCompToTorsorPseudofunctor_inv_as_app_toNatTrans_app (P : Torsor G)
    (X : LocallyDiscrete (Over U)ᵒᵖ)
    (x : ((TauCeti.Stack.terminal.{max u v (w + 1), max u v w} (C := C)).over U).obj X) :
    ((torsorPseudofunctorOverHomCompToTorsorPseudofunctor G U P).inv.as.app X).toNatTrans.app x =
      𝟙 _ :=
  (rfl)

end Over

end CategoryTheory.Sheaf
