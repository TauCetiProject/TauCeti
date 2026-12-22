/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Action.Quotient.Lift.Sheaf
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj

/-!
# The torsor of lifts along the projection to a quotient

Let a group object `G` act on `X` in a cartesian monoidal category with a subcanonical topology
`J`, let `π : X ⟶ [X/G]` be the projection to the quotient, and let `a` be an object of `[X/G]`
over `T`. `Lift/Sheaf.lean` shows that the lifts of `a` along `π` form a sheaf of sets
`liftSheaf J a` on the slice over `T`, and `Lift/Presheaf.lean` that the sections of `G` act on
it simply transitively and that it is locally nonempty. This file packages these facts as a
torsor (Tau Ceti's `Sheaf.Torsor`) under the restriction `G_T` of the sheaf of points of `G` to
the slice over `T`, together with the `G`-equivariant map from it to the restriction of the
sheaf of points of `X`, which sends a lift to its map to `X` (Stacks, Lemma 78.22.2 (04M9) for
the groupoid of the action). An isomorphism of objects of `[X/G]` over `T` induces a morphism of
these torsors compatible with the maps to `X`, functorially in the isomorphism.

This is the assignment underlying the description of the objects of a quotient stack as
torsors with an equivariant map to `X` (Stacks, Lemma 78.24.1 (044X)); that it is an
equivalence is not proved here.

## Main definitions and results

* `ModObj.actionQuotient.liftTorsor J a`: the sheaf of lifts of `a` as a `G_T`-torsor.
* `ModObj.actionQuotient.liftTorsorToPoints J a`: the map from the torsor of lifts to the sheaf
  of points of `X` on the slice, with `liftTorsorToPoints_smul` (it is `G`-equivariant).
* `ModObj.actionQuotient.liftTorsorMap J e`: the morphism of torsors of lifts induced by an
  isomorphism `e` of objects of `[X/G]`, with `liftTorsorMap_refl`, `liftTorsorMap_trans` and
  `liftTorsorMap_hom_comp_liftTorsorToPoints` (it commutes with the maps to `X`).

## References

* [Stacks Project, Lemma 78.22.2 (04M9)](https://stacks.math.columbia.edu/tag/04M9)
* [Stacks Project, Lemma 78.24.1 (044X)](https://stacks.math.columbia.edu/tag/044X)
-/

public noncomputable section

open CategoryTheory Limits Opposite Bicategory
open scoped MonObj

namespace CategoryTheory.ModObj.actionQuotient

universe v u

open TauCeti.Stack GrothendieckTopology

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasPullbacks C]
  {G X : C} [GrpObj G] [ModObj G X] (J : GrothendieckTopology C)
  [(actionCategory G X).IsPrestack J] [J.Subcanonical] {T : C}

/-- The sections over `U` of the sheaf of points `G_T` of `G` on the slice over `T` act on the
lifts over `U` through `uliftYonedaGrpOverObjEquiv`. -/
instance instMulActionUliftYonedaGrpOverLiftPresheaf
    (a : (actionQuotient G X J).obj (.mk (op T))) (U : (Over T)ᵒᵖ) :
    MulAction (((J.uliftYonedaGrp.{0}.obj (Grp.mk G)).over T).obj.obj U)
      ((liftPresheaf J a).obj U) :=
  MulAction.compHom _ (uliftYonedaGrpOverObjEquiv (Grp.mk G) U).toMonoidHom

/-- A section `g` of `G_T` acts on lifts as the morphism `uliftYonedaGrpOverObjEquiv _ U g`. -/
theorem uliftYonedaGrpOver_smul_lift (a : (actionQuotient G X J).obj (.mk (op T)))
    {U : (Over T)ᵒᵖ} (g : ((J.uliftYonedaGrp.{0}.obj (Grp.mk G)).over T).obj.obj U)
    (l : (liftPresheaf J a).obj U) :
    g • l = uliftYonedaGrpOverObjEquiv (Grp.mk G) U g • l :=
  (rfl)

omit [J.Subcanonical] in
/-- The presheaf of lifts of `a` is locally nonempty: the objects of the slice over which it has
a section cover the slice. -/
theorem coversTop_liftPresheaf (a : (actionQuotient G X J).obj (.mk (op T))) :
    (J.over T).CoversTop
      fun U : {U : Over T // Nonempty ((liftPresheaf J a).obj (op U))} ↦ U.val := by
  intro U
  obtain ⟨R, hR, h⟩ := exists_covering_nonempty_liftPresheaf J a U
  refine (J.over T).superset_covering ?_ (J.overEquiv_symm_mem_over U R hR)
  intro V f hf
  rw [Sieve.overEquiv_symm_iff] at hf
  obtain ⟨l⟩ := h f.left hf
  -- `V` is isomorphic to `Over.mk (f.left ≫ U.hom)` by `Over.mapMkIso`, whose underlying map is
  -- `𝟙`.
  exact ⟨⟨V, ⟨(liftPresheaf J a).map (Over.mapMkIso f.left (Over.w f)).inv.op l⟩⟩, ⟨𝟙 V⟩⟩

/-- **The torsor of lifts.** The sheaf of lifts of an object `a` of `[X/G]` over `T` along the
projection `π : X ⟶ [X/G]` is a torsor under the sheaf of points `G_T` of `G` on the slice over
`T` (Stacks, Lemma 78.22.2 (04M9)). -/
@[expose] def liftTorsor (a : (actionQuotient G X J).obj (.mk (op T))) :
    Sheaf.Torsor ((J.uliftYonedaGrp.{0}.obj (Grp.mk G)).over T) where
  sheaf := liftSheaf J a
  mulAction U := instMulActionUliftYonedaGrpOverLiftPresheaf J a U
  map_smul _ _ f g l := (liftPresheaf_map_smul J a f _ l).trans
    (congrArg (· • (liftPresheaf J a).map f l)
      (uliftYonedaGrpOverObjEquiv_map (Grp.mk G) f g).symm)
  coversTop := coversTop_liftPresheaf J a
  bijective U := (liftPresheaf_bijective_smul_prod J a U).comp
    (Equiv.prodCongr (uliftYonedaGrpOverObjEquiv (Grp.mk G) U).toEquiv (Equiv.refl _)).bijective

/-- The underlying sheaf of the torsor of lifts is the sheaf of lifts `liftSheaf J a`. -/
@[simp]
theorem liftTorsor_sheaf (a : (actionQuotient G X J).obj (.mk (op T))) :
    (liftTorsor J a).sheaf = liftSheaf J a :=
  (rfl)

/-- The map from the torsor of lifts of `a` to the sheaf of points of `X` on the slice, sending
a lift to its map to `X`. It is `G`-equivariant, see `liftTorsorToPoints_smul`. -/
def liftTorsorToPoints (a : (actionQuotient G X J).obj (.mk (op T))) :
    (liftTorsor J a).sheaf ⟶ (J.uliftYoneda.{0}.obj X).over T where
  hom :=
    { app U := ↾fun l : Lift J _ ↦ ULift.up l.x
      naturality U U' f := by
        ext l
        -- A section of `(liftTorsor J a).sheaf` is a lift, restricted by `liftPresheaf J a`
        -- (`liftTorsor_sheaf`, `liftSheaf_obj`), and restriction of points of `X` on the slice
        -- is precomposition with `f.unop.left` (`uliftYonedaOverObjEquiv_map`), all by `rfl`.
        exact congrArg ULift.up ((congrArg Lift.x (liftPresheaf_map_apply J a f l)).trans
          ((Lift.map_x _ _).trans (Lift.pullback_x _ _))) }

/-- The map from the torsor of lifts to the points of `X` sends a lift to its map to `X`.

A section `l` of `(liftTorsor J a).sheaf` over `U` is by definition a lift of the restriction of
`a` to `U` (`liftTorsor_sheaf`, `liftSheaf_obj`, `liftPresheaf_obj`, all `rfl`); the `show` in
the statement exhibits it as a `Lift` so that its field `x` applies. -/
@[simp]
theorem uliftYonedaOverObjEquiv_liftTorsorToPoints_hom_app
    (a : (actionQuotient G X J).obj (.mk (op T))) (U : (Over T)ᵒᵖ)
    (l : (liftTorsor J a).sheaf.obj.obj U) :
    J.uliftYonedaOverObjEquiv X U ((liftTorsorToPoints J a).hom.app U l) =
      (show Lift J (((actionQuotient G X J).map U.unop.hom.op.toLoc).toFunctor.obj a)
        from l).x :=
  uliftYonedaOverObjEquiv_apply X U _

/-- The map from the torsor of lifts to the points of `X` is equivariant: `g • l` is sent to
`g • l.x`. -/
theorem liftTorsorToPoints_smul (a : (actionQuotient G X J).obj (.mk (op T)))
    {U : (Over T)ᵒᵖ} (g : ((J.uliftYonedaGrp.{0}.obj (Grp.mk G)).over T).obj.obj U)
    (l : (liftTorsor J a).sheaf.obj.obj U) :
    J.uliftYonedaOverObjEquiv X U ((liftTorsorToPoints J a).hom.app U (g • l)) =
      uliftYonedaGrpOverObjEquiv (Grp.mk G) U g •
        J.uliftYonedaOverObjEquiv X U ((liftTorsorToPoints J a).hom.app U l) := by
  rw [uliftYonedaOverObjEquiv_liftTorsorToPoints_hom_app,
    uliftYonedaOverObjEquiv_liftTorsorToPoints_hom_app]
  exact Lift.smul_x _ _

omit [J.Subcanonical] in
/-- Restriction in the presheaf of lifts commutes with transport along an isomorphism `a ≅ b`
of objects of `[X/G]`, restricted to the slice. -/
theorem liftPresheaf_map_liftMap {a b : (actionQuotient G X J).obj (.mk (op T))} (e : a ≅ b)
    {U U' : (Over T)ᵒᵖ} (f : U ⟶ U') (l : (liftPresheaf J a).obj U) :
    (liftPresheaf J b).map f
        (Lift.map (((actionQuotient G X J).map U.unop.hom.op.toLoc).toFunctor.mapIso e) l) =
      Lift.map (((actionQuotient G X J).map U'.unop.hom.op.toLoc).toFunctor.mapIso e)
        ((liftPresheaf J a).map f l) := by
  refine (liftPresheaf_map_apply J b f _).trans ?_
  rw [liftPresheaf_map_apply]
  refine Lift.map_pullback_map _ _ _ _ _ ?_ l
  exact (Cat.Hom.toNatIso ((actionQuotient G X J).mapComp' U.unop.hom.op.toLoc
    f.unop.left.op.toLoc U'.unop.hom.op.toLoc
      (congrArg (fun k ↦ k.op.toLoc) (Over.w f.unop)))).inv.naturality e.hom

/-- **Functoriality of the torsor of lifts.** An isomorphism `e : a ≅ b` of objects of `[X/G]`
over `T` induces a morphism of `G_T`-torsors from the lifts of `a` to the lifts of `b`,
transporting lifts along the restrictions of `e`. -/
def liftTorsorMap {a b : (actionQuotient G X J).obj (.mk (op T))} (e : a ≅ b) :
    liftTorsor J a ⟶ liftTorsor J b where
  hom :=
    { hom :=
      { app U := ↾fun l : Lift J _ ↦
          l.map (((actionQuotient G X J).map U.unop.hom.op.toLoc).toFunctor.mapIso e)
        naturality U U' f := by
          ext l
          exact (liftPresheaf_map_liftMap J e f l).symm } }
  map_smul _ _ _ := Lift.map_smul _ _ _

/-- The morphism of torsors induced by `e` transports a lift along the restriction of `e` to `U`.

As in `uliftYonedaOverObjEquiv_liftTorsorToPoints_hom_app`, the `show` exhibits the section `l`
of `(liftTorsor J a).sheaf` as the `Lift` it is by definition, so that `Lift.map` applies. -/
@[simp]
theorem liftTorsorMap_hom_hom_app {a b : (actionQuotient G X J).obj (.mk (op T))} (e : a ≅ b)
    (U : (Over T)ᵒᵖ) (l : (liftTorsor J a).sheaf.obj.obj U) :
    (liftTorsorMap J e).hom.hom.app U l =
      Lift.map (((actionQuotient G X J).map U.unop.hom.op.toLoc).toFunctor.mapIso e)
        (show Lift J _ from l) :=
  (rfl)

/-- The morphism of torsors induced by an isomorphism of objects of `[X/G]` commutes with the
maps to the points of `X`. -/
@[reassoc (attr := simp)]
theorem liftTorsorMap_hom_comp_liftTorsorToPoints
    {a b : (actionQuotient G X J).obj (.mk (op T))} (e : a ≅ b) :
    (liftTorsorMap J e).hom ≫ liftTorsorToPoints J b = liftTorsorToPoints J a := by
  ext U l
  apply (J.uliftYonedaOverObjEquiv X U).injective
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, TypeCat.Fun.toFun_apply,
    comp_apply]
  -- Rewrite the outer application first: once the inner one is rewritten to a `Lift.map`, its
  -- argument is a section of the torsor only by definition, and the outer lemma no longer matches.
  rw [uliftYonedaOverObjEquiv_liftTorsorToPoints_hom_app,
    uliftYonedaOverObjEquiv_liftTorsorToPoints_hom_app, liftTorsorMap_hom_hom_app]
  exact Lift.map_x _ _

/-- The torsor of lifts sends identities to identities. -/
@[simp]
theorem liftTorsorMap_refl (a : (actionQuotient G X J).obj (.mk (op T))) :
    liftTorsorMap J (Iso.refl a) = 𝟙 (liftTorsor J a) := by
  ext U l
  simp only [TypeCat.Fun.toFun_apply, liftTorsorMap_hom_hom_app, Sheaf.Torsor.id_hom,
    ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app, id_apply]
  exact (Lift.map_congr (Functor.mapIso_refl _ _) _).trans (Lift.map_refl _)

/-- The torsor of lifts sends composites to composites. -/
@[simp]
theorem liftTorsorMap_trans {a b c : (actionQuotient G X J).obj (.mk (op T))} (e : a ≅ b)
    (e' : b ≅ c) : liftTorsorMap J (e ≪≫ e') = liftTorsorMap J e ≫ liftTorsorMap J e' := by
  ext U l
  simp only [TypeCat.Fun.toFun_apply, Sheaf.Torsor.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, comp_apply]
  -- Outer application first, as in `liftTorsorMap_hom_comp_liftTorsorToPoints`.
  rw [liftTorsorMap_hom_hom_app J e', liftTorsorMap_hom_hom_app J e,
    liftTorsorMap_hom_hom_app J (e ≪≫ e')]
  exact (Lift.map_congr (Functor.mapIso_trans _ _ _) _).trans (Lift.map_map _ _ _).symm

end CategoryTheory.ModObj.actionQuotient
