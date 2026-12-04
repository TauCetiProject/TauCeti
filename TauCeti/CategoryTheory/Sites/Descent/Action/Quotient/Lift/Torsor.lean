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
torsor under the sheaf of points of `G` restricted to the slice, `G_T` (Mathlib's
`Sheaf.Torsor`), together with the `G`-equivariant map from it to the sheaf of points of `X`
restricted to the slice, which sends a lift to its map to `X`. This is the object of `[X/G]`
over `T` read as a `G_T`-torsor with an equivariant map to `X` (Stacks, Lemma 78.22.2 (04M9) for
the groupoid of the action, and Lemma 78.24.1 (044X) for objects of quotient stacks as torsors).

## Main definitions and results

* `ModObj.actionQuotient.sliceGrpSheaf J G T`: the sheaf of points of `G` on the slice over `T`.
* `ModObj.actionQuotient.liftTorsor J a`: the sheaf of lifts of `a` as a `G_T`-torsor.
* `ModObj.actionQuotient.liftTorsorToPoints J a`: the map from the torsor of lifts to the sheaf
  of points of `X` on the slice, with `liftTorsorToPoints_smul` (it is `G`-equivariant).

## References

* [Stacks Project, Lemma 78.22.2 (04M9)](https://stacks.math.columbia.edu/tag/04M9)
* [Stacks Project, Lemma 78.24.1 (044X)](https://stacks.math.columbia.edu/tag/044X)
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite Bicategory
open scoped MonObj

namespace CategoryTheory.ModObj.actionQuotient

universe v u

open TauCeti.Stack

section Slice

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  (J : GrothendieckTopology C) [J.Subcanonical] {G : C} [GrpObj G] {T : C}

variable (G T) in
/-- The sheaf of points of the group object `G` on the slice over `T`: the restriction of the
sheaf of groups `U ↦ (U ⟶ G)` along `Over.forget T`. -/
abbrev sliceGrpSheaf : Sheaf (J.over T) GrpCat.{v} :=
  ((Over.forget T).sheafPushforwardContinuous GrpCat.{v} (J.over T) J).obj
    (J.uliftYonedaGrp.{0}.obj (Grp.mk G))

/-- The group of sections of `G_T` over `U` is the group of morphisms `U.left ⟶ G`. -/
def sliceGrpSheafObjEquiv (U : (Over T)ᵒᵖ) :
    (sliceGrpSheaf J G T).obj.obj U ≃* (U.unop.left ⟶ G) :=
  GrothendieckTopology.uliftYonedaGrpObjEquiv (J := J) (Grp.mk G) (op U.unop.left)

/-- Restriction of sections of `G_T` is precomposition. -/
theorem sliceGrpSheafObjEquiv_map {U U' : (Over T)ᵒᵖ} (f : U ⟶ U')
    (g : (sliceGrpSheaf J G T).obj.obj U) :
    sliceGrpSheafObjEquiv J U' ((sliceGrpSheaf J G T).obj.map f g) =
      f.unop.left ≫ sliceGrpSheafObjEquiv J U g :=
  GrothendieckTopology.uliftYonedaGrpObjEquiv_map _ _ _

/-- The sheaf of points of `X` on the slice over `T`: the restriction of the sheaf represented
by `X` along `Over.forget T`. -/
abbrev slicePointsSheaf (X : C) (T : C) : Sheaf (J.over T) (Type v) :=
  ((Over.forget T).sheafPushforwardContinuous (Type v) (J.over T) J).obj
    (J.uliftYoneda.{0}.obj X)

end Slice

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasPullbacks C]
  {G X : C} [GrpObj G] [ModObj G X] (J : GrothendieckTopology C)
  [(actionCategory G X).IsPrestack J] [J.Subcanonical] {T : C}

/-- The sections of `G_T` over `U` act on the lifts over `U` through
`sliceGrpSheafObjEquiv`. -/
instance instMulActionSliceGrpSheafLiftSheaf (a : (actionQuotient G X J).obj (.mk (op T)))
    (U : (Over T)ᵒᵖ) :
    MulAction ((sliceGrpSheaf J G T).obj.obj U) ((liftPresheaf J a).obj U) :=
  MulAction.compHom _ (sliceGrpSheafObjEquiv J U).toMonoidHom

/-- A section `g` of `G_T` acts on lifts as the morphism `sliceGrpSheafObjEquiv J U g`. -/
theorem sliceGrpSheaf_smul_lift (a : (actionQuotient G X J).obj (.mk (op T)))
    {U : (Over T)ᵒᵖ} (g : (sliceGrpSheaf J G T).obj.obj U) (l : (liftPresheaf J a).obj U) :
    g • l = sliceGrpSheafObjEquiv J U g • l :=
  (rfl)

omit [J.Subcanonical] in
/-- The sheaf of lifts of `a` is locally nonempty: the objects of the slice over which it has a
section cover the slice. -/
theorem coversTop_liftSheaf (a : (actionQuotient G X J).obj (.mk (op T))) :
    (J.over T).CoversTop
      fun U : {U : Over T // Nonempty ((liftPresheaf J a).obj (op U))} ↦ U.val := by
  intro U
  obtain ⟨R, hR, h⟩ := exists_covering_nonempty_liftPresheaf J a U
  refine (J.over T).superset_covering ?_ (J.overEquiv_symm_mem_over U R hR)
  intro V f hf
  rw [Sieve.overEquiv_symm_iff] at hf
  obtain ⟨l⟩ := h f.left hf
  -- `V` is isomorphic to `Over.mk (f.left ≫ U.hom)` by an arrow whose underlying map is `𝟙`.
  let k : V ⟶ Over.mk (f.left ≫ U.hom) :=
    Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w f))
  exact ⟨⟨V, ⟨(liftPresheaf J a).map k.op l⟩⟩, ⟨𝟙 V⟩⟩

/-- **The torsor of lifts.** The sheaf of lifts of an object `a` of `[X/G]` over `T` along the
projection `π : X ⟶ [X/G]` is a torsor under the sheaf of points `G_T` of `G` on the slice over
`T` (Stacks, Lemma 78.22.2 (04M9)). -/
def liftTorsor (a : (actionQuotient G X J).obj (.mk (op T))) :
    Sheaf.Torsor (sliceGrpSheaf J G T) where
  sheaf := ⟨liftPresheaf J a, isSheaf_liftPresheaf J a⟩
  map_smul U U' f g l := by
    change (liftPresheaf J a).map f (sliceGrpSheafObjEquiv J U g • l) =
      sliceGrpSheafObjEquiv J U' ((sliceGrpSheaf J G T).obj.map f g) • (liftPresheaf J a).map f l
    rw [sliceGrpSheafObjEquiv_map]
    exact liftPresheaf_map_smul J a f _ l
  coversTop := coversTop_liftSheaf J a
  bijective U := (liftPresheaf_bijective_smul_prod J a U).comp
    (Equiv.prodCongr (sliceGrpSheafObjEquiv J U).toEquiv (Equiv.refl _)).bijective

/-- The underlying presheaf of the torsor of lifts is the presheaf of lifts. -/
@[simp]
theorem liftTorsor_sheaf_obj (a : (actionQuotient G X J).obj (.mk (op T))) :
    (liftTorsor J a).sheaf.obj = liftPresheaf J a :=
  (rfl)

/-- The underlying sheaf of the torsor of lifts is the sheaf of lifts `liftSheaf J a`. -/
theorem liftTorsor_sheaf (a : (actionQuotient G X J).obj (.mk (op T))) :
    (liftTorsor J a).sheaf = liftSheaf J a := by
  ext1
  exact (liftSheaf_obj J a).symm

/-- The map from the torsor of lifts of `a` to the sheaf of points of `X` on the slice, sending
a lift to its map to `X`. It is `G`-equivariant, see `liftTorsorToPoints_smul`. -/
def liftTorsorToPoints (a : (actionQuotient G X J).obj (.mk (op T))) :
    (liftTorsor J a).sheaf ⟶ slicePointsSheaf J X T where
  hom :=
    { app U := ↾fun l : Lift J _ ↦ ULift.up l.x
      naturality U U' f := by
        ext l
        exact congrArg ULift.up (Lift.map_x _ _) }

@[simp]
theorem liftTorsorToPoints_hom_app (a : (actionQuotient G X J).obj (.mk (op T)))
    (U : (Over T)ᵒᵖ) (l : (liftTorsor J a).sheaf.obj.obj U) :
    (liftTorsorToPoints J a).hom.app U l =
      ULift.up (show Lift J (((actionQuotient G X J).map U.unop.hom.op.toLoc).toFunctor.obj a)
        from l).x :=
  (rfl)

/-- The map from the torsor of lifts to the points of `X` is equivariant: `g • l` is sent to
`g • l.x`. -/
theorem liftTorsorToPoints_smul (a : (actionQuotient G X J).obj (.mk (op T)))
    {U : (Over T)ᵒᵖ} (g : (sliceGrpSheaf J G T).obj.obj U)
    (l : (liftTorsor J a).sheaf.obj.obj U) :
    ((liftTorsorToPoints J a).hom.app U (g • l)).down =
      sliceGrpSheafObjEquiv J U g •
        (show U.unop.left ⟶ X from ((liftTorsorToPoints J a).hom.app U l).down) :=
  Lift.smul_x _ _

omit [J.Subcanonical] in
/-- Restriction in the presheaf of lifts commutes with transport along an isomorphism `a ≅ b`
of objects of `[X/G]`, restricted to the slice. -/
theorem liftPresheaf_map_lift_map {a b : (actionQuotient G X J).obj (.mk (op T))} (e : a ≅ b)
    {U U' : (Over T)ᵒᵖ} (f : U ⟶ U') (l : (liftPresheaf J a).obj U) :
    (liftPresheaf J b).map f
        (Lift.map (((actionQuotient G X J).map U.unop.hom.op.toLoc).toFunctor.mapIso e) l) =
      Lift.map (((actionQuotient G X J).map U'.unop.hom.op.toLoc).toFunctor.mapIso e)
        ((liftPresheaf J a).map f l) := by
  refine (liftPresheaf_map_apply J b f _).trans ?_
  rw [liftPresheaf_map_apply]
  refine (congrArg (Lift.map _) (Lift.pullback_map _ _ _)).trans ?_
  rw [Lift.map_map, Lift.map_map]
  refine Lift.map_congr (Iso.ext ?_) _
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
          exact (liftPresheaf_map_lift_map J e f l).symm } }
  map_smul _ _ _ := Lift.map_smul _ _ _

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
    (liftTorsorMap J e).hom ≫ liftTorsorToPoints J b = liftTorsorToPoints J a :=
  (rfl)

/-- The torsor of lifts sends identities to identities. -/
@[simp]
theorem liftTorsorMap_refl (a : (actionQuotient G X J).obj (.mk (op T))) :
    liftTorsorMap J (Iso.refl a) = 𝟙 (liftTorsor J a) := by
  ext U l
  exact (Lift.map_congr (Functor.mapIso_refl _ _) _).trans (Lift.map_refl _)

/-- The torsor of lifts sends composites to composites. -/
@[simp]
theorem liftTorsorMap_trans {a b c : (actionQuotient G X J).obj (.mk (op T))} (e : a ≅ b)
    (e' : b ≅ c) : liftTorsorMap J (e ≪≫ e') = liftTorsorMap J e ≫ liftTorsorMap J e' := by
  ext U l
  exact (Lift.map_congr (Functor.mapIso_trans _ _ _) _).trans (Lift.map_map _ _ _).symm

end CategoryTheory.ModObj.actionQuotient
