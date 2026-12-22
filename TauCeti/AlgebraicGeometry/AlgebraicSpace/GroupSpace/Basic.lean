/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Pullback
public import TauCeti.CategoryTheory.Monoidal.Cartesian.FreeAction
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Group algebraic spaces and their actions

A *group algebraic space* over a scheme `S` is an algebraic space `G` over `S` with a group law
`G ×_S G ⟶ G` over `S`. It is a group object of the category `Over h_S` of presheaves on schemes
over `h_S`, for the cartesian monoidal structure given by fibre products over `h_S`
(`TauCeti.AlgebraicGeometry.Groups.GroupSpace`). An action of `G` on a presheaf `X` over `h_S` is an
action of the group object `G`, Mathlib's `ModObj G.obj X`.

A group scheme over `S` is a group algebraic space, since the Yoneda embedding preserves fibre
products (`TauCeti.AlgebraicGeometry.Groups.GroupSpace.ofGroupScheme`). This is fully faithful
(`TauCeti.AlgebraicGeometry.Groups.GroupSpace.ofGroupSchemeFunctor`), and the points of the group
space over a scheme `T` over `S` form the group of points of the group scheme
(`TauCeti.AlgebraicGeometry.Groups.GroupSpace.ofGroupSchemePointsEquiv`).

The action is *free* if on `T`-points `g • x = x` implies `g = 1`. Equivalently the morphism
`G ×_S X ⟶ X ×_S X` sending `(g, x)` to `(g • x, x)` is a monomorphism
(`TauCeti.AlgebraicGeometry.Groups.Action.free_iff_mono`).

## Main definitions

* `TauCeti.AlgebraicGeometry.Groups.GroupSpace S`: group algebraic spaces over `S`.
* `TauCeti.AlgebraicGeometry.Groups.GroupSpace.ofGroupScheme f`: the group algebraic space of a
  group scheme `f : G ⟶ S`.
* `TauCeti.AlgebraicGeometry.Groups.GroupSpace.ofGroupSchemeFunctor S`: the functor from group
  schemes over `S` to group objects over `h_S`.
* `TauCeti.AlgebraicGeometry.Groups.GroupSpace.baseChange`: base change along `S' ⟶ S`.
* `TauCeti.AlgebraicGeometry.Groups.act G X`: the action morphism `G × X ⟶ X`.
* `TauCeti.AlgebraicGeometry.Groups.Action.IsFree G X`: free actions.
* `TauCeti.AlgebraicGeometry.Groups.Action.baseChange`: base change of an action.

## References

* [Stacks Project, Definition 78.5.1](https://stacks.math.columbia.edu/tag/043H), group algebraic
  spaces.
* [Stacks Project, Definition 78.8.1](https://stacks.math.columbia.edu/tag/043Q), actions and free
  actions.
* [Stacks Project, Lemma 78.8.3](https://stacks.math.columbia.edu/tag/06P9), free actions as
  monomorphisms.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace TauCeti.AlgebraicGeometry.Groups

open Spaces _root_.AlgebraicGeometry

open scoped MonObj Obj

universe u

/-- The cartesian monoidal structure on presheaves over `A`: the product is the fibre product over
`A`. Group objects over `h_S` are taken for this structure. -/
noncomputable instance overCartesianMonoidalCategory (A : SchemePresheaf.{u}) :
    CartesianMonoidalCategory (Over A) :=
  Over.cartesianMonoidalCategory A

/-- A *group algebraic space* over a scheme `S`: a group object of the category of presheaves over
`h_S` whose underlying presheaf is an algebraic space (Stacks, Definition 78.5.1 (043H)). -/
structure GroupSpace (S : Scheme.{u}) where
  /-- The underlying presheaf with its morphism to `h_S`. -/
  obj : Over (yoneda.obj S)
  /-- The underlying presheaf is an algebraic space. -/
  isSpace : IsAlgebraicSpace obj.left
  /-- The group law. -/
  [grp : GrpObj obj]

attribute [instance] GroupSpace.grp

/-- The action morphism `G × X ⟶ X` of an action of a group algebraic space `G` on a presheaf `X`
over `h_S` (Stacks, Definition 78.8.1 (043Q)). -/
@[expose]
def act {S : Scheme.{u}} (G : GroupSpace S) (X : Over (yoneda.obj S)) [ModObj G.obj X] :
    G.obj ⊗ X ⟶ X :=
  ModObj.smul (M := G.obj) (X := X)

/-- The action morphism evaluated on `T`-points is the action of the group `G(T)` on `X(T)`. -/
@[simp]
theorem lift_act {S : Scheme.{u}} (G : GroupSpace S) (X : Over (yoneda.obj S)) [ModObj G.obj X]
    {T : Over (yoneda.obj S)} (g : T ⟶ G.obj) (x : T ⟶ X) : lift g x ≫ act G X = g • x :=
  (rfl)

/-- An action of a group algebraic space is *free* if on `T`-points `g • x = x` implies that `g` is
the identity section (Stacks, Definition 78.8.1 (043Q)). -/
@[expose]
def Action.IsFree {S : Scheme.{u}} (G : GroupSpace S) (X : Over (yoneda.obj S))
    [ModObj G.obj X] : Prop :=
  ∀ (T : Over (yoneda.obj S)) (g : T ⟶ G.obj) (x : T ⟶ X),
    lift g x ≫ act G X = x → g = toUnit T ≫ MonObj.one

/-- Freeness of an action of a group algebraic space is freeness of the action of the underlying
group object. -/
theorem Action.isFree_iff {S : Scheme.{u}} {G : GroupSpace S} {X : Over (yoneda.obj S)}
    [ModObj G.obj X] : Action.IsFree G X ↔ ModObj.IsFree G.obj X :=
  ModObj.isFree_iff.symm

/-- **Free actions as monomorphisms** (Stacks, Lemma 78.8.3 (06P9)). An action of `G` on `X` is free
if and only if the morphism `G × X ⟶ X × X` sending `(g, x)` to `(g • x, x)` is a monomorphism. -/
theorem Action.free_iff_mono {S : Scheme.{u}} (G : GroupSpace S) (X : Over (yoneda.obj S))
    [ModObj G.obj X] : Action.IsFree G X ↔ Mono (lift (act G X) (snd G.obj X)) :=
  Action.isFree_iff.trans ModObj.isFree_iff_mono_leftSMul

/-- Freeness can be tested on points with values in schemes over `S`. -/
theorem Action.isFree_iff_forall_scheme {S : Scheme.{u}} {G : GroupSpace S}
    {X : Over (yoneda.obj S)} [ModObj G.obj X] :
    Action.IsFree G X ↔ ∀ (T : Over S) (g : (Over.post yoneda).obj T ⟶ G.obj)
      (x : (Over.post yoneda).obj T ⟶ X), g • x = x → g = 1 := by
  refine ⟨fun h T g x ↦ h _ g x, fun h T g x hgx ↦ ?_⟩
  change g = 1
  ext U t
  -- The point `t` of `T` over `U` gives a morphism `h_U ⟶ T` over `h_S`.
  let a : (Over.post yoneda).obj (Over.mk (yonedaEquiv (yonedaEquiv.symm t ≫ T.hom))) ⟶ T :=
    Over.homMk (yonedaEquiv.symm t) (yonedaEquiv.injective (yonedaEquiv_yoneda_map _).symm)
  have ha := h _ (a ≫ g) (a ≫ x) (by rw [← ModObj.comp_smul]; exact congrArg (a ≫ ·) hgx)
  rw [← MonObj.comp_one a] at ha
  have hv := congrArg (fun f ↦ yonedaEquiv f.left) ha
  simp only [a, Over.comp_left, Over.homMk_left, yonedaEquiv_comp, Equiv.apply_symm_apply] at hv
  exact hv

attribute [local instance] ModObj.regular in
/-- A group algebraic space acts freely on itself by left translation. -/
theorem Action.isFree_regular {S : Scheme.{u}} (G : GroupSpace S) : Action.IsFree G G.obj :=
  Action.isFree_iff.mpr (ModObj.isFree_regular G.obj)

/-- An action is not free as soon as a point of the group other than the identity section fixes a
point. -/
theorem Action.not_isFree_of_smul_eq {S : Scheme.{u}} {G : GroupSpace S} {X : Over (yoneda.obj S)}
    [ModObj G.obj X] {T : Over (yoneda.obj S)} {g : T ⟶ G.obj} (hg : g ≠ 1) {x : T ⟶ X}
    (h : g • x = x) : ¬ Action.IsFree G X :=
  fun hfree ↦ ModObj.not_isFree_of_smul_eq hg h (Action.isFree_iff.mp hfree)

namespace GroupSpace

section OfGroupScheme

/-- The Yoneda embedding of schemes over `S` into presheaves over `h_S` is monoidal, since it
preserves fibre products. -/
noncomputable instance monoidalOverPostYoneda (S : Scheme.{u}) :
    (Over.post (X := S) yoneda).Monoidal :=
  .ofChosenFiniteProducts _

/-- The group algebraic space of a group scheme `f : G ⟶ S`. -/
@[expose]
noncomputable def ofGroupScheme {S G : Scheme.{u}} (f : G ⟶ S) [GrpObj (Over.mk f)] :
    GroupSpace S where
  obj := (Over.post yoneda).obj (Over.mk f)
  isSpace := .yoneda_obj G
  grp := Functor.grpObjObj

/-- The functor from group schemes over `S` to group objects over `h_S`: the Yoneda embedding, with
the group law it induces. Its values are the group algebraic spaces `ofGroupScheme`
(`ofGroupScheme_obj`). -/
@[expose]
noncomputable def ofGroupSchemeFunctor (S : Scheme.{u}) :
    Grp (Over S) ⥤ Grp (Over (yoneda.obj S)) :=
  (Over.post yoneda).mapGrp

/-- The functor `ofGroupSchemeFunctor S` sends a group scheme to its group algebraic space. -/
theorem ofGroupScheme_obj {S G : Scheme.{u}} (f : G ⟶ S) [GrpObj (Over.mk f)] :
    (ofGroupSchemeFunctor S).obj ⟨Over.mk f⟩ = ⟨(ofGroupScheme f).obj⟩ :=
  (rfl)

/-- The values of `ofGroupSchemeFunctor S` are algebraic spaces. -/
theorem isAlgebraicSpace_ofGroupSchemeFunctor_obj {S : Scheme.{u}} (G : Grp (Over S)) :
    IsAlgebraicSpace ((ofGroupSchemeFunctor S).obj G).X.left :=
  .yoneda_obj G.X.left

/-- On underlying objects, `ofGroupSchemeFunctor S` is the Yoneda embedding. -/
theorem ofGroupScheme_forget (S : Scheme.{u}) :
    ofGroupSchemeFunctor S ⋙ Grp.forget _ = Grp.forget (Over S) ⋙ Over.post yoneda :=
  (rfl)

/-- Homomorphisms of group schemes over `S` are the same as homomorphisms of their group algebraic
spaces. -/
noncomputable def ofGroupSchemeFullyFaithful (S : Scheme.{u}) :
    (ofGroupSchemeFunctor S).FullyFaithful :=
  (Functor.FullyFaithful.ofFullyFaithful (Over.post yoneda)).mapGrp

/-- A homomorphism of group schemes is determined by the homomorphism of group algebraic spaces. -/
instance ofGroupScheme_faithful (S : Scheme.{u}) : (ofGroupSchemeFunctor S).Faithful :=
  (ofGroupSchemeFullyFaithful S).faithful

/-- Every homomorphism between the group algebraic spaces of two group schemes comes from a
homomorphism of group schemes. -/
instance ofGroupScheme_full (S : Scheme.{u}) : (ofGroupSchemeFunctor S).Full :=
  (ofGroupSchemeFullyFaithful S).full

/-- The points of the group algebraic space of a group scheme `f : G ⟶ S` with values in a scheme
`T` over `S` form the group of points of the group scheme. -/
noncomputable def ofGroupSchemePointsEquiv {S G : Scheme.{u}} (f : G ⟶ S) [GrpObj (Over.mk f)]
    (T : Over S) : (T ⟶ Over.mk f) ≃* ((Over.post yoneda).obj T ⟶ (ofGroupScheme f).obj) :=
  (Functor.FullyFaithful.ofFullyFaithful (Over.post yoneda)).homMulEquiv

/-- The points of `ofGroupSchemePointsEquiv` are given by the Yoneda embedding. -/
theorem ofGroupSchemePointsEquiv_apply {S G : Scheme.{u}} (f : G ⟶ S) [GrpObj (Over.mk f)]
    {T : Over S} (g : T ⟶ Over.mk f) :
    ofGroupSchemePointsEquiv f T g = (Over.post yoneda).map g :=
  (rfl)

end OfGroupScheme

section BaseChange

variable {S S' : Scheme.{u}}

/-- The base change of a group algebraic space over `S` along a morphism of schemes `q : S' ⟶ S`. -/
@[expose]
noncomputable def baseChange (G : GroupSpace S) (q : S' ⟶ S) : GroupSpace S' where
  obj := (Over.pullback (yoneda.map q)).obj G.obj
  isSpace := isAlgebraicSpace_pullback G.isSpace (.yoneda_obj S')
    (IsAlgebraicSpace.yoneda_obj S).isSheaf (IsAlgebraicSpace.yoneda_obj S).representableDiagonal
    G.obj.hom (yoneda.map q)
  grp := Functor.grpObjObj

/-- The presheaf underlying a base change is the fibre product. -/
@[simp]
theorem baseChange_obj (G : GroupSpace S) (q : S' ⟶ S) :
    (G.baseChange q).obj = (Over.pullback (yoneda.map q)).obj G.obj :=
  (rfl)

end BaseChange

/-- The *trivial group algebraic space* over `S`, the group algebraic space of the trivial group
scheme `𝟙 S`. Its underlying object is terminal over `h_S`. -/
@[expose]
noncomputable def trivial (S : Scheme.{u}) : GroupSpace S where
  obj := 𝟙_ (Over (yoneda.obj S))
  isSpace := .yoneda_obj S

/-- The trivial group algebraic space has exactly one action on every presheaf over `h_S`. -/
noncomputable instance uniqueActionTrivial (S : Scheme.{u}) (X : Over (yoneda.obj S)) :
    Unique (ModObj (trivial S).obj X) :=
  inferInstanceAs (Unique (ModObj (𝟙_ (Over (yoneda.obj S))) X))

end GroupSpace

namespace Action

variable {S S' : Scheme.{u}}

/-- The base change along `q : S' ⟶ S` of an action of a group algebraic space `G` on `X`: the
action of `G ×_S S'` on `X ×_S S'`. -/
@[implicit_reducible]
noncomputable def baseChange (G : GroupSpace S) (X : Over (yoneda.obj S)) [ModObj G.obj X]
    (q : S' ⟶ S) :
    ModObj (G.baseChange q).obj ((Over.pullback (yoneda.map q)).obj X) :=
  (Over.pullback (yoneda.map q)).modObjObj G.obj X

/-- The base change of an action, on points: after projection to `G` and `X` it is the given
action. -/
theorem baseChange_smul (G : GroupSpace S) (X : Over (yoneda.obj S)) [ModObj G.obj X]
    (q : S' ⟶ S) {T : Over (yoneda.obj S')} (g : T ⟶ (G.baseChange q).obj)
    (x : T ⟶ (Over.pullback (yoneda.map q)).obj X) :
    letI := baseChange G X q
    ((Over.mapPullbackAdj (yoneda.map q)).homEquiv T X).symm (g • x) =
      ((Over.mapPullbackAdj (yoneda.map q)).homEquiv T G.obj).symm g •
        ((Over.mapPullbackAdj (yoneda.map q)).homEquiv T X).symm x :=
  Over.mapPullbackAdj_homEquiv_symm_smul (yoneda.map q) g x

/-- The base change of a free action is free. -/
theorem IsFree.baseChange {G : GroupSpace S} {X : Over (yoneda.obj S)} [ModObj G.obj X]
    (h : IsFree G X) (q : S' ⟶ S) :
    letI := Action.baseChange G X q
    IsFree (G.baseChange q) ((Over.pullback (yoneda.map q)).obj X) :=
  letI := Action.baseChange G X q
  isFree_iff.mpr (ModObj.IsFree.pullback (yoneda.map q) (isFree_iff.mp h))

end Action

end TauCeti.AlgebraicGeometry.Groups
