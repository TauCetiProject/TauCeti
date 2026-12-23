/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Group.Action.Hom
public import Mathlib.CategoryTheory.Sites.Over

import TauCeti.CategoryTheory.Sites.Over.Basic

/-!
# Sheaves of sets with an action of a sheaf of groups

Let `G` be a sheaf of groups on a site `(C, J)`. This file defines sheaves of sets with a left
action of `G` and the category of these, whose morphisms are the `G`-equivariant morphisms of
sheaves, and restricts them along continuous functors of sites, in particular to slice sites.
Torsors under `G` are the sheaves with a locally nonempty and simply transitive action; they have
their own definition `CategoryTheory.Sheaf.Torsor`, and
`CategoryTheory.Sheaf.Torsor.toMulActionSheaf` forgets that the action is locally nonempty and
simply transitive.

## Main declarations

* `CategoryTheory.Sheaf.MulActionSheaf G`: a sheaf of sets with a left action of `G`, and the
  category of these.
* `CategoryTheory.Sheaf.MulActionSheaf.mulRight φ`: the sheaf `G'` with `G` acting through
  `φ : G ⟶ G'` by right multiplication with the inverse.
* `CategoryTheory.Sheaf.MulActionSheaf.point G`: the terminal sheaf with the trivial action of `G`,
  to which every sheaf with an action of `G` has a unique equivariant morphism.
* `CategoryTheory.Sheaf.MulActionSheaf.restrict J u X`: the restriction of `X` along a continuous
  functor `u`, functorial in `X` by `MulActionSheaf.restrictFunctor J u G`. The two restrictions
  below are its cases `Over.forget U` and `Over.map a`.
* `CategoryTheory.Sheaf.MulActionSheaf.over X U`: the restriction of `X` to the slice site
  `J.over U`, with the action of `G.over U`, functorial in `X` by `MulActionSheaf.overFunctor U`.
* `CategoryTheory.Sheaf.MulActionSheaf.overMapPullback a`: the restriction along `a : V ⟶ U` of
  sheaves on `J.over U` with an action of `G.over U`; it sends `X.over U` to `X.over V`.
* `CategoryTheory.Sheaf.MulActionSheaf.map_smul_of_restrict`: a morphism of sheaves on a slice is
  equivariant if it is so after restriction along a covering family.
-/

public section

open CategoryTheory Opposite

universe w v v' u u'

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {G G' : Sheaf J GrpCat.{w}}

/-- A sheaf of sets with a left action of a sheaf of groups `G`: the sections of `G` over each
object act on the sections of the sheaf, compatibly with restriction. -/
structure MulActionSheaf (G : Sheaf J GrpCat.{w}) where
  /-- The underlying sheaf of sets. -/
  sheaf : Sheaf J (Type w)
  /-- The action of the sections of `G` on the sections of the sheaf. -/
  [mulAction (U : Cᵒᵖ) : MulAction (G.obj.obj U) (sheaf.obj.obj U)]
  /-- The action commutes with restriction. -/
  map_smul ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V) (g : G.obj.obj U) (x : sheaf.obj.obj U) :
    sheaf.obj.map f (g • x) = G.obj.map f g • sheaf.obj.map f x

attribute [instance] MulActionSheaf.mulAction

namespace MulActionSheaf

/-- A morphism of sheaves of sets with an action of `G`: a `G`-equivariant morphism of the
underlying sheaves. -/
@[ext]
structure Hom (X Y : MulActionSheaf G) where
  /-- The underlying morphism of sheaves. -/
  hom : X.sheaf ⟶ Y.sheaf
  /-- The morphism is `G`-equivariant. -/
  map_smul (U : Cᵒᵖ) (g : G.obj.obj U) (x : X.sheaf.obj.obj U) :
    hom.hom.app U (g • x) = g • hom.hom.app U x

instance : Category (MulActionSheaf G) where
  Hom := Hom
  id X := ⟨𝟙 _, fun _ _ _ ↦ rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, fun U a x ↦ by simp [f.map_smul, g.map_smul]⟩

variable {X Y Z : MulActionSheaf G}

@[ext]
lemma hom_ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp]
lemma id_hom (X : MulActionSheaf G) : Hom.hom (𝟙 X) = 𝟙 X.sheaf := rfl

@[simp]
lemma comp_hom (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- The sheaf `G'`, viewed as a sheaf of sets, with `G` acting through a morphism
`φ : G ⟶ G'` of sheaves of groups by right multiplication with the inverse,
`g • a = a * φ(g)⁻¹`. This action commutes with left multiplication by `G'`, and contracting a
`G`-torsor with it extends the structure group along `φ`
(see `Torsor.contractedProductMulRightIso`).

The body is exposed because the sections of `mulRight φ` are, by definition, the sections of
`G'`; statements about it apply group operations of `G'` to them. Use `mulRight_smul` rather
than unfolding it. -/
@[expose] def mulRight (φ : G ⟶ G') : MulActionSheaf G where
  sheaf := (sheafCompose J (forget GrpCat.{w})).obj G'
  mulAction U := MulAction.compHom (G'.obj.obj U)
    ((MulEquiv.inv' (G'.obj.obj U)).toMonoidHom.comp (φ.hom.app U).hom)
  map_smul U _ f g (a : G'.obj.obj U) :=
    (map_mul (G'.obj.map f).hom a _).trans (congrArg ((G'.obj.map f).hom a * ·)
      ((map_inv (G'.obj.map f).hom _).trans
        (congrArg (·⁻¹) (NatTrans.naturality_apply φ.hom f g).symm)))

/-- `G` acts on `mulRight φ` by right multiplication with the inverse of the image under `φ`. -/
@[simp]
lemma mulRight_smul (φ : G ⟶ G') {U : Cᵒᵖ} (g : G.obj.obj U)
    (a : (mulRight φ).sheaf.obj.obj U) :
    g • a = @HMul.hMul (G'.obj.obj U) (G'.obj.obj U) _ _ a (φ.hom.app U g)⁻¹ :=
  rfl

/-- The terminal sheaf of sets `Sheaf.terminal`, with one section over every object, and the
trivial action of a sheaf of groups `G`. -/
@[expose] def point (G : Sheaf J GrpCat.{w}) : MulActionSheaf G where
  sheaf := Sheaf.terminal J Limits.Types.isTerminalPUnit
  mulAction _ :=
    { smul _ x := x
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  map_smul _ _ _ _ _ := rfl

instance (G : Sheaf J GrpCat.{w}) (U : Cᵒᵖ) : Unique ((point G).sheaf.obj.obj U) :=
  inferInstanceAs (Unique PUnit)

/-- The point is terminal: every sheaf with an action of `G` has a unique equivariant morphism to
it. -/
instance (Y : MulActionSheaf G) : Unique (Y ⟶ point G) where
  default :=
    { hom := ObjectProperty.homMk
        { app U := ↾fun _ ↦ (default : (point G).sheaf.obj.obj U)
          naturality _ _ _ := rfl }
      map_smul _ _ _ := rfl }
  uniq f := by
    ext U p
    exact Subsingleton.elim (α := (point G).sheaf.obj.obj U) _ _

section Restrict

variable {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D} (J)
  (u : C ⥤ D) [u.IsContinuous J K] {H : Sheaf K GrpCat.{w}}

/-- The restriction `u_* X` of a sheaf of sets with an action of `H` along a continuous functor `u`,
a sheaf with an action of `u_* H`: over `U` its sections are those of `X` over `u(U)`, with the
action of `H(u(U))`.

The body is exposed because the sections of `u_* X` are, by definition, those of `X`, and the action
on them is that of `X`; use `restrict_sheaf` and `restrict_smul` rather than unfolding it. -/
@[expose] def restrict (X : MulActionSheaf H) :
    MulActionSheaf ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj H) where
  sheaf := (u.sheafPushforwardContinuous (Type w) J K).obj X.sheaf
  mulAction U := X.mulAction (u.op.obj U)
  map_smul _ _ f g x := X.map_smul (u.op.map f) g x

/-- The underlying sheaf of `u_* X` is the restriction of the sheaf of `X`. -/
@[simp]
lemma restrict_sheaf (X : MulActionSheaf H) :
    (X.restrict J u).sheaf = (u.sheafPushforwardContinuous (Type w) J K).obj X.sheaf :=
  (rfl)

/-- The action of `u_* H` on `u_* X` over `U` is the action of `H` on `X` over `u(U)`. -/
@[simp]
lemma restrict_smul (X : MulActionSheaf H) {U : Cᵒᵖ}
    (g : ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj H).obj.obj U)
    (x : (X.restrict J u).sheaf.obj.obj U) :
    g • x = (show H.obj.obj (u.op.obj U) from g) • (show X.sheaf.obj.obj (u.op.obj U) from x) :=
  (rfl)

variable (H) in
/-- The restriction `MulActionSheaf.restrict` along a continuous functor `u`, as a functor from
sheaves with an action of `H` to sheaves with an action of `u_* H`.

The body is exposed so that the sections of the restriction are, by definition, those of `X`, as the
statement of `restrictFunctor_map_hom_hom_app` needs. -/
@[expose] def restrictFunctor :
    MulActionSheaf H ⥤ MulActionSheaf ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj H) where
  obj X := X.restrict J u
  map f :=
    { hom := (u.sheafPushforwardContinuous (Type w) J K).map f.hom
      map_smul U g x := f.map_smul (u.op.obj U) g x }

@[simp]
lemma restrictFunctor_obj (X : MulActionSheaf H) :
    (restrictFunctor J u H).obj X = X.restrict J u :=
  (rfl)

/-- The underlying morphism of sheaves of the restriction of `f` is the restriction of that of
`f`. -/
@[simp]
lemma restrictFunctor_map_hom {X Y : MulActionSheaf H} (f : X ⟶ Y) :
    ((restrictFunctor J u H).map f).hom =
      (u.sheafPushforwardContinuous (Type w) J K).map f.hom :=
  (rfl)

/-- On sections over `U`, the restriction of an equivariant morphism `f` along `u` is `f` over
`u(U)`. -/
lemma restrictFunctor_map_hom_hom_app {X Y : MulActionSheaf H} (f : X ⟶ Y) (U : Cᵒᵖ)
    (x : X.sheaf.obj.obj (u.op.obj U)) :
    ((restrictFunctor J u H).map f).hom.hom.app U x = f.hom.hom.app (u.op.obj U) x :=
  (rfl)

end Restrict

variable (X : MulActionSheaf G)

/-- The restriction of a sheaf of sets with an action of `G` to the slice site `J.over U`, that is
`MulActionSheaf.restrict` along `Over.forget U`: the sheaf `X.sheaf.over U`, on whose sections over
`T` the sections of `G.over U` over `T`, which are those of `G` over `T.left`, act as on the
sections of `X` over `T.left`.

The body is exposed because the sections of `X.over U` are, by definition, those of `X`, and the
action on them is that of `X`; use `over_sheaf` and `over_smul` rather than unfolding it. -/
@[expose] def over (U : C) : MulActionSheaf (G.over U) :=
  X.restrict (J.over U) (Over.forget U)

/-- The underlying sheaf of the restriction of `X` to a slice is the restriction of its sheaf. -/
@[simp]
lemma over_sheaf (U : C) : (X.over U).sheaf = X.sheaf.over U :=
  (rfl)

/-- The sections of `G.over U` act on the sections of `X.over U` as on those of `X`. -/
@[simp]
lemma over_smul {U : C} {T : (Over U)ᵒᵖ} (g : (G.over U).obj.obj T)
    (x : (X.over U).sheaf.obj.obj T) :
    g • x = (show G.obj.obj (op T.unop.left) from g) •
      (show X.sheaf.obj.obj (op T.unop.left) from x) :=
  (rfl)

/-- The restriction to the slice site `J.over U`, as a functor: an equivariant morphism restricts to
an equivariant morphism.

The body is exposed so that the sections of the restriction are, by definition, those of `X`, as the
statement of `overFunctor_map_hom_hom_app` needs. -/
@[expose] def overFunctor (U : C) : MulActionSheaf G ⥤ MulActionSheaf (G.over U) :=
  restrictFunctor (J.over U) (Over.forget U) G

@[simp]
lemma overFunctor_obj (U : C) : (overFunctor U).obj X = X.over U :=
  (rfl)

/-- The underlying morphism of sheaves of the restriction of `f` to the slice at `U` is the
restriction of that of `f`. -/
@[simp]
lemma overFunctor_map_hom {U : C} (f : X ⟶ Y) :
    ((overFunctor U).map f).hom = (J.overPullback (Type w) U).map f.hom :=
  (rfl)

/-- On sections over `T`, the restriction of an equivariant morphism `f` to the slice at `U` is `f`
over `T.left`. -/
lemma overFunctor_map_hom_hom_app {U : C} (f : X ⟶ Y) (T : (Over U)ᵒᵖ)
    (x : X.sheaf.obj.obj (op T.unop.left)) :
    ((overFunctor U).map f).hom.hom.app T x = f.hom.hom.app (op T.unop.left) x :=
  (rfl)

/-- Every sheaf with an action of the restriction of `G` to the slice at `U` has a unique
equivariant morphism to the restriction of the point, which is the point of the slice. -/
instance {U : C} (Y : MulActionSheaf (G.over U)) : Unique (Y ⟶ (point G).over U) :=
  inferInstanceAs (Unique (Y ⟶ point (G.over U)))

/-- The restriction along `a : V ⟶ U` of sheaves on `J.over U` with an action of `G.over U`, that is
`MulActionSheaf.restrictFunctor` along `Over.map a`: the sections over `T` are those over
`(Over.map a).obj T`, with the action of `G.over U` on them (`overMapPullback_obj_smul`).

The body is exposed because the restriction of `X.over U` is, by definition, `X.over V`
(`overMapPullback_obj_over`). -/
@[expose] def overMapPullback {U V : C} (a : V ⟶ U) :
    MulActionSheaf (G.over U) ⥤ MulActionSheaf (G.over V) :=
  restrictFunctor (J.over V) (Over.map a) (G.over U)

/-- The underlying sheaf of the restriction along `a` is the restriction of the sheaf. -/
@[simp]
lemma overMapPullback_obj_sheaf {U V : C} (a : V ⟶ U) (Y : MulActionSheaf (G.over U)) :
    ((overMapPullback a).obj Y).sheaf = (J.overMapPullback (Type w) a).obj Y.sheaf :=
  (rfl)

/-- The sections of `G.over V` over `T` act on those of the restriction of `Y` along `a` as sections
of `G.over U` over `(Over.map a).obj T` act on those of `Y`. -/
@[simp]
lemma overMapPullback_obj_smul {U V : C} (a : V ⟶ U) (Y : MulActionSheaf (G.over U))
    {T : (Over V)ᵒᵖ} (g : (G.over V).obj.obj T)
    (x : ((overMapPullback a).obj Y).sheaf.obj.obj T) :
    g • x = (show (G.over U).obj.obj (op ((Over.map a).obj T.unop)) from g) •
      (show Y.sheaf.obj.obj (op ((Over.map a).obj T.unop)) from x) :=
  (rfl)

/-- The restriction of `X.over U` along `a : V ⟶ U` is `X.over V`. -/
@[simp]
lemma overMapPullback_obj_over {U V : C} (a : V ⟶ U) :
    (overMapPullback a).obj (X.over U) = X.over V :=
  (rfl)

/-- The underlying morphism of sheaves of the restriction of `f` along `a` is the restriction of
that of `f`. -/
@[simp]
lemma overMapPullback_map_hom {U V : C} (a : V ⟶ U) {Y Z : MulActionSheaf (G.over U)}
    (f : Y ⟶ Z) :
    ((overMapPullback a).map f).hom = (J.overMapPullback (Type w) a).map f.hom :=
  (rfl)

/-- On sections over `T`, the restriction of an equivariant morphism `f` along `a` is `f` over
`(Over.map a).obj T`. -/
lemma overMapPullback_map_hom_hom_app {U V : C} (a : V ⟶ U) {Y Z : MulActionSheaf (G.over U)}
    (f : Y ⟶ Z) (T : (Over V)ᵒᵖ) (x : Y.sheaf.obj.obj (op ((Over.map a).obj T.unop))) :
    ((overMapPullback a).map f).hom.hom.app T x =
      f.hom.hom.app (op ((Over.map a).obj T.unop)) x :=
  (rfl)

/-- **Equivariance is local**: for a family `f i : V i ⟶ S` generating a covering sieve, a morphism
between the sheaves underlying two sheaves with an action of `G.over S` is equivariant if it is so
over the objects `(Over.map (f i)).obj Z`, that is after restriction along the `f i`. -/
lemma map_smul_of_restrict {ι : Type*} {S : C} {V : ι → C} {f : ∀ i, V i ⟶ S}
    (hf : Sieve.ofArrows V f ∈ J S) {Y Z : MulActionSheaf (G.over S)} (ψ : Y.sheaf ⟶ Z.sheaf)
    (hψ : ∀ (i : ι) (W : Over (V i)) (g : (G.over S).obj.obj (op ((Over.map (f i)).obj W)))
      (y : Y.sheaf.obj.obj (op ((Over.map (f i)).obj W))),
      ψ.hom.app _ (g • y) = g • ψ.hom.app _ y)
    (T : (Over S)ᵒᵖ) (g : (G.over S).obj.obj T) (y : Y.sheaf.obj.obj T) :
    ψ.hom.app T (g • y) = g • ψ.hom.app T y := by
  obtain ⟨T⟩ := T
  refine Z.sheaf.eq_of_forall_map_eq hf fun i W r ↦ ?_
  rw [Z.map_smul, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply, Y.map_smul, hψ]

end MulActionSheaf

end CategoryTheory.Sheaf
