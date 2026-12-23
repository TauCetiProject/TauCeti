/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Sites.Over

/-!
# Sheaves of sets with an action of a sheaf of groups

Let `G` be a sheaf of groups on a site `(C, J)`. This file defines sheaves of sets with a left
action of `G` and the category of these, whose morphisms are the `G`-equivariant morphisms of
sheaves, and restricts them to slice sites. Torsors under `G` are the sheaves with a locally
nonempty and simply transitive action; they have their own definition
`CategoryTheory.Sheaf.Torsor`, and `CategoryTheory.Sheaf.Torsor.toMulActionSheaf` forgets that the
action is locally nonempty and simply transitive.

## Main declarations

* `CategoryTheory.Sheaf.MulActionSheaf G`: a sheaf of sets with a left action of `G`, and the
  category of these.
* `CategoryTheory.Sheaf.MulActionSheaf.mulRight φ`: the sheaf `G'` with `G` acting through
  `φ : G ⟶ G'` by right multiplication with the inverse.
* `CategoryTheory.Sheaf.MulActionSheaf.point G`: the terminal sheaf with the trivial action of `G`.
* `CategoryTheory.Sheaf.MulActionSheaf.over X U`: the restriction of `X` to the slice site
  `J.over U`, with the action of `G.over U`.
-/

public section

open CategoryTheory Opposite

universe w v u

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

variable (X : MulActionSheaf G)

/-- The restriction of a sheaf of sets with an action of `G` to the slice site `J.over U`: the
sheaf `X.sheaf.over U`, on whose sections over `T` the sections of `G.over U` over `T`, which are
those of `G` over `T.left`, act as on the sections of `X` over `T.left`.

The body is exposed because the sections of `X.over U` are, by definition, those of `X`, and the
action on them is that of `X`; use `over_sheaf` and `over_smul` rather than unfolding it. -/
@[expose] def over (U : C) : MulActionSheaf (G.over U) where
  sheaf := X.sheaf.over U
  mulAction T := X.mulAction (op T.unop.left)
  map_smul _ _ f g x := X.map_smul f.unop.left.op g x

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

end MulActionSheaf

end CategoryTheory.Sheaf
