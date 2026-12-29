/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf

/-!
# The product of two sheaves with a group action

Let `G` be a sheaf of groups on a site. The product `X × Y` of two sheaves of sets with an action
of `G`, with the diagonal action, is their product in the category of sheaves of sets with an
action of `G`.

## Main declarations

* `CategoryTheory.Sheaf.MulActionSheaf.prod X Y`: the product `X × Y` with the diagonal action.
* `CategoryTheory.Sheaf.MulActionSheaf.prodMk x y`: the section `(x, y)` of `X × Y`.
* `CategoryTheory.Sheaf.MulActionSheaf.prodFst X Y` and
  `CategoryTheory.Sheaf.MulActionSheaf.prodSnd X Y`: the equivariant projections.
* `CategoryTheory.Sheaf.MulActionSheaf.prodLift a b`: the equivariant map to `X × Y` with components
  `a` and `b`; `MulActionSheaf.prod_hom_ext` is its uniqueness.
-/

public section

open CategoryTheory Opposite MonoidalCategory

namespace CategoryTheory.Sheaf.MulActionSheaf

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G : Sheaf J GrpCat.{w}}

/-- The product of two sheaves of sets with an action of `G`, with the diagonal action.

The body is exposed because the sections of the product are, by definition, the pairs of sections;
use `prodMk`, `prod_smul` and `prod_map_prodMk` rather than unfolding it. -/
@[expose] def prod (X Y : MulActionSheaf G) : MulActionSheaf G where
  sheaf := X.sheaf ⊗ Y.sheaf
  mulAction U := inferInstanceAs (MulAction (G.obj.obj U) (X.sheaf.obj.obj U × Y.sheaf.obj.obj U))
  map_smul _ _ f g x := Prod.ext (X.map_smul f g x.1) (Y.map_smul f g x.2)

/-- The underlying sheaf of the product is the product of the underlying sheaves. -/
@[simp]
theorem prod_sheaf (X Y : MulActionSheaf G) : (X.prod Y).sheaf = X.sheaf ⊗ Y.sheaf :=
  (rfl)

variable {X Y Z : MulActionSheaf G}

/-- The section `(x, y)` of the product `X × Y`. -/
def prodMk {U : Cᵒᵖ} (x : X.sheaf.obj.obj U) (y : Y.sheaf.obj.obj U) :
    (X.prod Y).sheaf.obj.obj U :=
  (x, y)

/-- The product section is the ordered pair of its two sections. -/
theorem prodMk_def {U : Cᵒᵖ} (x : X.sheaf.obj.obj U) (y : Y.sheaf.obj.obj U) :
    prodMk x y = (x, y) :=
  (rfl)

/-- Every section of the product is a pair of sections. -/
theorem exists_prodMk_eq {U : Cᵒᵖ} (a : (X.prod Y).sheaf.obj.obj U) :
    ∃ (x : X.sheaf.obj.obj U) (y : Y.sheaf.obj.obj U), prodMk x y = a :=
  ⟨a.1, a.2, prodMk_def a.1 a.2⟩

/-- The group acts diagonally on the product. -/
@[simp]
theorem prod_smul {U : Cᵒᵖ} (g : G.obj.obj U) (x : X.sheaf.obj.obj U) (y : Y.sheaf.obj.obj U) :
    g • prodMk x y = prodMk (g • x) (g • y) :=
  by
    rw [prodMk_def, prodMk_def]
    -- The product acts and restricts componentwise by definition.
    exact (rfl)

/-- Sections of the product are restricted componentwise. -/
@[simp]
theorem prod_map_prodMk {U V : Cᵒᵖ} (f : U ⟶ V) (x : X.sheaf.obj.obj U) (y : Y.sheaf.obj.obj U) :
    (X.prod Y).sheaf.obj.map f (prodMk x y) =
      prodMk (X.sheaf.obj.map f x) (Y.sheaf.obj.map f y) :=
  by
    rw [prodMk_def, prodMk_def]
    -- The product acts and restricts componentwise by definition.
    exact (rfl)

variable (X Y) in
/-- The first projection `X × Y ⟶ X`. -/
def prodFst : X.prod Y ⟶ X where
  hom := SemiCartesianMonoidalCategory.fst X.sheaf Y.sheaf
  map_smul U g a := congrArg
    (fun z ↦ (SemiCartesianMonoidalCategory.fst X.sheaf Y.sheaf).hom.app U z)
    (prod_smul (X := X) (Y := Y) g a.1 a.2)

variable (X Y) in
/-- The second projection `X × Y ⟶ Y`. -/
def prodSnd : X.prod Y ⟶ Y where
  hom := SemiCartesianMonoidalCategory.snd X.sheaf Y.sheaf
  map_smul U g a := congrArg
    (fun z ↦ (SemiCartesianMonoidalCategory.snd X.sheaf Y.sheaf).hom.app U z)
    (prod_smul (X := X) (Y := Y) g a.1 a.2)

/-- The underlying morphism of the first projection is the first projection of sheaves. -/
theorem prodFst_hom :
    (prodFst X Y).hom = SemiCartesianMonoidalCategory.fst X.sheaf Y.sheaf :=
  (rfl)

/-- The underlying morphism of the second projection is the second projection of sheaves. -/
theorem prodSnd_hom :
    (prodSnd X Y).hom = SemiCartesianMonoidalCategory.snd X.sheaf Y.sheaf :=
  (rfl)

/-- The first projection sends the pair `(x, y)` to `x`. -/
@[simp]
theorem prodFst_prodMk {U : Cᵒᵖ} (x : X.sheaf.obj.obj U) (y : Y.sheaf.obj.obj U) :
    (prodFst X Y).hom.hom.app U (prodMk x y) = x :=
  by
    rw [prodMk_def]
    -- The sheaf product uses the ordinary pair maps on sections.
    exact (rfl)

/-- The second projection sends the pair `(x, y)` to `y`. -/
@[simp]
theorem prodSnd_prodMk {U : Cᵒᵖ} (x : X.sheaf.obj.obj U) (y : Y.sheaf.obj.obj U) :
    (prodSnd X Y).hom.hom.app U (prodMk x y) = y :=
  by
    rw [prodMk_def]
    -- The sheaf product uses the ordinary pair maps on sections.
    exact (rfl)

/-- The equivariant map `Z ⟶ X × Y` with components `a` and `b`. -/
def prodLift (a : Z ⟶ X) (b : Z ⟶ Y) : Z ⟶ X.prod Y where
  hom := CartesianMonoidalCategory.lift a.hom b.hom
  map_smul U g z := (Prod.ext (a.map_smul U g z) (b.map_smul U g z)).trans
    (prod_smul (X := X) (Y := Y) g (a.hom.hom.app U z) (b.hom.hom.app U z)).symm

/-- The underlying morphism of `prodLift a b` is the pairing of the underlying morphisms. -/
theorem prodLift_hom (a : Z ⟶ X) (b : Z ⟶ Y) :
    (prodLift a b).hom = CartesianMonoidalCategory.lift a.hom b.hom :=
  (rfl)

/-- The map `prodLift a b` sends a section `z` to the pair `(a z, b z)`. -/
@[simp]
theorem prodLift_hom_app (a : Z ⟶ X) (b : Z ⟶ Y) {U : Cᵒᵖ} (z : Z.sheaf.obj.obj U) :
    (prodLift a b).hom.hom.app U z = prodMk (a.hom.hom.app U z) (b.hom.hom.app U z) :=
  by
    rw [prodMk_def]
    -- The sheaf product uses the ordinary pair maps on sections.
    exact (rfl)

/-- The first component of `prodLift a b` is `a`. -/
@[reassoc (attr := simp)]
theorem prodLift_prodFst (a : Z ⟶ X) (b : Z ⟶ Y) : prodLift a b ≫ prodFst X Y = a :=
  hom_ext (CartesianMonoidalCategory.lift_fst a.hom b.hom)

/-- The second component of `prodLift a b` is `b`. -/
@[reassoc (attr := simp)]
theorem prodLift_prodSnd (a : Z ⟶ X) (b : Z ⟶ Y) : prodLift a b ≫ prodSnd X Y = b :=
  hom_ext (CartesianMonoidalCategory.lift_snd a.hom b.hom)

/-- Two equivariant maps to `X × Y` are equal if their components are equal. -/
theorem prod_hom_ext {a b : Z ⟶ X.prod Y} (h₁ : a ≫ prodFst X Y = b ≫ prodFst X Y)
    (h₂ : a ≫ prodSnd X Y = b ≫ prodSnd X Y) : a = b :=
  hom_ext (CartesianMonoidalCategory.hom_ext _ _ (congrArg Hom.hom h₁) (congrArg Hom.hom h₂))

end CategoryTheory.Sheaf.MulActionSheaf
