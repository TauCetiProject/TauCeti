/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf

/-!
# Restriction of an action along a morphism of sheaves of groups

For a morphism `i : K ⟶ G` of sheaves of groups on a site, `compHomFunctor i` sends a sheaf with
a `G`-action to the same sheaf with the `K`-action through `i`. This lets a torsor under `K` map
equivariantly to a sheaf with a `G`-action. Restriction preserves identities and reverses the order
of composition of group morphisms (`compHomFunctor_id`, `compHomFunctor_comp`).

## References

* Mathlib's `MulAction.compHom` for the action on sections.
* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, §23.3, for restriction
  to a compact open subgroup in the description of lattices.
-/

public section

universe w v u

namespace CategoryTheory.Sheaf.MulActionSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {H K G : Sheaf J GrpCat.{w}}

/-- Restriction of the action along `i : K ⟶ G`. The sheaf and its morphisms stay unchanged.

The body has `@[expose]` so statements about images can use sections of the restricted action
as sections of the original sheaf. -/
@[expose]
def compHomFunctor (i : K ⟶ G) : MulActionSheaf G ⥤ MulActionSheaf K where
  obj X :=
    { sheaf := X.sheaf
      mulAction U := MulAction.compHom (X.sheaf.obj.obj U) (i.hom.app U).hom
      map_smul U _ f k x := (X.map_smul f (i.hom.app U k) x).trans
        (congrArg (· • X.sheaf.obj.map f x) (NatTrans.naturality_apply i.hom f k).symm) }
  map a := ⟨a.hom, fun U k x ↦ a.map_smul U (i.hom.app U k) x⟩

/-- Restricting the action leaves the underlying sheaf unchanged. -/
@[simp]
lemma compHomFunctor_obj_sheaf (i : K ⟶ G) (X : MulActionSheaf G) :
    ((compHomFunctor i).obj X).sheaf = X.sheaf :=
  (rfl)

/-- A section of `K` acts through its image in `G`. The type ascription selects the original
`G`-action on the very same section. -/
@[simp]
lemma compHomFunctor_obj_smul (i : K ⟶ G) (X : MulActionSheaf G) {U : Cᵒᵖ}
    (k : K.obj.obj U) (x : ((compHomFunctor i).obj X).sheaf.obj.obj U) :
    k • x = i.hom.app U k • (show X.sheaf.obj.obj U from x) :=
  MulAction.compHom_smul_def (i.hom.app U).hom k (show X.sheaf.obj.obj U from x)

/-- Restricting an equivariant morphism leaves its underlying sheaf morphism unchanged. -/
@[simp]
lemma compHomFunctor_map_hom (i : K ⟶ G) {X Y : MulActionSheaf G} (a : X ⟶ Y) :
    ((compHomFunctor i).map a).hom = a.hom :=
  (rfl)

/-- Restriction along the identity is the identity functor. -/
@[simp]
lemma compHomFunctor_id (G : Sheaf J GrpCat.{w}) : compHomFunctor (𝟙 G) = 𝟭 _ :=
  (rfl)

/-- Restriction along a composite is successive restriction in the opposite order. -/
@[simp]
lemma compHomFunctor_comp (j : H ⟶ K) (i : K ⟶ G) :
    compHomFunctor (j ≫ i) = compHomFunctor i ⋙ compHomFunctor j :=
  (rfl)

end CategoryTheory.Sheaf.MulActionSheaf
