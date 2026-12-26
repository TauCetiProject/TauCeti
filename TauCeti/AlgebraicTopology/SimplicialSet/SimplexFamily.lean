/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# The simplicial space of a family indexed by simplices

A diagram on the category of elements of a simplicial set `K` gives a simplicial space
by taking the coproduct over the simplices of `K` in each degree. The equivalence
`SSet.simplexFamilyHomEquiv` exhibits this construction as a left Kan extension along
the projection from the category of elements.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Proposition 2.14.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace SSet

variable {K : SSet.{u}} {N M : K.Elements ⥤ SSet.{u}} {A : SimplicialObject SSet.{u}}

private lemma ι_map_of_eq (N : K.Elements ⥤ SSet.{u}) {m n : SimplexCategoryᵒᵖ}
    (f : m ⟶ n) (x : K.obj m) (y : K.obj n) (h : K.map f x = y) :
    Sigma.ι (fun a : K.obj m ↦ N.obj (K.elementsMk m a)) x ≫
      Sigma.map' (f := fun b : K.obj n ↦ N.obj (K.elementsMk n b)) (K.map f)
        (fun _ ↦ N.map ⟨f, rfl⟩) =
    N.map (show K.elementsMk m x ⟶ K.elementsMk n y from ⟨f, h⟩) ≫
      Sigma.ι (fun b : K.obj n ↦ N.obj (K.elementsMk n b)) y := by
  subst y
  exact Sigma.ι_comp_map' _ _ _

/-- The simplicial space with one summand `N.obj x` for each simplex `x` of `K`. -/
@[simps]
noncomputable def simplexFamily (N : K.Elements ⥤ SSet.{u}) : SimplicialObject SSet.{u} where
  obj n := ∐ fun x : K.obj n ↦ N.obj (K.elementsMk n x)
  map f := Sigma.map' (K.map f) fun _ ↦ N.map ⟨f, rfl⟩
  map_id m := by
    refine Sigma.hom_ext _ _ fun x ↦ ?_
    rw [ι_map_of_eq N (𝟙 m) x x (K.map_id_apply m x)]
    change N.map (𝟙 _) ≫ _ = _
    rw [N.map_id, Category.id_comp, Category.comp_id]
  map_comp f g := by
    refine Sigma.hom_ext _ _ fun x ↦ ?_
    rw [ι_map_of_eq N (f ≫ g) x _ (K.map_comp_apply f g x), Sigma.ι_comp_map'_assoc,
      Sigma.ι_comp_map', ← Category.assoc, ← N.map_comp]
    rfl

/-- Apply a morphism of families to every summand in every degree. -/
@[simps]
noncomputable def simplexFamilyMap (i : N ⟶ M) : simplexFamily N ⟶ simplexFamily M where
  app n := Limits.Sigma.map (fun x : K.obj n ↦ i.app (K.elementsMk n x))
  naturality m n f := by
    dsimp only [simplexFamily]
    rw [Sigma.map'_comp_map, Sigma.map_comp_map']
    congr 1
    funext x
    exact i.naturality (show K.elementsMk m x ⟶ K.elementsMk n (K.map f x) from ⟨f, rfl⟩)

/-- Maps from the simplicial space of a family correspond to maps out of that family
over the category of simplices. -/
@[simps]
noncomputable def simplexFamilyHomEquiv (N : K.Elements ⥤ SSet.{u})
    (A : SimplicialObject SSet.{u}) :
    (simplexFamily N ⟶ A) ≃ (N ⟶ Functor.Elements.π K ⋙ A) where
  toFun g := {
    app x := Sigma.ι (fun y : K.obj x.obj ↦ N.obj (K.elementsMk x.obj y)) x.val ≫ g.app x.obj
    naturality x y f := by
      erw [← Category.assoc, ← ι_map_of_eq N f.hom x.val y.val f.map_val, Category.assoc]
      erw [g.naturality f.hom, Category.assoc]
      rfl }
  invFun h := {
    app n := Sigma.desc fun x : K.obj n ↦ h.app (K.elementsMk n x)
    naturality m n f := by
      dsimp only [simplexFamily]
      refine Sigma.hom_ext _ _ fun x ↦ ?_
      rw [Sigma.ι_comp_map'_assoc, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
      exact h.naturality (show K.elementsMk m x ⟶ K.elementsMk n (K.map f x) from ⟨f, rfl⟩) }
  left_inv g := by
    refine NatTrans.ext (funext fun n ↦ ?_)
    dsimp only [simplexFamily]
    refine Sigma.hom_ext _ _ fun x ↦ ?_
    rw [Sigma.ι_comp_desc]
  right_inv h := by
    refine NatTrans.ext (funext fun x ↦ ?_)
    dsimp only [simplexFamily]
    rw [Sigma.ι_comp_desc]

/-- The correspondence of maps is natural under precomposition by a map of families. -/
lemma simplexFamilyHomEquiv_naturality (i : N ⟶ M) (g : simplexFamily M ⟶ A) :
    simplexFamilyHomEquiv N A (simplexFamilyMap i ≫ g) =
      i ≫ simplexFamilyHomEquiv M A g := by
  refine NatTrans.ext (funext fun x ↦ ?_)
  exact Sigma.ι_map_assoc _ _ _

end SSet
