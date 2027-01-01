/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Category.Pointed.Fin
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Discrete Γ-objects of commutative monoids

For an additive commutative monoid `A`, send a finite pointed set to the functions on its
non-basepoint elements with values in `A`. A based map acts by summing along each fiber,
ignoring the fiber over the basepoint. Under this action the inert maps are the coordinate
projections and the active fold is addition. The Segal comparison is thus a bijection.

The natural transformations between two such diagrams correspond bijectively to the
additive monoid homomorphisms. Indeed, the projections force a natural transformation to
act coordinatewise, while the nullary and binary folds force this action to be additive.

## References

* G. Segal, *Categories and cohomology theories*, §1.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti.GammaSet

open FinPointed

/-- The discrete Γ-object of a commutative monoid. The category of finite pointed sets
is the domain, so the action on maps is covariant. -/
def diagram (A : Type u) [AddCommMonoid A] : FinPointed.{0} ⥤ Type u where
  obj b := Fin b.len → A
  map f := ↾fun x j ↦ ((f.fiber j).map x).sum
  map_id b := by
    ext x j
    change ((Hom.fiber (𝟙 b) j).map x).sum = x j
    simp
  map_comp f g := by
    ext x j
    change (((f ≫ g).fiber j).map x).sum =
      ((g.fiber j).map fun i ↦ ((f.fiber i).map x).sum).sum
    rw [((perm_fiber_comp f g j).map x).sum_eq, List.map_flatMap, List.flatMap_def,
      List.sum_flatten, List.map_map]
    rfl

variable {A B C : Type u} [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
  {b c : FinPointed.{0}}

lemma diagram_map_apply (f : b ⟶ c) (x : Fin b.len → A) (j : Fin c.len) :
    (diagram A).map f x j = ((f.fiber j).map x).sum :=
  rfl

@[simp]
lemma diagram_map_ρ (i : Fin b.len) (x : Fin b.len → A) (j : Fin 1) :
    (diagram A).map (ρ i) x j = x i := by
  simp [diagram_map_apply]

@[simp]
lemma diagram_map_fold (b : FinPointed.{0}) (x : Fin b.len → A) (j : Fin 1) :
    (diagram A).map (fold b) x j = ∑ i, x i := by
  simp [diagram_map_apply, Fin.sum_univ_def]

/-- The comparison to a product of one-point values is a bijection. -/
lemma bijective_segal (A : Type u) [AddCommMonoid A] (b : FinPointed.{0}) :
    Function.Bijective (fun x : (diagram A).obj b ↦
      fun i : Fin b.len ↦ (diagram A).map (ρ i) x) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun y i ↦ y i 0, ?_, ?_⟩
  · intro x
    funext i
    exact diagram_map_ρ i x 0
  · intro y
    funext i j
    exact (diagram_map_ρ (A := A) i (fun k ↦ y k 0) j).trans
      (congrArg (y i) (Subsingleton.elim 0 j))

/-- The coordinatewise action of an additive homomorphism on the diagrams. -/
def diagramMap (f : A →+ B) : diagram A ⟶ diagram B where
  app b := ↾fun x i ↦ f (x i)
  naturality b c g := by
    ext x
    funext i
    change Fin b.len → A at x
    change f (((g.fiber i).map x).sum) = ((g.fiber i).map fun j ↦ f (x j)).sum
    rw [map_list_sum, List.map_map]
    rfl

@[simp]
lemma diagramMap_app (f : A →+ B) (b : FinPointed.{0}) (x : Fin b.len → A) (i : Fin b.len) :
    (diagramMap f).app b x i = f (x i) :=
  rfl

@[simp]
lemma diagramMap_id : diagramMap (AddMonoidHom.id A) = 𝟙 (diagram A) := rfl

@[simp]
lemma diagramMap_comp (f : A →+ B) (g : B →+ C) :
    diagramMap (g.comp f) = diagramMap f ≫ diagramMap g := rfl

/-- Evaluation on a singleton tuple. -/
def evalOne (t : diagram A ⟶ diagram B) (a : A) : B :=
  t.app (mk 1) (fun _ ↦ a) 0

/-- Every natural transformation acts coordinatewise. -/
lemma app_eq_evalOne (t : diagram A ⟶ diagram B) (b : FinPointed.{0})
    (x : Fin b.len → A) (i : Fin b.len) : t.app b x i = evalOne t (x i) := by
  have he : (diagram A).map (ρ i) x = fun _ ↦ x i := funext (diagram_map_ρ i x)
  exact (diagram_map_ρ i (t.app b x) 0).symm.trans <| congrFun
    ((NatTrans.naturality_apply t (ρ i) x).symm.trans (congrArg (t.app (mk 1)) he)) 0

/-- Naturality at the fold forces preservation of finite sums. -/
lemma evalOne_sum (t : diagram A ⟶ diagram B) {n : ℕ} (x : Fin n → A) :
    evalOne t (∑ i, x i) = ∑ i, evalOne t (x i) := by
  have he : (diagram A).map (fold (mk n)) x = fun _ ↦ ∑ i, x i :=
    funext (diagram_map_fold (mk n) x)
  have ht := NatTrans.naturality_apply t (fold (mk n)) x
  rw [he] at ht
  refine (congrFun ht 0).trans ((diagram_map_fold (mk n) (t.app (mk n) x) 0).trans ?_)
  exact Finset.sum_congr rfl fun i _ ↦ app_eq_evalOne t (mk n) x i

/-- Natural transformations of the discrete Γ-objects are exactly additive maps. -/
def homEquiv (A B : Type u) [AddCommMonoid A] [AddCommMonoid B] :
    (diagram A ⟶ diagram B) ≃ (A →+ B) where
  toFun t :=
    { toFun := evalOne t
      map_zero' := by simpa using evalOne_sum t (n := 0) (fun _ ↦ 0)
      map_add' x y := by simpa [Fin.sum_univ_two] using evalOne_sum t ![x, y] }
  invFun := diagramMap
  left_inv t := by
    ext b x
    funext i
    exact (app_eq_evalOne t b x i).symm
  right_inv _ := rfl

@[simp]
lemma homEquiv_apply (t : diagram A ⟶ diagram B) (a : A) :
    homEquiv A B t a = t.app (mk 1) (fun _ ↦ a) 0 := rfl

@[simp]
lemma homEquiv_symm (f : A →+ B) : (homEquiv A B).symm f = diagramMap f := rfl

@[simp]
lemma homEquiv_diagramMap (f : A →+ B) : homEquiv A B (diagramMap f) = f := rfl

@[simp]
lemma homEquiv_id : homEquiv A A (𝟙 (diagram A)) = AddMonoidHom.id A := rfl

/-- Compatibility of singleton evaluation with composition. -/
lemma homEquiv_comp (t : diagram A ⟶ diagram B) (s : diagram B ⟶ diagram C) :
    homEquiv A C (t ≫ s) = (homEquiv B C s).comp (homEquiv A B t) := by
  apply (homEquiv A C).symm.injective
  simp only [Equiv.symm_apply_apply, homEquiv_symm, diagramMap_comp]
  rw [← homEquiv_symm, ← homEquiv_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end TauCeti.GammaSet
