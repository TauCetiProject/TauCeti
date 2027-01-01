/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Components of finite powers of simplicial sets

The product indexed by `Fin n` can be computed by tuples of simplices. Under this
identification the comparison on components is the tuple of projections, including
the empty tuple in arity zero.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace SSet

/-- Strict finite power with tuples of simplices in each degree. -/
def finitePower (K : SSet.{u}) (n : ℕ) : SSet.{u} where
  obj d := Fin n → K.obj d
  map f := ↾fun x i ↦ K.map f (x i)
  map_id _ := by ext x i; simp
  map_comp _ _ := by ext x i; simp

/-- Evaluation at one coordinate of the finite power. -/
def finitePowerπ (K : SSet.{u}) {n : ℕ} (i : Fin n) : K.finitePower n ⟶ K where
  app _ := ↾fun x ↦ x i
  naturality _ _ _ := rfl

/-- The power is a product cone with the coordinate projections as legs. -/
def isLimitFinitePower (K : SSet.{u}) (n : ℕ) :
    IsLimit (Fan.mk (f := fun _ : Fin n ↦ K) (K.finitePower n) (K.finitePowerπ)) :=
  Fan.IsLimit.mk _ (fun s ↦
    { app d := ↾fun x i ↦ (s.proj i).app d x
      naturality d e f := by
        ext x
        funext i
        exact (s.proj i).naturality_apply f x })
    (fun _ _ ↦ rfl) (fun s m h ↦ by
      ext d x
      funext i
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (h i) d) x)

/-- Computing components commutes with the explicit finite power. -/
lemma bijective_finitePowerπ (K : SSet.{u}) (n : ℕ) :
    Function.Bijective (fun x : π₀ (K.finitePower n) ↦
      fun i : Fin n ↦ mapπ₀ (K.finitePowerπ i) x) := by
  let h := isLimitFanMkObjOfIsLimit π₀Functor (fun _ : Fin n ↦ K)
    K.finitePowerπ (K.isLimitFinitePower n)
  let p : (i : Fin n) → (Fin n → π₀ K) ⟶ π₀ K := fun i ↦ ↾fun y ↦ y i
  let q : π₀ (K.finitePower n) ⟶ (Fin n → π₀ K) :=
    ↾fun x i ↦ mapπ₀ (K.finitePowerπ i) x
  have he : q ≫ Fan.IsLimit.lift h p = 𝟙 _ := by
    apply Fan.IsLimit.hom_ext h
    intro i
    erw [Category.assoc, Fan.IsLimit.fac h p i, Category.id_comp]
    ext x; rfl
  refine Function.bijective_iff_has_inverse.mpr ⟨Fan.IsLimit.lift h p, ?_, ?_⟩
  · intro x
    exact ConcreteCategory.congr_hom he x
  · intro y
    funext i
    exact ConcreteCategory.congr_hom (Fan.IsLimit.fac h p i) y

end SSet
