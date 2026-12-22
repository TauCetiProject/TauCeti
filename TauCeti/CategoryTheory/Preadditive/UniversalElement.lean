/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

import Mathlib.Algebra.BigOperators.Pi

/-!
# Detecting universal elements of additive functors

Let `F` be an additive functor from a preadditive category to modules. An element `x` of `F P` is
universal when evaluation `f ↦ F.map f x` is a bijection from `P ⟶ Q` to `F Q` for every object
`Q`. This file shows that bijectivity passes from a finite family of objects to every object whose
identity is a finite sum of morphisms factoring through the family
(`CategoryTheory.Functor.bijective_map_apply_of_sum_comp_eq_id`). In particular it passes to finite
biproducts and retracts, so it may be checked on an additive generator.
-/

public section

open CategoryTheory

universe w v u

namespace CategoryTheory.Functor

/-- Let `F` be an additive functor to modules, `x : F.obj P`, and suppose that the identity of `Q`
is a finite sum of morphisms `p k ≫ q k` factoring through objects `T k`. If evaluation at `x` is a
bijection `(P ⟶ T k) → F.obj (T k)` for every `k`, then it is a bijection
`(P ⟶ Q) → F.obj Q`. -/
theorem bijective_map_apply_of_sum_comp_eq_id {R : Type*} [Ring R] {C : Type u} [Category.{v} C]
    [Preadditive C] (F : C ⥤ ModuleCat.{w} R) [F.Additive] {P Q : C} (x : F.obj P)
    {K : Type*} [Fintype K] {T : K → C} (p : ∀ k, Q ⟶ T k) (q : ∀ k, T k ⟶ Q)
    (hpq : ∑ k, p k ≫ q k = 𝟙 Q)
    (hx : ∀ k, Function.Bijective fun f : P ⟶ T k ↦ F.map f x) :
    Function.Bijective fun f : P ⟶ Q ↦ F.map f x := by
  refine ⟨fun f g hfg ↦ ?_, fun y ↦ ?_⟩
  · have h (k : K) : f ≫ p k = g ≫ p k := (hx k).1 <| by
      simpa using congrArg (F.map (p k)) hfg
    rw [← Category.comp_id f, ← Category.comp_id g, ← hpq]
    simp only [Preadditive.comp_sum, reassoc_of% h]
  · choose g hg using fun k ↦ (hx k).2 (F.map (p k) y)
    refine ⟨∑ k, g k ≫ q k, ?_⟩
    have hy : ∑ k, F.map (q k) (F.map (p k) y) = y := by
      simpa [F.map_sum] using congrArg (fun f ↦ F.map f y) hpq
    simpa [F.map_sum, hg] using hy

end CategoryTheory.Functor
