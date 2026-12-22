/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.ObjectProperty.Small

/-!
# Approximations by coproducts of a small class of objects

Let `P` be an essentially small class of objects of a category with small coproducts. For every
object `M` there is a small family of morphisms `K j ⟶ M` with sources in `P` such that every
morphism to `M` from an object of `P` factors through the induced morphism `∐ K ⟶ M`. The family
consists of all morphisms to `M` from a set of representatives of `P`.

If a class `Q` contains `P` and is closed under small coproducts, then `∐ K` lies in `Q`. This is
the first step in the construction of approximations by the class that `P` generates under
coproducts and further operations.
-/

public section

universe v u

namespace CategoryTheory.ObjectProperty

open Limits

variable {C : Type u} [Category.{v} C]

/-- Every object `M` receives a morphism from a small coproduct of objects of an essentially small
class `P`, through which all morphisms from objects of `P` to `M` factor. -/
theorem exists_sigma_desc_factors (P : ObjectProperty C) [ObjectProperty.EssentiallySmall.{v} P]
    [HasCoproducts.{v} C] (M : C) :
    ∃ (J : Type v) (K : J → C) (f : ∀ j, K j ⟶ M), (∀ j, P (K j)) ∧
      ∀ Y, P Y → ∀ g : Y ⟶ M, ∃ t : Y ⟶ ∐ K, t ≫ Sigma.desc f = g := by
  obtain ⟨Q, _, hQP, hPQ⟩ := EssentiallySmall.exists_small_le.{v} P
  obtain ⟨I, K, rfl⟩ := Small.exists_eq_ofObj.{v} Q
  refine ⟨Σ i, K i ⟶ M, fun j ↦ K j.1, fun j ↦ j.2, fun j ↦ hQP _ ⟨j.1⟩, fun Y hY g ↦ ?_⟩
  obtain ⟨_, ⟨i⟩, ⟨e⟩⟩ := hPQ Y hY
  exact ⟨e.hom ≫ Sigma.ι (fun j : Σ i, K i ⟶ M ↦ K j.1) ⟨i, e.inv ≫ g⟩, by simp⟩

end CategoryTheory.ObjectProperty
