/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Basic

/-!
# Simplicial identities on elements

For a simplicial object `X` of a concrete category, this file states simplicial identities for the
values of the faces `X.δ i` and degeneracies `X.σ i` on elements of the terms of `X`. For simplicial
sets, these are Mathlib's `SSet.δ_comp_δ_apply`, `SSet.δ_comp_σ_self_apply`,
`SSet.δ_comp_σ_succ_apply` and `SSet.δ_comp_σ_of_gt_apply`.

## Main results

* `CategoryTheory.SimplicialObject.δ_comp_δ_apply`: two faces commute, up to a shift of the index.
* `CategoryTheory.SimplicialObject.δ_comp_σ_self_apply` and
  `CategoryTheory.SimplicialObject.δ_comp_σ_succ_apply`: the faces `δᵢ` and `δᵢ₊₁` cancel the
  degeneracy `σᵢ`.
* `CategoryTheory.SimplicialObject.δ_comp_σ_of_gt_apply`: the other faces of index greater than that
  of the degeneracy commute with it, up to a shift of the index.
-/

public section

open Simplicial

namespace CategoryTheory.SimplicialObject

variable {C : Type*} [Category* C] {FC : C → C → Type*} {CC : C → Type*}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] (X : SimplicialObject C) {n : ℕ}

/-- The first simplicial identity `dᵢ dⱼ₊₁ = dⱼ dᵢ` for `i ≤ j`, on elements. -/
theorem δ_comp_δ_apply {i j : Fin (n + 2)} (H : i ≤ j) (x : ToType (X _⦋n + 2⦌)) :
    X.δ i (X.δ j.succ x) = X.δ j (X.δ i.castSucc x) := by
  rw [← ConcreteCategory.comp_apply, X.δ_comp_δ H, ConcreteCategory.comp_apply]

/-- The face `dᵢ` cancels the degeneracy `sᵢ`, on elements. -/
@[simp]
theorem δ_comp_σ_self_apply (i : Fin (n + 1)) (x : ToType (X _⦋n⦌)) :
    X.δ i.castSucc (X.σ i x) = x := by
  rw [← ConcreteCategory.comp_apply, X.δ_comp_σ_self, ConcreteCategory.id_apply]

/-- The face `dᵢ₊₁` cancels the degeneracy `sᵢ`, on elements. -/
@[simp]
theorem δ_comp_σ_succ_apply (i : Fin (n + 1)) (x : ToType (X _⦋n⦌)) :
    X.δ i.succ (X.σ i x) = x := by
  rw [← ConcreteCategory.comp_apply, X.δ_comp_σ_succ, ConcreteCategory.id_apply]

/-- The simplicial identity `dᵢ₊₁ sⱼ = sⱼ dᵢ` for `i > j`, on elements. -/
theorem δ_comp_σ_of_gt_apply {i : Fin (n + 2)} {j : Fin (n + 1)} (H : j.castSucc < i)
    (x : ToType (X _⦋n + 1⦌)) : X.δ i.succ (X.σ j.castSucc x) = X.σ j (X.δ i x) := by
  rw [← ConcreteCategory.comp_apply, X.δ_comp_σ_of_gt H, ConcreteCategory.comp_apply]

end CategoryTheory.SimplicialObject
