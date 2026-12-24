/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.Basic

/-!
# The operators raising a vertex

For `j : Fin k`, the operator `SimplexCategory.bump j : ⦋k⦌ ⟶ ⦋k⦌` sends the vertex `j` to `j + 1`
and fixes all the other vertices. It is the composite of the degeneracy identifying `j` and `j + 1`
with the face omitting `j`. Thus a `k`-simplex of a simplicial set is fixed by `bump j` if and only
if it is the degeneracy of a `(k - 1)`-simplex identifying the vertices `j` and `j + 1`.

## Main definitions

* `SimplexCategory.bump j`: the operator sending `j` to `j + 1`.

## Main results

* `SimplexCategory.exists_bump_comp_eq`: an operator `⦋k⦌ ⟶ ⦋m⦌` with `m < k` absorbs some `bump j`.
* `SimplexCategory.bump_comp_bump_self`, `SimplexCategory.bump_comp_bump_comp_bump`: the operators
  `bump j` are idempotent, and they satisfy `bump l ≫ bump j ≫ bump l = bump j ≫ bump l` for
  `j < l`.
-/

public section

open CategoryTheory Simplicial

namespace SimplexCategory

variable {k m : ℕ}

/-- The operator `⦋k⦌ ⟶ ⦋k⦌` sending the vertex `j` to `j + 1` and fixing the other vertices. -/
def bump : {k : ℕ} → Fin k → (⦋k⦌ ⟶ ⦋k⦌)
  | 0, j => j.elim0
  | _ + 1, j => σ j ≫ δ j.castSucc

/-- For `j : Fin (k + 1)`, `bump j` is the degeneracy `σ j` followed by the face `δ j.castSucc`. -/
lemma bump_succ (j : Fin (k + 1)) : bump j = σ j ≫ δ j.castSucc := (rfl)

/-- The operator `bump j` sends the vertex `j` to `j + 1` and fixes the other vertices. -/
@[simp]
lemma bump_apply (j : Fin k) (x : Fin (k + 1)) :
    bump j x = if x = j.castSucc then j.succ else x := by
  cases k with
  | zero => exact j.elim0
  | succ n =>
    rw [bump_succ, ConcreteCategory.comp_apply, σ_apply, δ_apply]
    split_ifs with h
    · subst x
      simp
    · exact Fin.succAbove_predAbove h

/-- The vertex `j` is not a value of `bump j`. -/
lemma not_surjective_bump (j : Fin k) : ¬ Function.Surjective (bump j) := fun h ↦ by
  obtain ⟨x, hx⟩ := h j.castSucc
  rw [bump_apply] at hx
  split_ifs at hx with h
  · exact (Fin.castSucc_lt_succ (i := j)).ne' hx
  · exact h hx

/-- An operator `⦋k⦌ ⟶ ⦋m⦌` with `m < k` identifies two consecutive vertices `j` and `j + 1`, so
that it is unchanged by `bump j`. -/
lemma exists_bump_comp_eq (h : m < k) (v : ⦋k⦌ ⟶ ⦋m⦌) : ∃ j, bump j ≫ v = v := by
  obtain _ | k := k
  · omega
  have hv : ¬ Function.Injective v.toOrderHom := by
    intro hv
    have := Fintype.card_le_of_injective _ hv
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨j, v', rfl⟩ := eq_σ_comp_of_not_injective v hv
  exact ⟨j, by simp [bump, Category.assoc, δ_comp_σ_self_assoc]⟩

/-- The operator `bump j` is idempotent. -/
@[reassoc (attr := simp)]
lemma bump_comp_bump_self (j : Fin k) : bump j ≫ bump j = bump j := by
  cases k with
  | zero => exact j.elim0
  | succ n => simp [bump, Category.assoc, δ_comp_σ_self_assoc]

/-- The relation between the operators raising two different vertices. -/
lemma bump_comp_bump_comp_bump {j l : Fin k} (h : j < l) :
    bump l ≫ bump j ≫ bump l = bump j ≫ bump l := by
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  simp only [ConcreteCategory.comp_apply, bump_apply]
  split_ifs <;> simp_all [Fin.ext_iff]; omega

/-- The last vertex is fixed by `bump j`. -/
lemma const_last_comp_bump (j : Fin k) :
    const ⦋0⦌ ⦋k⦌ (Fin.last k) ≫ bump j = const ⦋0⦌ ⦋k⦌ (Fin.last k) := by
  ext x : 3
  exact (bump_apply _ _).trans (ite_eq_right (Fin.castSucc_lt_last j).ne')

end SimplexCategory
