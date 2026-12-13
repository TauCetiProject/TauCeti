/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Jump.Basic

/-!
# A noncomputable subset of a computable set

Subset inclusion is not a reducibility: a subset of a computable set can be noncomputable. The
concrete example is the set `{2 * x | x ∈ K}` of doubles of the halting set `K = (∅ : Set ℕ).jump`,
which is a subset of the computable set of even numbers.

## Main statements

* `Set.not_computablePred_mem_image_two_mul`: if `A` is not computable, then neither is
  `(2 * ·) '' A`.
* `Set.computablePred_mem_setOf_even`: the set of even numbers is computable.
* `Set.exists_subset_computablePred_not_computablePred`: there are sets `A ⊆ B` of naturals with
  `B` computable and `A` not computable.
-/

public section

namespace Set

/-- If membership in `A` is not computable, then membership in the set `(2 * ·) '' A` of doubles
of elements of `A` is not computable. -/
theorem not_computablePred_mem_image_two_mul {A : Set ℕ} (hA : ¬ComputablePred (· ∈ A)) :
    ¬ComputablePred (· ∈ (2 * ·) '' A) := fun h =>
  hA <| ComputablePred.computable_of_manyOneReducible
    ⟨(2 * ·), Primrec.nat_double.to_comp, fun _ =>
      ((mul_right_injective₀ two_ne_zero).mem_set_image).symm⟩ h

/-- The set of even numbers is computable. -/
theorem computablePred_mem_setOf_even : ComputablePred (· ∈ {n : ℕ | Even n}) := by
  have h : PrimrecPred fun n : ℕ => n % 2 = 0 :=
    PrimrecRel.comp Primrec.eq (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)
  obtain ⟨_, h⟩ := (funext fun n => propext Nat.even_iff : (· ∈ {n : ℕ | Even n}) = _) ▸ h
  exact ⟨_, h.to_comp⟩

/-- The doubles of the elements of the halting set `(∅ : Set ℕ).jump` are a noncomputable subset
of the computable set of even numbers. -/
theorem image_two_mul_jump_empty_subset_setOf_even :
    (2 * ·) '' (∅ : Set ℕ).jump ⊆ {n : ℕ | Even n} := by
  rintro _ ⟨x, -, rfl⟩
  exact even_two_mul x

/-- **Subset inclusion is not a reducibility:** there are sets `A ⊆ B` of naturals such that `B`
is computable and `A` is not computable. -/
theorem exists_subset_computablePred_not_computablePred :
    ∃ A B : Set ℕ, A ⊆ B ∧ ComputablePred (· ∈ B) ∧ ¬ComputablePred (· ∈ A) :=
  ⟨_, _, image_two_mul_jump_empty_subset_setOf_even, computablePred_mem_setOf_even,
    not_computablePred_mem_image_two_mul (∅ : Set ℕ).not_computablePred_mem_jump⟩

end Set
