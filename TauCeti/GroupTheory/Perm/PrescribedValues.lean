/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype

/-!
# Counting permutations with prescribed values

For a finite type `α`, the number of permutations agreeing with a fixed permutation `σ₀` on a
finset `s` is `(Fintype.card α - s.card)!` (`Equiv.Perm.card_filter_forall_mem_eq`). More
generally, for any two injective maps `f g : ι → α` from a finite type `ι`, the number of
permutations sending each `f i` to `g i` is `(Fintype.card α - Fintype.card ι)!`
(`Equiv.Perm.card_filter_forall_apply_eq`), with the one-point specialization
`Equiv.Perm.card_filter_apply_eq`.
-/

public section

namespace Equiv.Perm

/-- The number of permutations of a finite type `α` agreeing with a fixed permutation `σ₀` on a
finset `s` is `(Fintype.card α - s.card)!`. -/
theorem card_filter_forall_mem_eq {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (σ₀ : Perm α) :
    (Finset.univ.filter fun σ : Perm α ↦ ∀ x ∈ s, σ x = σ₀ x).card =
      (Fintype.card α - s.card).factorial := by
  let e : {σ : Perm α // ∀ x ∈ s, σ x = σ₀ x} ≃ Perm {x : α // x ∉ s} :=
    ((Equiv.mulLeft σ₀⁻¹).subtypeEquiv fun σ ↦ by
      simp [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_eq]).trans
      (Perm.subtypeEquivSubtypePerm (· ∉ s)).symm
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_perm]
  congr 1
  simp

/-- The number of permutations of a finite type `α` sending each `f i` to `g i`, for injective
maps `f g : ι → α`, is `(Fintype.card α - Fintype.card ι)!`. -/
theorem card_filter_forall_apply_eq {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    {f g : ι → α} (hf : Function.Injective f) (hg : Function.Injective g) :
    (Finset.univ.filter fun σ : Perm α ↦ ∀ i, σ (f i) = g i).card =
      (Fintype.card α - Fintype.card ι).factorial := by
  obtain ⟨σ₀, hσ₀⟩ := Perm.exists_extending_pair f g hf hg
  have hfilt : (Finset.univ.filter fun σ : Perm α ↦ ∀ i, σ (f i) = g i) =
      Finset.univ.filter fun σ : Perm α ↦ ∀ x ∈ Finset.univ.image f, σ x = σ₀ x := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      forall_exists_index, forall_apply_eq_imp_iff]
    exact ⟨fun h i ↦ (h i).trans (hσ₀ i).symm, fun h i ↦ (h i).trans (hσ₀ i)⟩
  rw [hfilt, card_filter_forall_mem_eq, Finset.card_image_of_injective _ hf, Finset.card_univ]

/-- The number of permutations of a finite type `α` sending `x` to `y` is
`(Fintype.card α - 1)!`. -/
theorem card_filter_apply_eq {α : Type*} [Fintype α] [DecidableEq α] (x y : α) :
    (Finset.univ.filter fun σ : Perm α ↦ σ x = y).card =
      (Fintype.card α - 1).factorial := by
  simpa using card_filter_forall_mem_eq {x} (Equiv.swap x y)

end Equiv.Perm
