/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.PartialSum

/-!
# Prefix sums after deleting zero coordinates

An increasing selection of coordinates containing the support of a tuple preserves its
prefix sums up to reindexing. The new cut depends only on the selection, so one can
compare several tuples after deleting the same coordinates.
-/

public section

namespace TauCeti

/-- Each prefix of the selected coordinates sums to the corresponding prefix of the original
tuple if the omitted entries vanish. At or beyond the end, take the entire original tuple. -/
theorem prefixSum_comp_orderEmbedding {M : Type*} [AddCommMonoid M] {m n : ℕ}
    (e : Fin m ↪o Fin n) (k : ℕ) {x : Fin n → M} (hx : ∀ i ∉ Set.range e, x i = 0) :
    prefixSum k (x ∘ e) = prefixSum (if h : k < m then (e ⟨k, h⟩).val else n) x := by
  split
  next h =>
    simp only [prefixSum_def, Finset.sum_filter]
    refine Fintype.sum_of_injective e e.injective _ _ (fun j hj ↦ by simp [hx j hj]) ?_
    intro i
    have hlt : i.val < k ↔ (e i).val < (e ⟨k, h⟩).val :=
      (e.lt_iff_lt (a := i) (b := ⟨k, h⟩)).symm
    simp only [Function.comp_apply, hlt]
  next h =>
    rw [prefixSum_of_le (le_of_not_gt h), prefixSum_of_le le_rfl]
    exact Fintype.sum_of_injective e e.injective _ _ hx fun _ ↦ rfl

/-- A comparison of prefix differences survives deletion of coordinates where the two
tuples agree. In particular a difference in `{0, 1}` stays in that set. -/
theorem prefixSum_comp_orderEmbedding_sub_mem {G : Type*} [AddCommGroup G] {m n : ℕ}
    (e : Fin m ↪o Fin n) {x y : Fin n → G} (hxy : Set.EqOn x y (Set.range e)ᶜ)
    {s : Set G} (hs : ∀ k, prefixSum k x - prefixSum k y ∈ s) (k : ℕ) :
    prefixSum k (x ∘ e) - prefixSum k (y ∘ e) ∈ s := by
  have hzero : ∀ i ∉ Set.range e, (x - y) i = 0 := fun i hi ↦ by
    rw [Pi.sub_apply, hxy hi, sub_self]
  rw [← prefixSum_sub, ← Pi.sub_comp, prefixSum_comp_orderEmbedding e k hzero, prefixSum_sub]
  exact hs _

end TauCeti
