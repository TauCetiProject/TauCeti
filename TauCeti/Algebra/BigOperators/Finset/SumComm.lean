/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Powerset

/-!
# Exchanging nested products and sums

Mathlib exchanges two nested products (`Finset.prod_comm`) and cyclically permutes three
(`Finset.prod_comm_cycle`), with the additive versions `Finset.sum_comm` and
`Finset.sum_comm_cycle`. A fourfold sum over a box often has to be read with its last two
indices outside, for instance when the inner pair of indices labels one factor of a product of
coefficients and the outer pair the other: `Finset.prod_comm_pairs` and `Finset.sum_comm_pairs`
exchange the two pairs.

For a symmetric family of neighbourhoods `N : ι → Finset ι` (`j ∈ N i ↔ i ∈ N j`), exchanging the
two sums in `∑ i, ∑ j ∈ N i, f j` counts each `f j` once for every element of `N j`:
`Finset.sum_sum_eq_sum_card_nsmul_of_symm` and its multiplicative version
`Finset.prod_prod_eq_prod_pow_card_of_symm`.

A pair of an `n`-element subset `t` of `s` and an element `a ∈ s \ t` is the same as a pair of an
`n + 1`-element subset `u` and an element `a ∈ u`, with `t = u.erase a`:
`Finset.sum_powersetCard_sum_sdiff` and its multiplicative version
`Finset.prod_powersetCard_prod_sdiff`.
-/

public section

namespace Finset

/-- **Exchanging two pairs of nested products**: the outer pair of indices of a fourfold product
moves inside the inner pair. -/
@[to_additive /-- **Exchanging two pairs of nested sums**: the outer pair of indices of a fourfold
sum moves inside the inner pair. -/]
theorem prod_comm_pairs {α β γ δ M : Type*} [CommMonoid M] {s : Finset α} {t : Finset β}
    {u : Finset γ} {v : Finset δ} {f : α → β → γ → δ → M} :
    ∏ a ∈ s, ∏ b ∈ t, ∏ c ∈ u, ∏ d ∈ v, f a b c d =
      ∏ c ∈ u, ∏ d ∈ v, ∏ a ∈ s, ∏ b ∈ t, f a b c d := by
  rw [prod_comm_cycle]
  exact prod_congr rfl fun _ _ ↦ prod_comm_cycle

/-- For symmetric neighbourhoods `N`, the product of `f j` over `j ∈ N i` and then over all `i`
contains each `f j` once for every element of `N j`. -/
@[to_additive sum_sum_eq_sum_card_nsmul_of_symm /-- For symmetric neighbourhoods `N`, the sum of
`f j` over `j ∈ N i` and then over all `i` counts each `f j` once for every element of `N j`. -/]
theorem prod_prod_eq_prod_pow_card_of_symm {ι M : Type*} [Fintype ι] [CommMonoid M]
    {N : ι → Finset ι} (hN : ∀ i j, j ∈ N i ↔ i ∈ N j) (f : ι → M) :
    ∏ i, ∏ j ∈ N i, f j = ∏ j, f j ^ (N j).card := by
  rw [prod_comm' (t' := univ) (s' := N) fun i j ↦ by simp [hN i j]]
  simp

/-- A product over the `n`-element subsets `t` of `s` and the elements `a ∈ s \ t` is the product
over the `n + 1`-element subsets `u` and the elements `a ∈ u`, with `t = u.erase a`. -/
@[to_additive /-- A sum over the `n`-element subsets `t` of `s` and the elements `a ∈ s \ t` is the
sum over the `n + 1`-element subsets `u` and the elements `a ∈ u`, with `t = u.erase a`. -/]
theorem prod_powersetCard_prod_sdiff {ι M : Type*} [CommMonoid M] [DecidableEq ι]
    (s : Finset ι) (n : ℕ) (f : ι → Finset ι → M) :
    ∏ t ∈ s.powersetCard n, ∏ a ∈ s \ t, f a t =
      ∏ u ∈ s.powersetCard (n + 1), ∏ a ∈ u, f a (u.erase a) := by
  rw [prod_sigma', prod_sigma']
  refine prod_nbij' (fun p ↦ ⟨insert p.2 p.1, p.2⟩) (fun p ↦ ⟨p.1.erase p.2, p.2⟩)
      ?_ ?_ ?_ ?_ ?_ <;>
    rintro ⟨t, a⟩ h <;> simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
  · exact ⟨⟨insert_subset h.2.1 h.1.1, by rw [card_insert_of_notMem h.2.2, h.1.2]⟩,
      mem_insert_self _ _⟩
  · exact ⟨⟨(erase_subset _ _).trans h.1.1, by
      rw [card_erase_of_mem h.2, h.1.2, Nat.add_sub_cancel]⟩, h.1.1 h.2, notMem_erase _ _⟩
  · rw [erase_insert h.2.2]
  · rw [insert_erase h.2]
  · rw [erase_insert h.2.2]

end Finset
