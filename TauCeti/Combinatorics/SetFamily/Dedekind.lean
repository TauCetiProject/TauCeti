/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.UpperLower
public import TauCeti.Order.Antichain
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finset.Slice
import Mathlib.Data.Fintype.Pi
import TauCeti.Data.Finset.Option
import TauCeti.Order.SymmetricChainDecomposition.Hansel

/-!
# Dedekind numbers

The Dedekind number `dedekind n` counts monotone Boolean functions on the subsets of an
`n`-element set. Taking the true set identifies these functions with up-sets; taking its minimal
elements identifies them with antichains. The equivalences here give both counting formulas.

Every subfamily of a fixed cardinality level is an antichain, giving the lower bound
`2 ^ n.choose (n / 2) ≤ dedekind n` in Hansel's inequality. The upper bound
`dedekind n ≤ 3 ^ n.choose (n / 2)` is Hansel's counting argument applied to the Boolean
symmetric chain decomposition, whose `n.choose (n / 2)` chains have Hansel's complement property.
Together they give Hansel's theorem `TauCeti.dedekind_mem_Icc`.

Splitting the subsets of `Fin (n + 1)` according to whether they contain the new element shows
that a monotone Boolean function of `n + 1` variables is a pair `g ≤ h` of monotone Boolean
functions of `n` variables. The first values `2, 3, 6, 20, 168` are computed by evaluation, the
last of them through this recursion.

## References

* `FormalConjectures/Wikipedia/DedekindNumber.lean` in the formal-conjectures project:
  the definition of the Dedekind number as a count of monotone Boolean functions.
* G. Hansel, *Sur le nombre des fonctions booléennes monotones de n variables*,
  C. R. Acad. Sci. Paris Sér. A–B 262 (1966), A1088–A1090.
-/

public section

open Finset

namespace TauCeti

/-- The number of monotone Boolean functions on the subsets of an `n`-element set. -/
noncomputable def dedekind (n : ℕ) : ℕ :=
  Nat.card {f : Finset (Fin n) → Bool // Monotone f}

/-- Dedekind numbers count monotone Boolean functions. -/
theorem dedekind_def (n : ℕ) :
    dedekind n = Nat.card {f : Finset (Fin n) → Bool // Monotone f} := (rfl)

open Classical in
/-- A monotone Boolean function corresponds to the antichain of minimal sets where it is true.
The inverse is true on precisely the sets containing a member of the antichain. -/
noncomputable def monotoneBoolEquivAntichain (α : Type*) [Fintype α] :
    {f : Finset α → Bool // Monotone f} ≃
      {A : Finset (Finset α) // IsAntichain (· ⊆ ·) (A : Set (Finset α))} :=
  ((monotoneBoolEquivUpperSet _).trans (upperSetEquivAntichains _)).trans
    (Fintype.finsetEquivSet.subtypeEquiv
      (p := fun A : Finset (Finset α) ↦ IsAntichain (· ⊆ ·) (A : Set (Finset α)))
      (q := fun A : Set (Finset α) ↦ IsAntichain (· ⊆ ·) A)
      (fun A ↦ by rw [Fintype.finsetEquivSet_apply])).symm

/-- The minimal true sets are exactly the members of the corresponding antichain. -/
@[simp] theorem mem_monotoneBoolEquivAntichain (α : Type*) [Fintype α]
    (f : {f : Finset α → Bool // Monotone f}) (s : Finset α) :
    s ∈ (monotoneBoolEquivAntichain α f).val ↔ Minimal (fun s ↦ f.val s = true) s := by
  classical
  simp [monotoneBoolEquivAntichain]

/-- The function associated to an antichain is true exactly above that antichain. -/
@[simp] theorem monotoneBoolEquivAntichain_symm_apply_eq_true (α : Type*) [Fintype α]
    (A : {A : Finset (Finset α) // IsAntichain (· ⊆ ·) (A : Set (Finset α))})
    (s : Finset α) :
    ((monotoneBoolEquivAntichain α).symm A).val s = true ↔ ∃ a ∈ A.val, a ⊆ s := by
  classical
  simp [monotoneBoolEquivAntichain]

/-- The Dedekind number `dedekind (Fintype.card α)` counts the monotone Boolean functions on the
subsets of any finite type `α`. -/
theorem dedekind_card (α : Type*) [Fintype α] :
    dedekind (Fintype.card α) = Nat.card {f : Finset α → Bool // Monotone f} := by
  -- Relabel the subsets along `α ≃ Fin (Fintype.card α)`; this preserves inclusion both ways.
  let e := Fintype.equivFin α
  refine (Nat.card_congr (Equiv.subtypeEquiv (e.finsetCongr.arrowCongr (.refl Bool))
    fun f ↦ ⟨fun hf s t hst ↦ ?_, fun hf s t hst ↦ ?_⟩)).symm
  · simpa [Equiv.finsetCongr_symm, Equiv.finsetCongr_apply] using hf (map_subset_map.2 hst)
  · simpa [Equiv.finsetCongr_symm, Equiv.finsetCongr_apply, map_map] using
      hf (map_subset_map.2 hst : s.map e.toEmbedding ⊆ t.map e.toEmbedding)

/-- **Recursion for Dedekind numbers.** `dedekind (n + 1)` counts the pairs `g ≤ h` of monotone
Boolean functions of `n` variables: a monotone Boolean function of `n + 1` variables is `g` on the
subsets not containing the new variable and `h` on those containing it. -/
theorem dedekind_succ (n : ℕ) :
    dedekind (n + 1) = Nat.card {p : {g : Finset (Fin n) → Bool // Monotone g} ×
      {g : Finset (Fin n) → Bool // Monotone g} // p.1 ≤ p.2} := by
  simpa using (dedekind_card (Option (Fin n))).trans (Nat.card_congr monotoneOptionEquiv)

/-- Dedekind numbers count antichains of subsets. -/
theorem dedekind_eq_card_antichains (n : ℕ) :
    dedekind n =
      Nat.card {A : Finset (Finset (Fin n)) // IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n)))} :=
  Nat.card_congr (monotoneBoolEquivAntichain (Fin n))

/-- Dedekind numbers count up-sets of the Boolean lattice. -/
theorem dedekind_eq_card_upperSet (n : ℕ) :
    dedekind n = Nat.card (UpperSet (Finset (Fin n))) :=
  Nat.card_congr (monotoneBoolEquivUpperSet _)

/-- Every subfamily of a cardinality level gives a distinct monotone Boolean function.
This proves the power-of-two lower bound at any level of the Boolean lattice. -/
theorem two_pow_choose_le_dedekind' (n k : ℕ) : 2 ^ n.choose k ≤ dedekind n := by
  classical
  let L := (univ : Finset (Fin n)).powersetCard k
  let e : {A : Finset (Finset (Fin n)) // A ⊆ L} →
      {A : Finset (Finset (Fin n)) // IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n)))} :=
    fun A ↦ ⟨A.val, Set.Sized.isAntichain (r := k)
      (fun s hs ↦ (mem_powersetCard.1 (A.property hs)).2)⟩
  have hi : Function.Injective e := by
    intro A B h
    have hv := congrArg Subtype.val h
    exact Subtype.ext hv
  have h := Nat.card_le_card_of_injective e hi
  rw [← dedekind_eq_card_antichains] at h
  have hc : Nat.card {A : Finset (Finset (Fin n)) // A ⊆ L} = 2 ^ n.choose k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype L.powerset (by simp), card_powerset]
    simp [L]
  exact hc ▸ h

/-- The lower bound in Hansel's inequality for Dedekind numbers. -/
theorem two_pow_choose_le_dedekind (n : ℕ) :
    2 ^ n.choose (n / 2) ≤ dedekind n :=
  two_pow_choose_le_dedekind' n (n / 2)

/-- **Hansel's theorem**, upper bound: there are at most `3 ^ n.choose (n / 2)` monotone Boolean
functions of `n` variables. -/
theorem dedekind_le_three_pow_choose (n : ℕ) : dedekind n ≤ 3 ^ n.choose (n / 2) := by
  have hP := isSymmetricChainDecomposition_booleanDecomposition n
  rw [dedekind_def, ← card_parts_booleanDecomposition]
  refine (booleanDecomposition n).natCard_monotone_bool_le_three_pow_card_parts hP.isChain ?_
  intro c hc A hA B hB C hC hAB hBC hAB' hBC'
  have hcA := (booleanDecomposition n).part_eq_of_mem hc hA
  have h₁ := hP.covBy c hc A hA B hB hAB hAB'
  have h₂ := hP.covBy c hc B hB C hC hBC hBC'
  refine ⟨A ∪ (C \ B), subset_union_left, union_subset (h₁.le.trans h₂.le) sdiff_subset, ?_⟩
  have := h₁.card_part_booleanDecomposition_union_sdiff h₂ (hcA ▸ hB) (hcA ▸ hC)
  rw [hcA] at this
  omega

/-- **Hansel's theorem.** The number of monotone Boolean functions of `n` variables lies between
`2 ^ n.choose (n / 2)` and `3 ^ n.choose (n / 2)`. -/
theorem dedekind_mem_Icc (n : ℕ) :
    dedekind n ∈ Set.Icc (2 ^ n.choose (n / 2)) (3 ^ n.choose (n / 2)) :=
  ⟨two_pow_choose_le_dedekind n, dedekind_le_three_pow_choose n⟩

/-- The Dedekind number on zero variables is `2`. -/
@[simp] theorem dedekind_zero : dedekind 0 = 2 := by
  rw [dedekind_eq_card_antichains, Nat.card_eq_fintype_card]
  decide

/-- The Dedekind number on one variable is `3`. -/
@[simp] theorem dedekind_one : dedekind 1 = 3 := by
  rw [dedekind_eq_card_antichains, Nat.card_eq_fintype_card]
  decide

/-- The Dedekind number on two variables is `6`. -/
@[simp] theorem dedekind_two : dedekind 2 = 6 := by
  rw [dedekind_eq_card_antichains, Nat.card_eq_fintype_card]
  decide

/-- The Dedekind number on three variables is `20`. -/
@[simp] theorem dedekind_three : dedekind 3 = 20 := by
  rw [dedekind_eq_card_antichains, Nat.card_eq_fintype_card]
  decide

/-- The Dedekind number on four variables is `168`. -/
theorem dedekind_four : dedekind 4 = 168 := by
  rw [dedekind_succ, Nat.card_eq_fintype_card]
  decide +kernel

end TauCeti
