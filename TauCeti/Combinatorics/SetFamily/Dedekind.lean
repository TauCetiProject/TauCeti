/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.UpperLower
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finset.Slice

/-!
# Dedekind numbers

The Dedekind number `dedekind n` counts monotone Boolean functions on the subsets of an
`n`-element set. Taking the true set identifies these functions with up-sets; taking its minimal
elements identifies them with antichains. The equivalences here give both counting formulas.

Every subfamily of a fixed cardinality level is an antichain, giving the lower bound
`2 ^ n.choose (n / 2) ≤ dedekind n` in Hansel's inequality.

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

/-- A monotone Boolean function corresponds to the antichain of minimal sets where it is true.
The inverse is true on precisely the sets containing a member of the antichain. -/
noncomputable def dedekindAntichainEquiv (n : ℕ) :
    {f : Finset (Fin n) → Bool // Monotone f} ≃
      {A : Finset (Finset (Fin n)) // IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n)))} :=
  ((monotoneBoolEquivUpperSet _).trans (upperSetEquivAntichains _)).trans
    (Fintype.finsetEquivSet.subtypeEquiv
      (p := fun A : Finset (Finset (Fin n)) ↦ IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n))))
      (q := fun A : Set (Finset (Fin n)) ↦ IsAntichain (· ≤ ·) A)
      (fun A ↦ by rw [Fintype.finsetEquivSet_apply])).symm

/-- The minimal true sets are exactly the members of the corresponding antichain. -/
@[simp] theorem mem_dedekindAntichainEquiv (n : ℕ)
    (f : {f : Finset (Fin n) → Bool // Monotone f}) (s : Finset (Fin n)) :
    s ∈ (dedekindAntichainEquiv n f).val ↔ Minimal (fun s ↦ f.val s = true) s := by
  classical
  rw [dedekindAntichainEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_symm,
    Equiv.subtypeEquiv_apply]
  simp

/-- The function associated to an antichain is true exactly above that antichain. -/
@[simp] theorem dedekindAntichainEquiv_symm_apply (n : ℕ)
    (A : {A : Finset (Finset (Fin n)) // IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n)))})
    (s : Finset (Fin n)) :
    ((dedekindAntichainEquiv n).symm A).val s = true ↔ ∃ a ∈ A.val, a ⊆ s := by
  classical
  rw [dedekindAntichainEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.subtypeEquiv_apply]
  simp

/-- Dedekind numbers count antichains of subsets. -/
theorem dedekind_eq_card_antichains (n : ℕ) :
    dedekind n =
      Nat.card {A : Finset (Finset (Fin n)) // IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n)))} :=
  Nat.card_congr (dedekindAntichainEquiv n)

/-- Dedekind numbers count up-sets of the Boolean lattice. -/
theorem dedekind_eq_card_upperSet (n : ℕ) :
    dedekind n = Nat.card (UpperSet (Finset (Fin n))) :=
  Nat.card_congr (monotoneBoolEquivUpperSet _)

/-- Every subfamily of a cardinality level gives a distinct monotone Boolean function.
This proves the power-of-two lower bound at any level of the Boolean lattice. -/
theorem two_pow_choose_le_dedekind (n k : ℕ) : 2 ^ n.choose k ≤ dedekind n := by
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
theorem two_pow_middle_choose_le_dedekind (n : ℕ) :
    2 ^ n.choose (n / 2) ≤ dedekind n :=
  two_pow_choose_le_dedekind n (n / 2)

-- Use bounded quantifiers over the finset to compute antichain membership in the value proofs.
/-- Decidability of the antichain condition for a finite family of subsets of `Fin n`. -/
local instance decidableAntichainFinsetFin (n : ℕ) (A : Finset (Finset (Fin n))) :
    Decidable (IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n)))) :=
  decidable_of_iff (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ a ⊆ b)
    (by simp only [IsAntichain, Set.Pairwise, mem_coe, Pi.compl_apply]; rfl)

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

end TauCeti
