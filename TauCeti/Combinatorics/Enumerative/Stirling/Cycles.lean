/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Option

/-!
# Permutations counted by their number of cycles

The permutations of an `n`-element type with `k` cycles, fixed points counted, number `[n k]`,
the unsigned Stirling number of the first kind `Nat.stirlingFirst n k`.

The proof is by induction on the number of points, through Mathlib's decomposition
`Equiv.Perm.decomposeOption` of a permutation of `Option α` into the image of `none` and a
permutation of `α`. Inserting `none` as a fixed point adds one cycle; inserting it into a cycle
of `τ` keeps the number of cycles. This is the recurrence `Nat.stirlingFirst_succ_succ`.

## Main results

* `TauCeti.orbitCount_optionCongr`: `optionCongr τ` has one cycle more than `τ`.
* `TauCeti.orbitCount_swap_none_some_mul_optionCongr`: `swap none (some a) * optionCongr τ` has as
  many cycles as `τ`.
* `TauCeti.card_orbitCount_eq_stirlingFirst`: the permutations of an `n`-element type with `k`
  cycles number `Nat.stirlingFirst n k`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  Lemma 1.3.6.
* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison-Wesley, 1994,
  (6.8).
-/

public section

open Equiv

namespace TauCeti

variable {α : Type*}

/-- Adjoining `none` as a fixed point adds one cycle. -/
theorem orbitCount_optionCongr [Finite α] (τ : Perm α) :
    orbitCount (optionCongr τ) = orbitCount τ + 1 :=
  (orbitCount_add_one_eq_of_semiconj (f := some) (p := none) (Option.some_injective α)
    (fun _ ↦ Option.some_ne_none _) (fun _ hy ↦ Option.ne_none_iff_exists.1 hy)
    fun _ ↦ rfl).symm

/-- Inserting `none` into the cycle of `a` keeps the number of cycles. -/
theorem orbitCount_swap_none_some_mul_optionCongr [Finite α] [DecidableEq α] (a : α)
    (τ : Perm α) : orbitCount (swap none (some a) * optionCongr τ) = orbitCount τ := by
  have h := orbitCount_mul_swap_add_one (τ := optionCongr τ) (p := none) (a := some a) rfl
    (Option.some_ne_none a)
  rw [orbitCount_optionCongr, Nat.add_right_cancel_iff] at h
  rw [orbitCount_mul_comm, swap_comm, h]

/-- The number of permutations of `Option α` with `k + 1` cycles is the number of permutations of
`α` with `k` cycles plus `#α` times the number with `k + 1` cycles. -/
theorem card_orbitCount_option_succ [Fintype α] (k : ℕ) :
    Nat.card {σ : Perm (Option α) // orbitCount σ = k + 1} =
      Nat.card {τ : Perm α // orbitCount τ = k} +
        Fintype.card α * Nat.card {τ : Perm α // orbitCount τ = k + 1} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  -- Sum over the image `i` of `none` and the induced permutation `τ` of `α`.
  rw [← (Perm.decomposeOption (α := α)).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_option]
  simp only [Perm.decomposeOption_symm_apply, swap_self, ← Perm.one_def, one_mul,
    orbitCount_optionCongr,
    Nat.add_right_cancel_iff, orbitCount_swap_none_some_mul_optionCongr, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]

/-- **Permutations by number of cycles** (Stanley EC1, Lemma 1.3.6; Graham–Knuth–Patashnik
(6.8)): the permutations of an `n`-element type with `k` cycles, fixed points counted, number
`[n k]`. -/
theorem card_orbitCount_eq_stirlingFirst [Fintype α] (k : ℕ) :
    Nat.card {σ : Perm α // orbitCount σ = k} = Nat.stirlingFirst (Fintype.card α) k := by
  classical
  refine Fintype.induction_empty_option (P := fun α _ ↦ ∀ k,
    Nat.card {σ : Perm α // orbitCount σ = k} = Nat.stirlingFirst (Fintype.card α) k)
    (fun α β _ e ih k ↦ ?_) (fun k ↦ ?_) (fun α _ ih k ↦ ?_) α k
  · let := Fintype.ofEquiv β e.symm
    rw [← Fintype.card_congr e, ← ih k]
    exact Nat.card_congr ((e.permCongr.subtypeEquiv fun σ ↦ by
      rw [orbitCount_permCongr])).symm
  · rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun _ ↦ 0 = k) fun σ ↦ by
      rw [Subsingleton.elim σ 1, orbitCount_one, Nat.card_of_isEmpty])]
    cases k with
    | zero => simp
    | succ k => simp
  · rw [Fintype.card_option]
    cases k with
    | zero =>
      rw [Nat.stirlingFirst_succ_zero, Nat.card_eq_zero]
      exact Or.inl ⟨fun σ ↦ (Perm.orbitCount_pos σ.val).ne' σ.property⟩
    | succ k =>
      rw [card_orbitCount_option_succ, ih, ih, Nat.stirlingFirst_succ_succ, add_comm]

end TauCeti
