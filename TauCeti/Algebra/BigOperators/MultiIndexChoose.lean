/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Pi.Interval
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Sub.Prod
import TauCeti.Algebra.BigOperators.Pi

/-!
# The multi-index binomial coefficient

For multi-indices `α β : ι → ℕ` over a finite type, `TauCeti.multiIndexChoose α β` is the
binomial coefficient `(α choose β) = ∏ᵢ (αᵢ choose βᵢ)`. It vanishes unless `β ≤ α`
(`TauCeti.multiIndexChoose_eq_zero_of_not_le`) and satisfies Pascal's rule in each coordinate
(`TauCeti.multiIndexChoose_add_single`). Summed against an arbitrary family, Pascal's rule reads
`Σ_{β ≤ α + eᵢ} (α + eᵢ choose β) T β = Σ_{β ≤ α} (α choose β) (T (β + eᵢ) + T β)`
(`TauCeti.sum_Iic_add_single_multiIndexChoose`), the inductive step of multi-index Leibniz rules.
-/

public section

open Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The multi-index binomial coefficient `(α choose β) = ∏ᵢ (αᵢ choose βᵢ)`. -/
def multiIndexChoose (α β : ι → ℕ) : ℕ := ∏ i, (α i).choose (β i)

/-- The multi-index binomial coefficient is the product of the coordinate binomial coefficients. -/
theorem multiIndexChoose_def (α β : ι → ℕ) :
    multiIndexChoose α β = ∏ i, (α i).choose (β i) := by
  rw [multiIndexChoose]

/-- Choosing the zero multi-index gives `1`. -/
@[simp]
theorem multiIndexChoose_zero_right (α : ι → ℕ) : multiIndexChoose α 0 = 1 := by
  simp [multiIndexChoose]

/-- Choosing all of a multi-index gives `1`. -/
@[simp]
theorem multiIndexChoose_self (α : ι → ℕ) : multiIndexChoose α α = 1 := by
  simp [multiIndexChoose]

/-- The multi-index binomial coefficient vanishes unless `β ≤ α`. -/
theorem multiIndexChoose_eq_zero_of_not_le {α β : ι → ℕ} (h : ¬β ≤ α) :
    multiIndexChoose α β = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, α i < β i := by simpa [Pi.le_def] using h
  rw [multiIndexChoose]
  exact Finset.prod_eq_zero (mem_univ i) (Nat.choose_eq_zero_of_lt hi)

variable [DecidableEq ι]

/-- Pascal's rule in the `i`th coordinate: if `βᵢ > 0`, then
`(α + eᵢ choose β) = (α choose β − eᵢ) + (α choose β)`. -/
theorem multiIndexChoose_add_single_of_pos (α β : ι → ℕ) (i : ι) (hβ : 0 < β i) :
    multiIndexChoose (α + Pi.single i 1) β =
      multiIndexChoose α (β - Pi.single i 1) + multiIndexChoose α β := by
  simp only [multiIndexChoose, ← Finset.mul_prod_erase _ _ (mem_univ i), Pi.add_apply,
    Pi.sub_apply, Pi.single_eq_same, Nat.choose_succ_left _ _ hβ, add_mul]
  congr 2 <;> refine prod_congr rfl fun l hl ↦ ?_ <;>
    simp [Pi.single_eq_of_ne (ne_of_mem_erase hl)]

/-- Pascal's rule in the `i`th coordinate when `βᵢ = 0`: `(α + eᵢ choose β) = (α choose β)`. -/
theorem multiIndexChoose_add_single_of_eq_zero (α β : ι → ℕ) (i : ι) (hβ : β i = 0) :
    multiIndexChoose (α + Pi.single i 1) β = multiIndexChoose α β := by
  simp only [multiIndexChoose, ← Finset.mul_prod_erase _ _ (mem_univ i), Pi.add_apply, hβ,
    Nat.choose_zero_right, one_mul]
  refine prod_congr rfl fun l hl ↦ ?_
  simp [Pi.single_eq_of_ne (ne_of_mem_erase hl)]

/-- Pascal's rule in the `i`th coordinate:
`(α + eᵢ choose β) = [βᵢ > 0] (α choose β − eᵢ) + (α choose β)`. -/
theorem multiIndexChoose_add_single (α β : ι → ℕ) (i : ι) :
    multiIndexChoose (α + Pi.single i 1) β =
      (if 0 < β i then multiIndexChoose α (β - Pi.single i 1) else 0) + multiIndexChoose α β := by
  split_ifs with hβ
  · exact multiIndexChoose_add_single_of_pos α β i hβ
  · rw [zero_add, multiIndexChoose_add_single_of_eq_zero α β i (Nat.eq_zero_of_not_pos hβ)]

/-- Reindexing the second Pascal summand by `β ↦ β + eᵢ`. -/
private theorem sum_Iic_add_single_pascal {E : Type*} [AddCommMonoid E] (α : ι → ℕ) (i : ι)
    (f : (ι → ℕ) → E) :
    ∑ β ∈ Iic (α + Pi.single i 1),
        (if 0 < β i then multiIndexChoose α (β - Pi.single i 1) else 0) • f β =
      ∑ β ∈ Iic α, multiIndexChoose α β • f (β + Pi.single i 1) := by
  have hinj : Set.InjOn (fun β : ι → ℕ ↦ β + Pi.single i 1) (Iic α) :=
    fun _ _ _ _ h ↦ add_right_cancel h
  rw [← sum_subset (s₁ := (Iic α).image fun β ↦ β + Pi.single i 1), sum_image hinj]
  · exact sum_congr rfl fun β _ ↦ by simp
  · intro β hβ
    obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hβ
    exact mem_Iic.2 (add_le_add_left (mem_Iic.1 hγ) _)
  · intro β hβ hβ'
    split_ifs with hpos
    · obtain ⟨γ, rfl⟩ := Pi.exists_eq_add_single_one hpos
      exact absurd (mem_image.2 ⟨γ, mem_Iic.2 (le_of_add_le_add_right (mem_Iic.1 hβ)), rfl⟩) hβ'
    · simp

/-- Pascal's rule summed over multi-indices:
`Σ_{β ≤ α + eᵢ} (α + eᵢ choose β) T β = Σ_{β ≤ α} (α choose β) (T (β + eᵢ) + T β)`. -/
theorem sum_Iic_add_single_multiIndexChoose {E : Type*} [AddCommMonoid E] (α : ι → ℕ) (i : ι)
    (T : (ι → ℕ) → E) :
    ∑ β ∈ Iic (α + Pi.single i 1), multiIndexChoose (α + Pi.single i 1) β • T β =
      ∑ β ∈ Iic α, multiIndexChoose α β • (T (β + Pi.single i 1) + T β) := by
  simp only [multiIndexChoose_add_single, add_smul, sum_add_distrib, sum_Iic_add_single_pascal,
    smul_add]
  congr 1
  refine (Finset.sum_subset (fun β (hβ : β ∈ Iic α) ↦ mem_Iic.2 ((mem_Iic.1 hβ).trans le_self_add))
    fun β _ hβ ↦ ?_).symm
  rw [multiIndexChoose_eq_zero_of_not_le (mt mem_Iic.2 hβ), zero_smul]

end TauCeti
