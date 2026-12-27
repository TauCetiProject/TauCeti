/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Order.Preorder.Finite

/-!
# Linear independence from a family of separating linear forms

A family `v` is linearly independent when there are linear forms `f i` with `f i (v i)` right
regular and `f i (v j) = 0` for `i ≠ j` whenever `¬ κ j < κ i` for a ranking `κ` into a preorder
(`LinearIndependent.of_dual_eq_zero_of_not_lt_of_isRightRegular`). Over a ring without zero divisors
it is enough that `f i (v i) ≠ 0` (`LinearIndependent.of_dual_eq_zero_of_not_lt`). Specializing to
a constant ranking gives the diagonal criterion
`LinearIndependent.of_pairwise_dual_eq_zero_ne_zero`, which relaxes the normalization
`f i (v i) = 1` of Mathlib's `LinearIndependent.of_pairwise_dual_eq_zero_one`.

## Main results

* `LinearIndependent.of_dual_eq_zero_of_not_lt_of_isRightRegular`: linear independence from linear
  forms right regular on the diagonal and vanishing whenever `i ≠ j` and `¬ κ j < κ i` for a ranking
  `κ` into a preorder.
* `LinearIndependent.of_dual_eq_zero_of_not_lt`: the same for linear forms nonzero on the diagonal,
  over a ring without zero divisors.
* `LinearIndependent.of_pairwise_dual_eq_zero_ne_zero`: the diagonal specialization for pairwise
  vanishing linear forms.
-/

public section

open Module

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- If `v : ι → M` is a family of vectors, `f : ι → Dual R M` is a family of linear forms, and
`κ : ι → α` ranks the indices in a preorder such that `f i (v i)` is right regular and
`f i (v j) = 0` whenever `i ≠ j` and `¬ κ j < κ i`, then `v` is linearly independent. -/
theorem LinearIndependent.of_dual_eq_zero_of_not_lt_of_isRightRegular {α : Type*} [Preorder α]
    (v : ι → M) (f : ι → Dual R M) (κ : ι → α)
    (h₀ : ∀ i j, i ≠ j → ¬ κ j < κ i → f i (v j) = 0)
    (h₁ : ∀ i, IsRightRegular (f i (v i))) :
    LinearIndependent R v := by
  classical
  refine linearIndependent_iff'.mpr fun s g hrel ↦ ?_
  by_contra! hne
  let t : Finset ι := s.filter (fun j ↦ g j ≠ 0)
  have ht : t.Nonempty := by
    obtain ⟨j, hj, hgj⟩ := hne
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hgj⟩⟩
  obtain ⟨i, hit, himin⟩ := t.exists_minimalFor κ ht
  obtain ⟨his, hine⟩ := Finset.mem_filter.mp hit
  have h := congr(f i $hrel)
  rw [map_sum, map_zero, Finset.sum_eq_single i (fun j hjs hji ↦ ?_)
    (fun hi ↦ absurd his hi), map_smul, smul_eq_mul] at h
  · exact hine ((h₁ i).mul_right_eq_zero_iff.1 h)
  · by_cases hgj : g j = 0
    · simp [hgj]
    · have hjt : j ∈ t := Finset.mem_filter.mpr ⟨hjs, hgj⟩
      have hnotlt : ¬ κ j < κ i := fun hlt ↦ hlt.not_ge (himin hjt hlt.le)
      rw [map_smul, h₀ i j hji.symm hnotlt, smul_zero]

/-- If `v : ι → M` is a family of vectors, `f : ι → Dual R M` is a family of linear forms, and
`κ : ι → α` ranks the indices in a preorder such that `f i (v i) ≠ 0` and `f i (v j) = 0`
whenever `i ≠ j` and `¬ κ j < κ i`, then `v` is linearly independent over a ring without zero
divisors. -/
theorem LinearIndependent.of_dual_eq_zero_of_not_lt [NoZeroDivisors R] {α : Type*} [Preorder α]
    (v : ι → M) (f : ι → Dual R M) (κ : ι → α)
    (h₀ : ∀ i j, i ≠ j → ¬ κ j < κ i → f i (v j) = 0)
    (h₁ : ∀ i, f i (v i) ≠ 0) :
    LinearIndependent R v :=
  of_dual_eq_zero_of_not_lt_of_isRightRegular v f κ h₀ fun i ↦ (IsRegular.of_ne_zero (h₁ i)).right

/-- If `v : ι → M` is a family of vectors and there exists a family of linear forms
`f : ι → Dual R M` such that `f i (v j)` is `0` for `i ≠ j` and nonzero for `i = j`, then `v` is
linearly independent. -/
theorem LinearIndependent.of_pairwise_dual_eq_zero_ne_zero [NoZeroDivisors R] (v : ι → M)
    (f : ι → Dual R M)
    (h₀ : Pairwise fun i j ↦ f i (v j) = 0) (h₁ : ∀ i, f i (v i) ≠ 0) :
    LinearIndependent R v :=
  of_dual_eq_zero_of_not_lt v f (fun _ ↦ (0 : ℕ)) (fun _ _ hij _ ↦ h₀ hij) h₁
