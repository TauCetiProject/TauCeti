/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Fin
public import TauCeti.Order.Fin.Interlacing

/-!
# Sums of interlacing sequences

If `η₀, …, ηₘ₋₁` interlaces `θ₀, …, θₙ₋₁` (`TauCeti.Interlaces`), then `θ_{i + (n - m)} ≤ ηᵢ`
for every `i < m`. Summed over the indices `i ≥ a`, this bounds the sum of the last `m - a` terms
of `θ` by the sum of the last `m - a` terms of `η`. For the sorted eigenvalues of a compression
`SᴴAS` of a Hermitian matrix `A`, this is the form in which Cauchy interlacing enters Hoffman's
bound on the chromatic number.

## Main statements

* `TauCeti.Interlaces.sum_filter_le_sum_filter`: if `η` interlaces `θ`, then
  `∑_{j < n, n + a ≤ j + m} θⱼ ≤ ∑_{i < m, a ≤ i} ηᵢ` for every `a : ℕ`.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Theorem 2.5.1, p. 26.
-/

public section

namespace TauCeti

open Finset

variable {α : Type*} [AddCommMonoid α] [Preorder α] [IsOrderedAddMonoid α] {m n : ℕ}
  {η : Fin m → α} {θ : Fin n → α}

/-- If `η` interlaces `θ`, then for every `a`, the sum of the terms `θⱼ` with `n + a ≤ j + m`
is at most the sum of the terms `ηᵢ` with `a ≤ i`: both sums have `m - a` terms (when `a ≤ m`),
and the lower interlacing bound `θ_{i + (n - m)} ≤ ηᵢ` compares them term by term. -/
theorem Interlaces.sum_filter_le_sum_filter (h : Interlaces η θ) (a : ℕ) :
    ∑ j ∈ univ.filter (fun j : Fin n ↦ n + a ≤ (j : ℕ) + m), θ j ≤
      ∑ i ∈ univ.filter (fun i : Fin m ↦ a ≤ (i : ℕ)), η i := by
  obtain ⟨hmn, -, hlow⟩ := interlaces_iff.mp h
  calc ∑ j ∈ univ.filter (fun j : Fin n ↦ n + a ≤ (j : ℕ) + m), θ j
      = ∑ i ∈ univ.filter (fun i : Fin m ↦ a ≤ (i : ℕ)),
          θ ⟨i + (n - m), by have := i.isLt; omega⟩ := by
        refine sum_bij' (fun j hj ↦ ⟨j - (n - m), by
            have := j.isLt
            simp only [mem_filter, mem_univ, true_and] at hj
            omega⟩) (fun i _ ↦ ⟨i + (n - m), by have := i.isLt; omega⟩) (fun j hx ↦ ?_)
          (fun i hx ↦ ?_) (fun j hx ↦ ?_) (fun i hx ↦ ?_) (fun j hx ↦ congrArg θ (Fin.ext ?_)) <;>
          simp only [mem_filter, mem_univ, true_and, Fin.ext_iff] at hx ⊢ <;> omega
    _ ≤ ∑ i ∈ univ.filter (fun i : Fin m ↦ a ≤ (i : ℕ)), η i :=
      sum_le_sum fun i _ ↦ hlow i _ rfl

end TauCeti
