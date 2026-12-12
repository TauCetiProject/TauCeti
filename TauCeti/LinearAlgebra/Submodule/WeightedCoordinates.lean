/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Dimension bounds from weighted coordinates

If every nonzero vector in the subspace at depth `d` has a nonzero coordinate of weight at
least `d`, restriction to those coordinates is injective. Summing the resulting dimension
bounds over positive depths charges each coordinate at most its natural-number weight.
-/

public section

open Finset Module

namespace Submodule

/-- The sum of the dimensions at positive thresholds is bounded by the total natural-number
weight of the coordinates, provided every nonzero vector at a threshold has a nonzero
coordinate meeting that threshold. The subspaces need not be nested. -/
theorem sum_finrank_le_sum_of_exists_coord {R ι : Type*} [Ring R] [StrongRankCondition R]
    [Fintype ι] (U : ℕ → Submodule R (ι → R)) (w : ι → ℕ) (M : ℕ)
    (h : ∀ d ∈ range M, ∀ x ∈ U (d + 1), x ≠ 0 → ∃ i, x i ≠ 0 ∧ d < w i) :
    ∑ d ∈ range M, finrank R (U (d + 1)) ≤ ∑ i, w i := by
  classical
  have hrank (d : ℕ) (hd : d ∈ range M) :
      finrank R (U (d + 1)) ≤ #{i : ι | d < w i} := by
    let I := (univ : Finset ι).filter fun i ↦ d < w i
    let f : U (d + 1) →ₗ[R] (I → R) := (LinearMap.funLeft R R Subtype.val) ∘ₗ (U (d + 1)).subtype
    have hf : Function.Injective f := by
      apply LinearMap.ker_eq_bot.mp
      rw [LinearMap.ker_eq_bot']
      intro x hx
      by_contra hx₀
      have hx' : (x : ι → R) ≠ 0 := by simpa using hx₀
      obtain ⟨i, hxi, hi⟩ := h d hd x x.property hx'
      refine hxi ?_
      simpa only [f, LinearMap.comp_apply, LinearMap.funLeft_apply, Submodule.subtype_apply,
        Pi.zero_apply] using congrFun hx ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    simpa [I, Fintype.card_subtype] using f.finrank_le_finrank_of_injective hf
  calc
    _ ≤ ∑ d ∈ range M, #{i : ι | d < w i} := sum_le_sum hrank
    _ = ∑ d ∈ range M, ∑ i, if d < w i then 1 else 0 :=
      sum_congr rfl fun d _ ↦ (sum_boole (R := ℕ) (fun i ↦ d < w i) univ).symm
    _ = ∑ i, #{d ∈ range M | d < w i} := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ ↦ sum_boole (fun d ↦ d < w i) (range M)
    _ ≤ _ := sum_le_sum fun i _ ↦
      (card_le_card (t := range (w i)) fun _ hd ↦ mem_range.mpr (mem_filter.mp hd).2).trans_eq
        (card_range _)

end Submodule
