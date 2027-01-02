/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Chebyshev
public import TauCeti.Data.Matrix.DotProduct

/-!
# Entrywise bounds for matrix bilinear forms

For a real matrix `B`, an entrywise bound `|B p q| ≤ δ` bounds the bilinear form
`v ⬝ᵥ B *ᵥ w` by the `ℓ¹` norms of `v` and `w`, and hence the quadratic form
`ξ ⬝ᵥ B *ᵥ ξ` by `δ * #α * (ξ ⬝ᵥ ξ)`. The scalar Cauchy–Schwarz step is recorded
separately as `Matrix.sq_sum_abs_le_card_mul_dotProduct`.
-/

public section

open scoped Matrix

namespace Matrix

/-- Cauchy–Schwarz for the `ℓ¹` norm of a finite real vector. -/
theorem sq_sum_abs_le_card_mul_dotProduct {α : Type*} [Fintype α] (v : α → ℝ) :
    (∑ i, |v i|) ^ 2 ≤ (Fintype.card α : ℝ) * (v ⬝ᵥ v) := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |v i|)
  have h2 : ∑ i, |v i| ^ 2 = v ⬝ᵥ v := by
    rw [Matrix.dotProduct_self_eq_sum_sq]
    exact Finset.sum_congr rfl fun i _ => sq_abs (v i)
  calc (∑ i, |v i|) ^ 2 ≤ (Fintype.card α : ℝ) * ∑ i, |v i| ^ 2 := by simpa using h
    _ = (Fintype.card α : ℝ) * (v ⬝ᵥ v) := by rw [h2]

/-- An entrywise bound on a rectangular real matrix bounds its bilinear form by the `ℓ¹` norms
of its arguments. -/
theorem abs_dotProduct_mulVec_le_sum_abs {α β : Type*} [Fintype α] [Fintype β]
    {B : Matrix α β ℝ} {Λ : ℝ} (hB : ∀ p q, |B p q| ≤ Λ)
    (v : α → ℝ) (w : β → ℝ) :
    |v ⬝ᵥ (B *ᵥ w)| ≤ Λ * (∑ p, |v p|) * (∑ q, |w q|) := by
  have h := Matrix.abs_dotProduct_mulVec_le_of_abs_le B
    (B := Matrix.of (fun _ _ => Λ)) hB v w
  have hval : (fun p => |v p|) ⬝ᵥ
      (Matrix.of (fun _ _ => Λ) *ᵥ fun q => |w q|)
      = Λ * (∑ p, |v p|) * (∑ q, |w q|) := by
    rw [Matrix.of_const_mulVec]
    calc (fun p => |v p|) ⬝ᵥ (fun _ : α => Λ * ∑ q, |w q|)
        = (∑ p, |v p|) * (Λ * ∑ q, |w q|) := by
            simp [dotProduct, Finset.sum_mul]
      _ = Λ * (∑ p, |v p|) * (∑ q, |w q|) := by ring
  rw [hval] at h
  exact h

/-- An entrywise bound on a square real matrix bounds its quadratic form by the squared
Euclidean norm (with the cardinality loss from Cauchy–Schwarz). -/
theorem abs_dotProduct_mulVec_self_le_card {α : Type*} [Fintype α]
    {B : Matrix α α ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hB : ∀ p q, |B p q| ≤ δ)
    (ξ : α → ℝ) :
    |ξ ⬝ᵥ (B *ᵥ ξ)| ≤ δ * (Fintype.card α : ℝ) * (ξ ⬝ᵥ ξ) := by
  have h := abs_dotProduct_mulVec_le_sum_abs hB ξ ξ
  calc |ξ ⬝ᵥ (B *ᵥ ξ)| ≤ δ * (∑ p, |ξ p|) * (∑ q, |ξ q|) := h
    _ = δ * (∑ p, |ξ p|) ^ 2 := by ring
    _ ≤ δ * ((Fintype.card α : ℝ) * (ξ ⬝ᵥ ξ)) :=
        mul_le_mul_of_nonneg_left (sq_sum_abs_le_card_mul_dotProduct ξ) hδ
    _ = δ * (Fintype.card α : ℝ) * (ξ ⬝ᵥ ξ) := by ring

end Matrix
