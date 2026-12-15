/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.BigOperators.Fin

/-!
# Row perturbations of a lower triangular system

Substitution computes `x i` from an equation that involves only the entries `T i j` with `j ≤ i`.
If each of these equations holds after relative perturbations of its coefficients, then `x` solves
a perturbed system `(T + E) x = b` exactly, with `E` bounded entrywise by `T`.

## Main results

* `Matrix.IsLowerTriangular.exists_add_mulVec_eq_of_rows`: relative perturbations of absolute value
  at most `g i` in row `i` give `(T + E) x = b` with `|E i j| ≤ g i * |T i j|`.
-/

public section

namespace Matrix

/-- **Row perturbations of a lower triangular system.** If row `i` of `T x = b` holds after
multiplying `tᵢⱼ` by `1 + θᵢⱼ` (`j < i`) and `tᵢᵢ` by `1 + θ₀ᵢ`, all perturbations of absolute value
at most `g i`, then `(T + E) x = b` with `|eᵢⱼ| ≤ g i |tᵢⱼ|`. -/
theorem IsLowerTriangular.exists_add_mulVec_eq_of_rows {α : Type*} [CommRing α] [LinearOrder α]
    [IsOrderedRing α] {n : ℕ} {T : Matrix (Fin n) (Fin n) α} {b x g : Fin n → α}
    (hT : T.IsLowerTriangular)
    (h : ∀ i : Fin n, ∃ (θ₀ : α) (θ : Fin i → α), |θ₀| ≤ g i ∧ (∀ j, |θ j| ≤ g i) ∧
      T i i * x i * (1 + θ₀) = b i -
        ∑ j, T i (Fin.castLE i.isLt.le j) * x (Fin.castLE i.isLt.le j) * (1 + θ j)) :
    ∃ E : Matrix (Fin n) (Fin n) α, (T + E) *ᵥ x = b ∧ ∀ i j, |E i j| ≤ g i * |T i j| := by
  have hrow (i : Fin n) : ∃ φ : Fin n → α, (∀ j, |φ j| ≤ g i) ∧
      ∑ j, T i j * x j * (1 + φ j) = b i := by
    obtain ⟨θ₀, θ, hθ₀, hθ, heq⟩ := h i
    obtain ⟨φ, hφ, hsum⟩ := Fin.exists_abs_le_and_sum_mul_one_add_eq i
      (f := fun j ↦ T i j * x j) (fun j hj ↦ by rw [hT hj, zero_mul]) hθ hθ₀
    exact ⟨φ, hφ, by rw [hsum, heq, add_sub_cancel]⟩
  choose φ hφ hsum using hrow
  refine ⟨of fun i j ↦ T i j * φ i j, funext fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [← hsum i]
    simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.add_apply, of_apply]; ring
  · rw [of_apply, abs_mul, mul_comm (g i)]
    exact mul_le_mul_of_nonneg_left (hφ i j) (abs_nonneg _)

end Matrix
