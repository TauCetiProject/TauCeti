/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Restriction.Difference
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Algebra.BigOperators.Pi
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Lattice bounds for restrictions of matrix coefficients

The uniform bounds for Friedrichs' scheme take two hypotheses on the lattice coefficients
`a : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ`: a bound `Λ` on the difference quotients of order at
most `r`, in the form `|(D₊^γ a)(j) ξ|² ≤ Λ² |ξ|²`, and the lattice Lipschitz bound
`⟪(a(j + eᵢ) − a(j − eᵢ)) ξ, ξ⟫ ≤ 2hL |ξ|²`. This file derives both from bounds on the
derivatives of the entries of a matrix coefficient `A` on `ℝⁿ`, uniformly in the mesh `h`:

* `dotProduct_self_fwdQuotFunPow_comp_gridPoint_mulVec_le`: if every entry of `A` is `C^r` with
  derivatives of order at most `r` bounded by `M`, then the restriction `a = A ∘ gridPoint h`
  satisfies `|(D₊^γ a)(j) ξ|² ≤ (N M)² |ξ|²` for `|γ| ≤ r`;
* `dotProduct_mulVec_sub_le_of_fwdQuotFun`: a bound `Λ` on the first difference quotients in
  direction `i` gives the lattice Lipschitz bound with `L = Λ`.

The ingredients are that difference quotients commute with taking an entry
(`fwdQuotFunPow_apply_apply`), and the bound `|B ξ|² ≤ (N M)² |ξ|²` for a matrix with entries
bounded by `M` (`dotProduct_self_mulVec_le_of_abs_le`).

Reference: F. John, *Partial Differential Equations*, 4th ed., Springer, 1982, Ch. 5 §3 (b).
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ}

/-! ### Entries of difference quotients -/

/-- An entry of an iterated forward difference quotient of a matrix-valued lattice function is the
difference quotient of that entry. -/
theorem fwdQuotFunPow_apply_apply (h : ℝ) (α : Fin n → ℕ)
    (a : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (j : Fin n → ℤ) (p q : Fin N) :
    fwdQuotFunPow h α a j p q = fwdQuotFunPow h α (fun j ↦ a j p q) j := by
  classical
  induction α using multiIndex_induction_add_single generalizing j with
  | zero => simp
  | add_single α i ih =>
    rw [fwdQuotFunPow_add_single, fwdQuotFunPow_add_single, fwdQuotFun_apply, fwdQuotFun_apply,
      ← ih, ← ih]
    simp

/-! ### Matrices with bounded entries -/

/-- A matrix whose entries are bounded by `M` in absolute value satisfies
`|B ξ|² ≤ (N M)² |ξ|²`. -/
theorem dotProduct_self_mulVec_le_of_abs_le {M : ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : ∀ p q, |B p q| ≤ M) (ξ : Fin N → ℝ) :
    (B *ᵥ ξ) ⬝ᵥ (B *ᵥ ξ) ≤ (N * M) ^ 2 * (ξ ⬝ᵥ ξ) := by
  have hrow (p : Fin N) : (B *ᵥ ξ) p * (B *ᵥ ξ) p ≤ N * M ^ 2 * (ξ ⬝ᵥ ξ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun q ↦ B p q) ξ
    have hsq : ∑ q, B p q ^ 2 ≤ N * M ^ 2 := by
      calc ∑ q, B p q ^ 2 ≤ ∑ _q : Fin N, M ^ 2 := Finset.sum_le_sum fun q _ ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hB p q) 2
        _ = N * M ^ 2 := by simp
    have hξ : ∑ q, ξ q ^ 2 = ξ ⬝ᵥ ξ := by simp [dotProduct, sq]
    calc (B *ᵥ ξ) p * (B *ᵥ ξ) p = (∑ q, B p q * ξ q) ^ 2 := by simp [mulVec, dotProduct, sq]
      _ ≤ (∑ q, B p q ^ 2) * ∑ q, ξ q ^ 2 := hcs
      _ ≤ N * M ^ 2 * (ξ ⬝ᵥ ξ) := by
        rw [hξ]
        exact mul_le_mul_of_nonneg_right hsq (dotProduct_self_nonneg ξ)
  calc (B *ᵥ ξ) ⬝ᵥ (B *ᵥ ξ) = ∑ p, (B *ᵥ ξ) p * (B *ᵥ ξ) p := rfl
    _ ≤ ∑ _p : Fin N, N * M ^ 2 * (ξ ⬝ᵥ ξ) := Finset.sum_le_sum fun p _ ↦ hrow p
    _ = (N * M) ^ 2 * (ξ ⬝ᵥ ξ) := by simp; ring

/-! ### Restrictions of matrix coefficients -/

/-- **Difference quotients of restricted coefficients.** If every entry of
`A : ℝⁿ → Matrix (Fin N) (Fin N) ℝ` is `C^r` and `‖iteratedFDeriv ℝ k (A · p q) x‖ ≤ M` for
`k ≤ r`, then for every mesh `h` and `|γ| ≤ r` the restriction `a = A ∘ gridPoint h` satisfies
`|(D₊^γ a)(j) ξ|² ≤ (N M)² |ξ|²`. -/
theorem dotProduct_self_fwdQuotFunPow_comp_gridPoint_mulVec_le {M : ℝ} {r : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ p q, ContDiff ℝ r fun x ↦ A x p q)
    (hM : ∀ p q, ∀ k ≤ r, ∀ x, ‖iteratedFDeriv ℝ k (fun x ↦ A x p q) x‖ ≤ M) (h : ℝ)
    {γ : Fin n → ℕ} (hγ : ∑ i, γ i ≤ r) (j : Fin n → ℤ) (ξ : Fin N → ℝ) :
    (fwdQuotFunPow h γ (A ∘ gridPoint h) j *ᵥ ξ) ⬝ᵥ (fwdQuotFunPow h γ (A ∘ gridPoint h) j *ᵥ ξ) ≤
      (N * M) ^ 2 * (ξ ⬝ᵥ ξ) := by
  refine dotProduct_self_mulVec_le_of_abs_le (fun p q ↦ ?_) ξ
  rw [fwdQuotFunPow_apply_apply, ← Real.norm_eq_abs]
  exact norm_fwdQuotFunPow_comp_gridPoint_le h γ ((hA p q).of_le (by exact_mod_cast hγ))
    (hM p q _ hγ) j

/-! ### The lattice Lipschitz bound -/

/-- **The lattice Lipschitz bound from first difference quotients.** For `h > 0` and `Λ ≥ 0`, if
the first difference quotients of `a` in direction `i` satisfy
`|(D₊ᵢ a)(j) ξ|² ≤ Λ² |ξ|²`, then `⟪(a(j + eᵢ) − a(j − eᵢ)) ξ, ξ⟫ ≤ 2hΛ |ξ|²`. -/
theorem dotProduct_mulVec_sub_le_of_fwdQuotFun {h Λ : ℝ} (hh : 0 < h) (hΛ : 0 ≤ Λ) {i : Fin n}
    {a : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    (ha : ∀ j (ξ : Fin N → ℝ), (fwdQuotFun h (Pi.single i 1) a j *ᵥ ξ) ⬝ᵥ
      (fwdQuotFun h (Pi.single i 1) a j *ᵥ ξ) ≤ Λ ^ 2 * (ξ ⬝ᵥ ξ))
    (j : Fin n → ℤ) (ξ : Fin N → ℝ) :
    ξ ⬝ᵥ ((a (j + Pi.single i 1) - a (j - Pi.single i 1)) *ᵥ ξ) ≤ 2 * h * Λ * (ξ ⬝ᵥ ξ) := by
  set D := fwdQuotFun h (Pi.single i 1) a
  have hD (k : Fin n → ℤ) : ξ ⬝ᵥ (D k *ᵥ ξ) ≤ Λ * (ξ ⬝ᵥ ξ) := by
    have hcs : (ξ ⬝ᵥ (D k *ᵥ ξ)) ^ 2 ≤ (ξ ⬝ᵥ ξ) * ((D k *ᵥ ξ) ⬝ᵥ (D k *ᵥ ξ)) := by
      simpa only [dotProduct, sq] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ξ (D k *ᵥ ξ)
    have hξ := dotProduct_self_nonneg ξ
    have : (ξ ⬝ᵥ (D k *ᵥ ξ)) ^ 2 ≤ (Λ * (ξ ⬝ᵥ ξ)) ^ 2 := by
      calc _ ≤ (ξ ⬝ᵥ ξ) * ((D k *ᵥ ξ) ⬝ᵥ (D k *ᵥ ξ)) := hcs
        _ ≤ (ξ ⬝ᵥ ξ) * (Λ ^ 2 * (ξ ⬝ᵥ ξ)) := mul_le_mul_of_nonneg_left (ha k ξ) hξ
        _ = (Λ * (ξ ⬝ᵥ ξ)) ^ 2 := by ring
    exact abs_le_of_sq_le_sq' this (by positivity) |>.2
  have hsplit : a (j + Pi.single i 1) - a (j - Pi.single i 1) =
      h • D j + h • D (j - Pi.single i 1) := by
    simp only [D, fwdQuotFun_apply, smul_smul, mul_inv_cancel₀ hh.ne', one_smul,
      sub_add_cancel]
    abel
  rw [hsplit, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hD j) hh.le
  have h2 := mul_le_mul_of_nonneg_left (hD (j - Pi.single i 1)) hh.le
  linarith

end TauCeti.SymmetricHyperbolic.LatticeGrid
