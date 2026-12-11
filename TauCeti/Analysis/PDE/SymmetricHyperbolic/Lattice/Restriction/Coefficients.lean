/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Restriction.Difference
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Lattice bounds for restrictions of matrix coefficients

The uniform bounds for Friedrichs' scheme take two hypotheses on the lattice coefficients
`a : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ`: a bound `Λ` on the difference quotients of order at
most `r`, in the form `|(D₊^γ a)(j) ξ|² ≤ Λ² |ξ|²`, and the lattice Lipschitz bound
`⟪(a(j + eᵢ) − a(j − eᵢ)) ξ, ξ⟫ ≤ 2hL |ξ|²`. This file derives both from bounds on the
derivatives of the entries of a matrix coefficient `A` on `ℝⁿ`, uniformly in the mesh `h`:

* `dotProduct_self_fwdQuotFunPow_comp_gridPoint_mulVec_le`: if every entry of `A` is `C^|γ|`
  with derivatives of order `|γ|` bounded by `M`, then the restriction `a = A ∘ gridPoint h`
  satisfies `|(D₊^γ a)(j) ξ|² ≤ (N M)² |ξ|²`; applied to every `|γ| ≤ r`, this is the bound of
  order at most `r`;
* `dotProduct_sub_mulVec_le_of_fwdQuotFun`: a bound `Λ` on the first difference quotients in
  direction `i` gives the lattice Lipschitz bound with `L = Λ`.

The ingredients are that difference quotients commute with taking an entry
(`fwdQuotFunPow_apply_apply`), and the bound `|B ξ|² ≤ N² M² |ξ|²` for a matrix with entries
bounded by `M` (`Matrix.dotProduct_self_mulVec_le_of_abs_le`).

Reference: F. John, *Partial Differential Equations*, 4th ed., Springer, 1982, Ch. 5 §3 (b).
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ}

/-! ### Restrictions of matrix coefficients -/

/-- **Difference quotients of restricted coefficients.** If every entry of
`A : ℝⁿ → Matrix (Fin N) (Fin N) ℝ` is `C^|γ|` and `‖iteratedFDeriv ℝ |γ| (A · p q) x‖ ≤ M`,
then for every mesh `h` the restriction `a = A ∘ gridPoint h` satisfies
`|(D₊^γ a)(j) ξ|² ≤ (N M)² |ξ|²`. -/
theorem dotProduct_self_fwdQuotFunPow_comp_gridPoint_mulVec_le {M : ℝ} {γ : Fin n → ℕ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ p q, ContDiff ℝ ((∑ i, γ i : ℕ) : WithTop ℕ∞) fun x ↦ A x p q)
    (hM : ∀ p q x, ‖iteratedFDeriv ℝ (∑ i, γ i) (fun x ↦ A x p q) x‖ ≤ M) (h : ℝ)
    (j : Fin n → ℤ) (ξ : Fin N → ℝ) :
    (fwdQuotFunPow h γ (A ∘ gridPoint h) j *ᵥ ξ) ⬝ᵥ (fwdQuotFunPow h γ (A ∘ gridPoint h) j *ᵥ ξ) ≤
      (N * M) ^ 2 * (ξ ⬝ᵥ ξ) := by
  refine (dotProduct_self_mulVec_le_of_abs_le (M := M) (fun p q ↦ ?_) ξ).trans_eq ?_
  · rw [fwdQuotFunPow_apply_apply, ← Real.norm_eq_abs]
    exact norm_fwdQuotFunPow_comp_gridPoint_le h γ (hA p q) (hM p q) j
  · rw [Fintype.card_fin]
    ring

/-! ### The lattice Lipschitz bound -/

/-- **The lattice Lipschitz bound from first difference quotients.** For `h > 0` and `Λ ≥ 0`, if
the first difference quotients of `a` in direction `i` satisfy
`|(D₊ᵢ a)(j) ξ|² ≤ Λ² |ξ|²`, then `⟪(a(j + eᵢ) − a(j − eᵢ)) ξ, ξ⟫ ≤ 2hΛ |ξ|²`. -/
theorem dotProduct_sub_mulVec_le_of_fwdQuotFun {h Λ : ℝ} (hh : 0 < h) (hΛ : 0 ≤ Λ) {i : Fin n}
    {a : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    (ha : ∀ j (ξ : Fin N → ℝ), (fwdQuotFun h (Pi.single i 1) a j *ᵥ ξ) ⬝ᵥ
      (fwdQuotFun h (Pi.single i 1) a j *ᵥ ξ) ≤ Λ ^ 2 * (ξ ⬝ᵥ ξ))
    (j : Fin n → ℤ) (ξ : Fin N → ℝ) :
    ξ ⬝ᵥ ((a (j + Pi.single i 1) - a (j - Pi.single i 1)) *ᵥ ξ) ≤ 2 * h * Λ * (ξ ⬝ᵥ ξ) := by
  set D := fwdQuotFun h (Pi.single i 1) a
  have hD (k : Fin n → ℤ) : ξ ⬝ᵥ (D k *ᵥ ξ) ≤ Λ * (ξ ⬝ᵥ ξ) :=
    le_of_abs_le (abs_dotProduct_le_mul_dotProduct_self_of_dotProduct_self_le hΛ (ha k ξ))
  have hsplit : a (j + Pi.single i 1) - a (j - Pi.single i 1) =
      h • D j + h • D (j - Pi.single i 1) := by
    simp only [D, fwdQuotFun_apply, smul_smul, mul_inv_cancel₀ hh.ne', one_smul,
      sub_add_cancel]
    abel
  rw [hsplit]
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hD j) hh.le
  have h2 := mul_le_mul_of_nonneg_left (hD (j - Pi.single i 1)) hh.le
  linarith

end TauCeti.SymmetricHyperbolic.LatticeGrid
