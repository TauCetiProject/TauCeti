/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Fourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination

/-!
# Checks: Fourier diagonalisation of the twisted Kasteleyn matrices

For type weights `(w₁, w₂, w₃)` (the Lean `w 0`, `w 1`, `w 2`):

* `n₁ = n₂ = 1`: the single twisted root of `z^1 = (−1)^c` is `(−1)^c`, so the product formula
  gives `det K_{ab} = w₃ + (−1)^a w₂ + (−1)^b w₁`, the entry of the `1 × 1` matrix, and the
  inverse formula gives `K_{ab}⁻¹ = (w₃ + (−1)^a w₂ + (−1)^b w₁)⁻¹` when this is nonzero.
* `n₁ = n₂ = 2`, unit weights, `a = b = 0`: the roots are `±1`, the eigenvalues `3, 1, 1, −1`,
  and their product is `det K₀₀ = −3`; for `a = 1`, `b = 0` the roots of `z² = −1` are `±i` and
  `(2 + i)(2 − i) · i · (−i) = 5 = det K₁₀`. The inverse formula gives
  `K₀₀⁻¹(B(0), W(0)) = (1/3 + 1 + 1 − 1)/4 = 1/3`, the average of the reciprocal eigenvalues.
* `n₁ = n₂ = 3`, unit weights, `a = b = 0`: at `z₁ = z₂ = e^{2πi/3}` the eigenvalue
  `1 + e^{2πi/3} + e^{−2πi/3}` vanishes, so `det K₀₀ = 0` although the torus has tilings.
-/

public section

open Complex Real

namespace TauCeti.Examples.TorusFourierChecks

open TauCeti

/-! ### The `1 × 1` torus -/

/-- On the `1 × 1` torus the product formula gives `w₃ + (−1)^a w₂ + (−1)^b w₁`. -/
example (w : Fin 3 → ℝ) (a b : Fin 2) :
    ((twistedKasteleyn 1 1 (fun e => w e.k) a b).det : ℂ) =
      w 2 + (-1) ^ (a : ℕ) * w 1 + (-1) ^ (b : ℕ) * w 0 := by
  rw [det_twistedKasteleyn_typeWeight, Fintype.prod_prod_type, Fin.prod_univ_one,
    Fin.prod_univ_one, twistedRoot_one_left, twistedRoot_one_left, ← inv_pow, inv_neg, inv_one]
  ring

/-! ### The `2 × 2` torus -/

/-- The twisted roots of `z² = 1` are `1` and `−1`. -/
theorem twistedRoot_two_zero (j : Fin 2) : twistedRoot 2 0 j = (-1) ^ (j : ℕ) := by
  rw [twistedRoot_def]
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, one_mul]
  rw [show 2 * (π : ℂ) * I / (2 : ℕ) = π * I by push_cast; ring, exp_pi_mul_I]

/-- The twisted roots of `z² = −1` are `i` and `−i`. -/
theorem twistedRoot_two_one (j : Fin 2) : twistedRoot 2 1 j = I * (-1) ^ (j : ℕ) := by
  rw [twistedRoot_def]
  congr 1
  · rw [show (π : ℂ) * I * ((1 : Fin 2) : ℕ) / (2 : ℕ) = π / 2 * I by
        simp only [Fin.val_one, Nat.cast_one]; push_cast; ring, Complex.exp_pi_div_two_mul_I]
  · rw [show 2 * (π : ℂ) * I / (2 : ℕ) = π * I by push_cast; ring, exp_pi_mul_I]

/-- **`n₁ = n₂ = 2`, unit weights: the eigenvalues `3, 1, 1, −1` multiply to `det K₀₀ = −3`.** -/
example : ((twistedKasteleyn 2 2 (fun _ => 1) 0 0).det : ℂ) = -3 := by
  refine (det_twistedKasteleyn_typeWeight (fun _ => (1 : ℝ)) 0 0).trans ?_
  rw [Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two, twistedRoot_two_zero]
  norm_num

/-- **`n₁ = n₂ = 2`, unit weights: `(2 + i)(2 − i) · i · (−i) = det K₁₀ = 5`.** -/
example : ((twistedKasteleyn 2 2 (fun _ => 1) 1 0).det : ℂ) = 5 := by
  refine (det_twistedKasteleyn_typeWeight (fun _ => (1 : ℝ)) 1 0).trans ?_
  rw [Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two, twistedRoot_two_zero, twistedRoot_two_one, Fin.val_zero,
    Fin.val_one, pow_zero, pow_one, ofReal_one, mul_one, inv_one]
  linear_combination (I ^ 2 - 5) * I_sq

/-- **`n₁ = n₂ = 2`, unit weights: `K₀₀⁻¹(B(0), W(0)) = (1/3 + 1 + 1 − 1)/4 = 1/3`**, the
average of the reciprocal eigenvalues. -/
example : ((twistedKasteleyn 2 2 (fun _ => 1) 0 0).map ((↑) : ℝ → ℂ))⁻¹ 0 0 = 1 / 3 := by
  refine (inv_twistedKasteleyn_typeWeight_apply (fun _ => (1 : ℝ)) 0 0 (fun j => ?_) 0 0).trans ?_
  · obtain ⟨j₁, j₂⟩ := j
    fin_cases j₁ <;> fin_cases j₂ <;> norm_num [twistedRoot_two_zero]
  · rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, twistedRoot_two_zero, twistedTorusCharacter_def]
    norm_num

/-! ### The `1 × 1` inverse -/

/-- On the `1 × 1` torus, `K_{ab}⁻¹ = (w₃ + (−1)^a w₂ + (−1)^b w₁)⁻¹` when this is nonzero. -/
example (w : Fin 3 → ℝ) (a b : Fin 2)
    (h : (w 2 : ℂ) + (-1) ^ (a : ℕ) * w 1 + (-1) ^ (b : ℕ) * w 0 ≠ 0) :
    ((twistedKasteleyn 1 1 (fun e => w e.k) a b).map ((↑) : ℝ → ℂ))⁻¹ 0 0 =
      ((w 2 : ℂ) + (-1) ^ (a : ℕ) * w 1 + (-1) ^ (b : ℕ) * w 0)⁻¹ := by
  have hev : ∀ j : Fin 1 × Fin 1,
      (w 2 : ℂ) + w 1 * twistedRoot 1 a j.1 + w 0 * (twistedRoot 1 b j.2)⁻¹ =
        (w 2 : ℂ) + (-1) ^ (a : ℕ) * w 1 + (-1) ^ (b : ℕ) * w 0 := fun j => by
    rw [twistedRoot_one_left, twistedRoot_one_left, ← inv_pow, inv_neg, inv_one]
    ring
  rw [inv_twistedKasteleyn_typeWeight_apply w a b (fun j => (hev j).symm ▸ h),
    Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one, hev]
  simp [twistedTorusCharacter_def]

/-! ### The `3 × 3` torus -/

/-- **`n₁ = n₂ = 3`, unit weights: `det K₀₀ = 0`**, because the eigenvalue
`1 + ζ + ζ⁻¹` at `z₁ = z₂ = ζ = e^{2πi/3}` vanishes. -/
example : (twistedKasteleyn 3 3 (fun _ => 1) 0 0).det = 0 := by
  have hζ := isPrimitiveRoot_exp 3 (by norm_num)
  set ζ := exp (2 * π * I / (3 : ℕ))
  have hroot : twistedRoot 3 0 1 = ζ := by
    simp [twistedRoot_zero_middle, ζ]
  have hsum : 1 + ζ + ζ ^ 2 = 0 := by
    have := hζ.geom_sum_eq_zero (by norm_num)
    simpa [Finset.sum_range_succ, add_assoc] using this
  have hinv : ζ⁻¹ = ζ ^ 2 := by
    exact (eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hζ.pow_eq_one])).symm
  have h := det_twistedKasteleyn_typeWeight (n₁ := 3) (n₂ := 3) (fun _ => (1 : ℝ)) 0 0
  rw [Finset.prod_eq_zero (Finset.mem_univ ((1, 1) : Fin 3 × Fin 3))
    (by simp only [hroot, hinv, ofReal_one, one_mul]; linear_combination hsum)] at h
  exact_mod_cast h

end TauCeti.Examples.TorusFourierChecks
