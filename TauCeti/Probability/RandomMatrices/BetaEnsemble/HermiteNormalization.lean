/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Determinantal

/-!
# Hermite beta Selberg normalization constant

This file defines the Mehta–Selberg candidate for the normalizing constant of the weight
`∏_{i<j} |xᵢ - xⱼ| ^ β * exp (-(c / 2) * ∑ᵢ xᵢ²)` on `Fin n → ℝ`. The integral identity is
not proved in general. The constant is identified with the existing Hermite beta partition
function when `n = 1` and when `β = 2`.

## Main results

* `TauCeti.Probability.hermiteBetaSelbergConst`: the explicit Mehta–Selberg formula.
* `TauCeti.Probability.hermiteBetaPartition_one_eq_hermiteBetaSelbergConst` and
  `TauCeti.Probability.hermiteBetaPartition_two_eq_hermiteBetaSelbergConst`: identifications
  with the existing partition function.

## References

* P. J. Forrester, *Log-Gases and Random Matrices*, Princeton University Press, 2010, section 4.7.
-/

public section

noncomputable section

namespace TauCeti

namespace Probability

/-! ### Normalization constant -/

/-- The Mehta–Selberg candidate for the normalizing constant of the `n`-particle Hermite beta
weight `∏_{i<j} |xᵢ - xⱼ| ^ β * exp (-(c / 2) * ∑ᵢ xᵢ²)`:
`c ^ (-(n / 2 + β * n * (n - 1) / 4)) * (2 * π) ^ (n / 2) *
  ∏ j ∈ Finset.Icc 1 n, (Real.Gamma (1 + j * β / 2) / Real.Gamma (1 + β / 2))`.
The corresponding integral identity is not proved in general. -/
def hermiteBetaSelbergConst (β c : ℝ) (n : ℕ) : ℝ :=
  c ^ (-((n : ℝ) / 2 + β * n * ((n : ℝ) - 1) / 4)) * (2 * Real.pi) ^ ((n : ℝ) / 2) *
    ∏ j ∈ Finset.Icc 1 n, (Real.Gamma (1 + (j : ℝ) * β / 2) / Real.Gamma (1 + β / 2))

/-- Explicit formula for `hermiteBetaSelbergConst`. -/
theorem hermiteBetaSelbergConst_def (β c : ℝ) (n : ℕ) :
    hermiteBetaSelbergConst β c n =
      c ^ (-((n : ℝ) / 2 + β * n * ((n : ℝ) - 1) / 4)) * (2 * Real.pi) ^ ((n : ℝ) / 2) *
        ∏ j ∈ Finset.Icc 1 n, (Real.Gamma (1 + (j : ℝ) * β / 2) / Real.Gamma (1 + β / 2)) := by
  rfl

/-- The Mehta–Selberg constant is strictly positive for `0 ≤ β` and `c > 0`. -/
theorem hermiteBetaSelbergConst_pos {β c : ℝ} (hβ : 0 ≤ β) (hc : 0 < c) (n : ℕ) :
    0 < hermiteBetaSelbergConst β c n := by
  unfold hermiteBetaSelbergConst
  refine mul_pos (mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos (by positivity) _))
    (Finset.prod_pos fun j _ => div_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (by positivity)))

/-- At `n = 0`, the Mehta–Selberg constant is `1`. -/
@[simp]
theorem hermiteBetaSelbergConst_zero (β c : ℝ) : hermiteBetaSelbergConst β c 0 = 1 := by
  simp [hermiteBetaSelbergConst]

/-- At `n = 1`, the Mehta–Selberg constant is `√(2 * π / c)`. -/
@[simp]
theorem hermiteBetaSelbergConst_one {β c : ℝ} (hβ : -2 < β) (hc : 0 < c) :
    hermiteBetaSelbergConst β c 1 = Real.sqrt (2 * Real.pi / c) := by
  have hG : Real.Gamma (1 + β / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  unfold hermiteBetaSelbergConst
  simp only [Nat.cast_one, sub_self, mul_zero, zero_div, add_zero, Finset.Icc_self,
    Finset.prod_singleton, one_mul, div_self hG, mul_one]
  rw [Real.rpow_neg hc.le, Real.sqrt_eq_rpow, Real.div_rpow (by positivity) hc.le, one_div]
  ring

/-- At `n = 1`, the Hermite beta partition function matches the Mehta–Selberg constant for its
quadratic weight convention `c = β / 2`. -/
theorem hermiteBetaPartition_one_eq_hermiteBetaSelbergConst {β : ℝ} (hβ : 0 < β) :
    hermiteBetaPartition β 1 = hermiteBetaSelbergConst β (β / 2) 1 := by
  rw [hermiteBetaPartition_one, hermiteBetaSelbergConst_one (by linarith) (by linarith)]
  congr 1
  field_simp
  norm_num

/-- The two-particle Mehta–Selberg constant with its Vandermonde factor expanded. -/
theorem hermiteBetaSelbergConst_two (β c : ℝ) (hβ : -2 < β) :
    hermiteBetaSelbergConst β c 2 =
      c ^ (-(1 + β / 2)) * (2 * Real.pi) * (Real.Gamma (1 + β) / Real.Gamma (1 + β / 2)) := by
  have hG : Real.Gamma (1 + β / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  unfold hermiteBetaSelbergConst
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2)]
  push_cast
  have hexp : -((2 : ℝ) / 2 + β * 2 * ((2 : ℝ) - 1) / 4) = -(1 + β / 2) := by ring
  rw [hexp]
  norm_num
  simp [hG]

/-- Concrete GUE check (`β = 2`, `c = 2`, `n = 2`): the Mehta–Selberg constant is `π`. -/
@[simp]
theorem hermiteBetaSelbergConst_two_two_two :
    hermiteBetaSelbergConst 2 2 2 = Real.pi := by
  rw [hermiteBetaSelbergConst_two 2 2 (by norm_num)]
  norm_num [Real.Gamma_nat_eq_factorial, Real.rpow_intCast]
  ring

/-- Concrete GOE check (`β = 1`, `c = 1`, `n = 2`): the Mehta–Selberg constant is `4 * √π`. -/
@[simp]
theorem hermiteBetaSelbergConst_one_one_two :
    hermiteBetaSelbergConst 1 1 2 = 4 * Real.sqrt Real.pi := by
  rw [hermiteBetaSelbergConst_two 1 1 (by norm_num)]
  have hG32 : Real.Gamma (1 + (1 : ℝ) / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [add_comm, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hG2 : Real.Gamma (1 + (1 : ℝ)) = 1 := by
    norm_num [Real.Gamma_nat_eq_factorial]
  rw [hG32, hG2]
  norm_num [Real.one_rpow]
  field_simp
  nlinarith [Real.mul_self_sqrt Real.pi_pos.le]

/-- At `β = 2`, the Mehta–Selberg constant with `c = n` is the existing Hermite beta partition
function. -/
theorem hermiteBetaPartition_two_eq_hermiteBetaSelbergConst (n : ℕ) :
    hermiteBetaPartition 2 n = hermiteBetaSelbergConst 2 n n := by
  rw [hermiteBetaPartition_two]
  by_cases hn0 : n = 0
  · subst n
    simp [hermiteBetaSelbergConst]
  · have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hGamma (j : ℕ) :
      Real.Gamma (1 + (j : ℝ) * 2 / 2) = (Nat.factorial j : ℝ) := by
        rw [show 1 + (j : ℝ) * 2 / 2 = (j : ℝ) + 1 by ring,
          Real.Gamma_nat_eq_factorial]
    have hG : Real.Gamma (1 + (2 : ℝ) / 2) = 1 := by
      norm_num [Real.Gamma_nat_eq_factorial]
    have hprod :
        ∏ j ∈ Finset.Icc 1 n,
          (Real.Gamma (1 + (j : ℝ) * 2 / 2) / Real.Gamma (1 + (2 : ℝ) / 2)) =
            (n.superFactorial : ℝ) := by
      simp_rw [hGamma, hG, div_one]
      exact_mod_cast Nat.prod_Icc_factorial n
    have hexp :
        -((n : ℝ) / 2 + 2 * n * ((n : ℝ) - 1) / 4) = -((n : ℝ) ^ 2 / 2) := by
      ring
    have hpi : (2 * Real.pi) ^ ((n : ℝ) / 2) = Real.sqrt (2 * Real.pi) ^ n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity) (1 / 2) n]
      congr 1
      ring
    have hpow :
        (n : ℝ) ^ (-((n : ℝ) ^ 2 / 2)) =
          (Real.sqrt (n : ℝ) ^ (n ^ 2))⁻¹ := by
      rw [Real.rpow_neg hn.le]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hn.le (1 / 2) (n ^ 2)]
      congr 1
      push_cast
      ring
    have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
    unfold hermiteBetaSelbergConst
    rw [hexp, hprod, hpi, hpow]
    field_simp [hsqrt]


end Probability

end TauCeti
