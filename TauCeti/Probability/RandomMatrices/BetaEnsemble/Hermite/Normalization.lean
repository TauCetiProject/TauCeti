/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Probability.Distributions.BetaGas.PartitionFunction
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Determinantal

/-!
# Hermite beta Selberg normalization constant

This file defines the Mehta–Selberg candidate for the normalizing constant of the weight
`∏_{i<j} |xᵢ - xⱼ| ^ β * exp (-(c / 2) * ∑ᵢ xᵢ²)` on `Fin n → ℝ`. The integral identity is
not proved in general. The constant is identified with the existing Hermite beta partition
function when `n = 1`, for `n = 2` and positive `β`, and when `β = 2`.

## Main results

* `TauCeti.Probability.hermiteBetaSelbergConst`: the explicit Mehta–Selberg formula.
* `TauCeti.Probability.hermiteBetaPartition_one_eq_hermiteBetaSelbergConst`,
  `TauCeti.Probability.hermiteBetaPartition_two_particles_eq_hermiteBetaSelbergConst`, and
  `TauCeti.Probability.hermiteBetaPartition_beta_two_eq_hermiteBetaSelbergConst`: identifications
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
theorem hermiteBetaSelbergConst_one {β c : ℝ} (hβ : -2 < β) (hc : 0 ≤ c) :
    hermiteBetaSelbergConst β c 1 = Real.sqrt (2 * Real.pi / c) := by
  have hG : Real.Gamma (1 + β / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  unfold hermiteBetaSelbergConst
  simp only [Nat.cast_one, sub_self, mul_zero, zero_div, add_zero, Finset.Icc_self,
    Finset.prod_singleton, one_mul, div_self hG, mul_one]
  rw [Real.rpow_neg hc, Real.sqrt_eq_rpow, Real.div_rpow (by positivity) hc, one_div]
  ring

/-- At `n = 1`, the Hermite beta partition function matches the Mehta–Selberg constant for its
quadratic weight convention `c = β * n / 2`. -/
theorem hermiteBetaPartition_one_eq_hermiteBetaSelbergConst {β : ℝ} (hβ : 0 < β) :
    hermiteBetaPartition β 1 = hermiteBetaSelbergConst β (β * 1 / 2) 1 := by
  rw [hermiteBetaPartition_one, hermiteBetaSelbergConst_one (by linarith) (by positivity)]
  congr 1
  field_simp
  ring

/-- At `n = 2` and positive `β`, the Hermite beta partition function matches the Mehta–Selberg
constant with the quadratic weight convention `c = β * n / 2`. -/
theorem hermiteBetaPartition_two_particles_eq_hermiteBetaSelbergConst {β : ℝ} (hβ : 0 < β) :
    hermiteBetaPartition β 2 = hermiteBetaSelbergConst β (β * 2 / 2) 2 := by
  rw [← betaGasPartitionFunction_quadratic_eq_hermite,
    betaGasPartitionFunction_two_quadratic_eq hβ]
  have hdup := Real.Gamma_mul_Gamma_add_half ((β + 1) / 2)
  have hshift : (β + 1) / 2 + 1 / 2 = 1 + β / 2 := by ring
  have hdouble : 2 * ((β + 1) / 2) = 1 + β := by ring
  have hexp : 1 - (1 + β) = -β := by ring
  rw [hshift, hdouble] at hdup
  rw [hexp] at hdup
  have hGamma : 0 < Real.Gamma (1 + β / 2) :=
    Real.Gamma_pos_of_pos (by linarith)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpow : (2 : ℝ) ^ (-β) * 2 ^ β = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  have hratio :
      Real.Gamma (1 + β) / Real.Gamma (1 + β / 2) =
        2 ^ β * Real.Gamma ((β + 1) / 2) / Real.sqrt Real.pi := by
    apply (div_eq_div_iff hGamma.ne' hpi.ne').2
    calc
      Real.Gamma (1 + β) * Real.sqrt Real.pi =
          Real.Gamma (1 + β) * (2 ^ (-β) * 2 ^ β) * Real.sqrt Real.pi := by
            rw [hpow]
            ring
      _ = (Real.Gamma (1 + β) * 2 ^ (-β) * Real.sqrt Real.pi) * 2 ^ β := by ring
      _ = (Real.Gamma ((β + 1) / 2) * Real.Gamma (1 + β / 2)) * 2 ^ β := by
            rw [← hdup]
      _ = (2 ^ β * Real.Gamma ((β + 1) / 2)) * Real.Gamma (1 + β / 2) := by ring
  have hscale : -((2 : ℝ) / 2 + β * 2 * ((2 : ℝ) - 1) / 4) = -(β + 2) / 2 := by
    ring
  have hcoeff : (2 * Real.pi) ^ ((2 : ℝ) / 2) = 2 * Real.pi := by
    simp
  have hIcc : Finset.Icc 1 (2 : ℕ) = {1, 2} := by decide
  have hβscale : β * (2 : ℝ) / 2 = β := by ring
  unfold hermiteBetaSelbergConst
  rw [hβscale]
  push_cast
  rw [hscale, hcoeff, hIcc,
    Finset.prod_pair (by decide : (1 : ℕ) ≠ 2)]
  simp only [neg_add_rev, Nat.cast_one, one_mul, Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, mul_div_cancel_left₀]
  rw [hratio]
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2) β 1, Real.rpow_one]
  field_simp [hpi.ne']
  rw [Real.sq_sqrt Real.pi_pos.le]

/-- At `β = 2`, the Mehta–Selberg constant with `c = β * n / 2` is the existing Hermite beta
partition function. -/
theorem hermiteBetaPartition_beta_two_eq_hermiteBetaSelbergConst (n : ℕ) :
    hermiteBetaPartition 2 n = hermiteBetaSelbergConst 2 (2 * n / 2) n := by
  have hscale : (2 : ℝ) * n / 2 = n := by ring
  rw [hscale]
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
    have hpi : (2 * Real.pi) ^ ((n : ℝ) / 2) = Real.sqrt (2 * Real.pi) ^ n :=
      by rw [Real.rpow_div_two_eq_sqrt (x := 2 * Real.pi) n (by positivity),
        Real.rpow_natCast]
    have hpow :
        (n : ℝ) ^ (-((n : ℝ) ^ 2 / 2)) =
          (Real.sqrt (n : ℝ) ^ (n ^ 2))⁻¹ := by
      rw [Real.rpow_neg hn.le]
      rw [Real.rpow_div_two_eq_sqrt ((n : ℝ) ^ 2) hn.le]
      rw [← Real.rpow_natCast (Real.sqrt (n : ℝ)) (n ^ 2)]
      congr 1
      push_cast
      ring
    have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
    unfold hermiteBetaSelbergConst
    rw [hexp, hprod, hpi, hpow]
    field_simp [hsqrt]


end Probability

end TauCeti
