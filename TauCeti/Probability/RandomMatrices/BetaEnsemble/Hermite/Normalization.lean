/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.FractionalMoment
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.BetaGas.PartitionFunction
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Determinantal

/-!
# Hermite beta Selberg normalization constant

For `c > 0` and `β ≥ 0`, the Mehta–Selberg formula evaluates the integral of the weight
`∏_{i<j} |xᵢ - xⱼ| ^ β * exp (-(c / 2) * ∑ᵢ xᵢ²)` on `Fin n → ℝ`. The Lean definition is the
explicit Gamma-product expression for arbitrary real inputs `β` and `c`; this file proves its
identity with the existing partition function for `β = 2` at every particle count, for `n = 1`
for every `β`, and for `n = 2` when `β > 0`. It does not formalize the general integral identity.

## Main results

* `TauCeti.Probability.hermiteBetaSelbergConst`: the explicit Mehta–Selberg formula.
* `TauCeti.Probability.hermiteBetaPartition_beta_two_eq_hermiteBetaSelbergConst`: the β = 2
  identification with the existing partition function, for every particle count.
* `TauCeti.Probability.hermiteBetaPartition_one_eq_hermiteBetaSelbergConst`: the general-β,
  one-particle identity.
* `TauCeti.Probability.hermiteBetaPartition_two_particles_eq_hermiteBetaSelbergConst`: the
  general-β, two-particle identity for `β > 0`.

## References

* P. J. Forrester, *Log-Gases and Random Matrices*, Princeton University Press, 2010, section 4.7.
-/

public section

noncomputable section

namespace TauCeti

namespace Probability

/-! ### Normalization constant -/

/-- The explicit Gamma-product expression for the classical Mehta–Selberg normalizing constant
for the weight `∏_{i<j} |xᵢ - xⱼ| ^ β * exp (-(c / 2) * ∑ᵢ xᵢ²)`.
For `c > 0` and `β ≥ 0`, the classical integral of this weight is this constant. The Lean
definition accepts arbitrary real `β` and `c`:
`c ^ (-(n / 2 + β * n * (n - 1) / 4)) * (2 * π) ^ (n / 2) *
  ∏ j ∈ Finset.Icc 1 n, (Real.Gamma (1 + j * β / 2) / Real.Gamma (1 + β / 2))`.
At `β = 2` and `c = n` (the Hermite ensemble scaling `c = β * n / 2`), this agrees with
`hermiteBetaPartition 2 n`; see `hermiteBetaPartition_beta_two_eq_hermiteBetaSelbergConst`. -/
def hermiteBetaSelbergConst (β c : ℝ) (n : ℕ) : ℝ :=
  c ^ (-((n : ℝ) / 2 + β * n * ((n : ℝ) - 1) / 4)) * (2 * Real.pi) ^ ((n : ℝ) / 2) *
    ∏ j ∈ Finset.Icc 1 n, (Real.Gamma (1 + (j : ℝ) * β / 2) / Real.Gamma (1 + β / 2))

/-- Defining formula for `TauCeti.Probability.hermiteBetaSelbergConst`. -/
theorem hermiteBetaSelbergConst_def (β c : ℝ) (n : ℕ) :
    hermiteBetaSelbergConst β c n =
      c ^ (-((n : ℝ) / 2 + β * n * ((n : ℝ) - 1) / 4)) * (2 * Real.pi) ^ ((n : ℝ) / 2) *
        ∏ j ∈ Finset.Icc 1 n,
          (Real.Gamma (1 + (j : ℝ) * β / 2) / Real.Gamma (1 + β / 2)) := by
  unfold hermiteBetaSelbergConst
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

/-- At `n = 1`, the Mehta–Selberg constant is `√(2 * π / c)` when `β > -2`. -/
@[simp]
theorem hermiteBetaSelbergConst_one {β c : ℝ} (hβ : -2 < β) :
    hermiteBetaSelbergConst β c 1 = Real.sqrt (2 * Real.pi / c) := by
  have hG : Real.Gamma (1 + β / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  unfold hermiteBetaSelbergConst
  simp only [Nat.cast_one, sub_self, mul_zero, zero_div, add_zero, Finset.Icc_self,
    Finset.prod_singleton, one_mul, div_self hG, mul_one]
  by_cases hc : 0 ≤ c
  · rw [Real.rpow_neg hc, Real.sqrt_eq_rpow, Real.div_rpow (by positivity) hc, one_div]
    ring
  · have hcneg : c < 0 := lt_of_not_ge hc
    rw [Real.rpow_def_of_neg hcneg, Real.sqrt_eq_zero'.2
      (div_nonpos_of_nonneg_of_nonpos (by positivity) hcneg.le)]
    have hcos : Real.cos (-(1 / 2) * Real.pi) = 0 :=
      Real.cos_eq_zero_iff.mpr ⟨-1, by ring⟩
    rw [hcos]
    ring

/-- At `β = 2`, the Mehta–Selberg constant with `c = β * n / 2` is the existing Hermite beta
partition function. -/
theorem hermiteBetaPartition_beta_two_eq_hermiteBetaSelbergConst (n : ℕ) :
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
    have hpi : (2 * Real.pi) ^ ((n : ℝ) / 2) = Real.sqrt (2 * Real.pi) ^ n :=
      (Real.pow_sqrt_eq_rpow (by positivity : 0 ≤ 2 * Real.pi) n).symm
    have hpow :
        (n : ℝ) ^ (-((n : ℝ) ^ 2 / 2)) =
          (Real.sqrt (n : ℝ) ^ (n ^ 2))⁻¹ := by
      rw [Real.rpow_neg hn.le, Real.pow_sqrt_eq_rpow hn.le (n ^ 2), Nat.cast_pow]
    have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
    unfold hermiteBetaSelbergConst
    rw [hexp, hprod, hpi, hpow]
    field_simp [hsqrt]

/-- For every real `β`, the one-particle partition function equals the explicit Gamma-product
expression at `c = β / 2`. For `β > 0`, this is the classical one-particle normalization. -/
theorem hermiteBetaPartition_one_eq_hermiteBetaSelbergConst (β : ℝ) :
    hermiteBetaPartition β 1 = hermiteBetaSelbergConst β (β / 2) 1 := by
  by_cases hβ : 0 < β
  · rw [hermiteBetaPartition_one, hermiteBetaSelbergConst_one (by linarith : -2 < β)]
    congr 1
    ring
  · have hβ' : β ≤ 0 := le_of_not_gt hβ
    have hpow : (β / 2) ^ (-2⁻¹ : ℝ) = 0 := by
      rw [show (-2⁻¹ : ℝ) = -1 / 2 by norm_num, ← Real.inv_sqrt_eq_rpow,
        Real.sqrt_eq_zero'.2 (by linarith), inv_zero]
    rw [hermiteBetaPartition_one, Real.sqrt_eq_zero'.2
      (div_nonpos_of_nonneg_of_nonpos (by positivity) hβ')]
    simp [hermiteBetaSelbergConst, hpow]

/-- Gamma ratio in the two-particle normalization, from the duplication formula. -/
private theorem gamma_ratio_eq_of_duplication {β : ℝ} (hβ : 0 < β) :
    Real.Gamma (1 + β) / Real.Gamma (1 + β / 2) =
      2 ^ β * Real.Gamma ((β + 1) / 2) / Real.sqrt Real.pi := by
  have hGamma : 0 < Real.Gamma (1 + β / 2) :=
    Real.Gamma_pos_of_pos (by linarith)
  have hGamma1 : 0 < Real.Gamma (1 + β) :=
    Real.Gamma_pos_of_pos (by linarith)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hdup := Real.two_rpow_mul_Gamma_div_sqrt_pi_div_Gamma_add_one
    (q := β) (Real.Gamma_pos_of_pos (by linarith : 0 < β + 1)).ne'
  rw [show (β + 1 : ℝ) = 1 + β by ring,
    show β / 2 + 1 = 1 + β / 2 by ring] at hdup
  field_simp [hGamma1.ne', hGamma.ne', hpi.ne'] at hdup
  rw [show (1 + β) / 2 = (β + 1) / 2 by ring,
    show (2 + β) / 2 = 1 + β / 2 by ring,
    show -(β / 2 : ℝ) = -β / 2 by ring] at hdup
  have hdup' :
      2 ^ (β / 2) * Real.Gamma ((β + 1) / 2) * Real.Gamma (1 + β / 2) =
        2 ^ (-β / 2) * Real.sqrt Real.pi * Real.Gamma (1 + β) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hdup
  have hpow : (2 : ℝ) ^ (β / 2) * 2 ^ (β / 2) = 2 ^ β := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hpow' : (2 : ℝ) ^ (β / 2) * 2 ^ (-β / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show β / 2 + -β / 2 = 0 by ring, Real.rpow_zero]
  have hscaled :
      2 ^ β * Real.Gamma ((β + 1) / 2) * Real.Gamma (1 + β / 2) =
        Real.sqrt Real.pi * Real.Gamma (1 + β) := by
    calc
      _ = (2 ^ (β / 2) * 2 ^ (β / 2)) *
          Real.Gamma ((β + 1) / 2) * Real.Gamma (1 + β / 2) := by rw [hpow]
      _ = 2 ^ (β / 2) *
          (2 ^ (β / 2) * Real.Gamma ((β + 1) / 2) * Real.Gamma (1 + β / 2)) := by ring
      _ = 2 ^ (β / 2) *
          (2 ^ (-β / 2) * Real.sqrt Real.pi * Real.Gamma (1 + β)) := by rw [hdup']
      _ = (2 ^ (β / 2) * 2 ^ (-β / 2)) * Real.sqrt Real.pi * Real.Gamma (1 + β) := by ring
      _ = Real.sqrt Real.pi * Real.Gamma (1 + β) := by rw [hpow']; ring
  apply (div_eq_div_iff hGamma.ne' hpi.ne').2
  simpa [mul_assoc, mul_comm, mul_left_comm] using hscaled.symm

/-- At `n = 2` and positive `β`, the Hermite beta partition function matches the Mehta–Selberg
constant with the quadratic weight convention `c = β * n / 2`. -/
theorem hermiteBetaPartition_two_particles_eq_hermiteBetaSelbergConst {β : ℝ} (hβ : 0 < β) :
    hermiteBetaPartition β 2 = hermiteBetaSelbergConst β β 2 := by
  rw [← betaGasPartitionFunction_quadratic_eq_hermite,
    betaGasPartitionFunction_two_quadratic_eq hβ]
  have hGamma : 0 < Real.Gamma (1 + β / 2) :=
    Real.Gamma_pos_of_pos (by linarith)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hratio := gamma_ratio_eq_of_duplication hβ
  have hselberg :
      hermiteBetaSelbergConst β β 2 =
        β ^ (-(1 + β / 2)) * (2 * Real.pi) *
          (Real.Gamma (1 + β) / Real.Gamma (1 + β / 2)) := by
    simp only [hermiteBetaSelbergConst,
      show Finset.Icc 1 (2 : ℕ) = {1, 2} by decide,
      Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), Nat.cast_one, Nat.cast_ofNat]
    rw [show -((2 : ℝ) / 2 + β * 2 * (2 - 1) / 4) = -(1 + β / 2) by ring]
    field_simp [hGamma.ne']
    rw [Real.rpow_one]
  have hπsq : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  rw [hselberg, hratio]
  rw [show -(1 + β / 2) = -((β + 2) / 2) by ring]
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2) β 1, Real.rpow_one]
  field_simp [hpi.ne']
  rw [hπsq]

end Probability

end TauCeti
