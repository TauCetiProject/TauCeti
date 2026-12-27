/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Laguerre.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import TauCeti.MeasureTheory.Integral.Selberg.Exponential

/-!
# The normalization of the Laguerre beta ensemble

For `β > 0` and `α > -1` the partition function of the Laguerre beta ensemble, the integral of
`∏ᵢ xᵢ ^ α exp (-(β / 2) xᵢ) ∏_{i<j} |xᵢ - xⱼ| ^ β` over the positive orthant of `ℝⁿ`, is the
Laguerre–Selberg integral

`(β / 2) ^ (-n (α + 1 + (n - 1) β / 2)) ·
  ∏_{j<n} Γ(α + 1 + j β / 2) Γ(1 + (j + 1) β / 2) / Γ(1 + β / 2)`.

At `β = 1` and `α = (ν - p - 1) / 2` this is the normalization of the eigenvalue density of a real
Wishart matrix.

## Main results

* `TauCeti.Probability.laguerreBetaPartition_eq_prod_Gamma`: the partition function.
* `TauCeti.Probability.laguerreBetaPartition_beta_one_eq_prod_Gamma`: the case `β = 1` in the
  parametrization by the dimension and the degree of a Wishart matrix.
* `TauCeti.Probability.laguerreBetaPartition_beta_two_eq_prod_factorial`: the case `β = 2` in the
  parametrization by the two dimensions of a complex Gaussian matrix.

## References

* P. J. Forrester, *Log-Gases and Random Matrices*, Princeton University Press (2010),
  Proposition 4.7.3.
-/

public section

open MeasureTheory Set
open scoped Nat

namespace TauCeti.Probability

variable {β α : ℝ}

/-- **The Laguerre–Selberg integral**: for `β > 0` and `α > -1` the partition function of the
Laguerre beta ensemble with `n` particles is `(β / 2) ^ (-n (α + 1 + (n - 1) β / 2))` times
`∏_{j<n} Γ(α + 1 + j β / 2) Γ(1 + (j + 1) β / 2) / Γ(1 + β / 2)`. -/
theorem laguerreBetaPartition_eq_prod_Gamma (hβ : 0 < β) (hα : -1 < α) (n : ℕ) :
    laguerreBetaPartition β α n =
      (β / 2) ^ (-(n * (α + 1 + (n - 1) * (β / 2)))) * ∏ j ∈ Finset.range n,
        Real.Gamma (α + 1 + j * (β / 2)) * Real.Gamma (1 + (j + 1) * (β / 2)) /
          Real.Gamma (1 + β / 2) := by
  have hs : MeasurableSet (Set.univ.pi fun _ : Fin n ↦ Ioi (0 : ℝ)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  rw [← integral_laguerre_selberg (half_pos hβ) (neg_lt_iff_pos_add.1 hα) (half_pos hβ).le n,
    laguerreBetaPartition_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Set.univ.pi fun _ : Fin n ↦ Ioi (0 : ℝ)) fun x hx ↦
        laguerreBetaWeight_of_exists_nonpos (by simpa [Set.mem_univ_pi] using hx)]
  refine setIntegral_congr_fun hs fun x hx ↦ ?_
  simp only [laguerreBetaWeight_of_forall_pos fun i ↦ hx i trivial, add_sub_cancel_right, neg_mul,
    mul_div_cancel₀ β two_ne_zero]

/-- The partition function of the Laguerre beta ensemble at `β = 1` in the parametrization
`α = (ν - p - 1) / 2` of the eigenvalues of a `p × p` Wishart matrix with `ν > p - 1` degrees of
freedom: it is `2 ^ (ν p / 2) ∏_{j<p} Γ((ν - j) / 2) Γ(1 + (j + 1) / 2) / Γ(3 / 2)`. -/
theorem laguerreBetaPartition_beta_one_eq_prod_Gamma {p : ℕ} {ν : ℝ} (hν : (p : ℝ) - 1 < ν) :
    laguerreBetaPartition 1 ((ν - p - 1) / 2) p =
      2 ^ (ν * p / 2) * ∏ j ∈ Finset.range p,
        Real.Gamma ((ν - j) / 2) * Real.Gamma (1 + (j + 1) / 2) / Real.Gamma (3 / 2) := by
  rw [laguerreBetaPartition_eq_prod_Gamma one_pos (by linarith)]
  simp only [mul_div_assoc, Finset.prod_mul_distrib]
  -- The factors `Γ(α + 1 + j / 2)` are the factors `Γ((ν - j) / 2)` in the opposite order.
  rw [← Finset.prod_range_reflect (fun j : ℕ ↦ Real.Gamma ((ν - j) / 2))]
  congr 1
  · rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le]
    congr 1
    ring
  · congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Nat.sub_sub, Nat.cast_sub (by have := Finset.mem_range.1 hj; omega)]
      push_cast
      congr 1
      ring
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      norm_num [div_eq_mul_inv]

/-- For natural numbers `p ≤ ν` the partition function of the Laguerre ensemble at `β = 2` with
parameter `ν - p`, the normalization of the eigenvalue density of a complex Gaussian Gram matrix, is
`∏_{j<p} (ν - p + j)! (j + 1)!`. -/
theorem laguerreBetaPartition_beta_two_eq_prod_factorial {p ν : ℕ} (hp : p ≤ ν) :
    laguerreBetaPartition 2 (ν - p) p =
      ∏ j ∈ Finset.range p, ((ν - p + j) ! * (j + 1) ! : ℝ) := by
  have hpν : (p : ℝ) ≤ ν := by exact_mod_cast hp
  rw [laguerreBetaPartition_eq_prod_Gamma two_pos (by linarith), div_self two_ne_zero,
    Real.one_rpow, one_mul]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h1 : (ν : ℝ) - p + 1 + j * 1 = ((ν - p + j : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hp]
    ring
  have h2 : (1 : ℝ) + (j + 1) * 1 = ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [h1, h2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, one_add_one_eq_two,
    Real.Gamma_two, div_one]

end TauCeti.Probability
