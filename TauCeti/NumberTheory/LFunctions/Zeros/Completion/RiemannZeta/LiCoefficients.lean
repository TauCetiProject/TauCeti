/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity
import TauCeti.Analysis.Analytic.Binomial

/-!
# Li coefficients of the Riemann zeta function

The Li coefficient `liCoeff n` is the multiplicity-weighted sum of the real parts of
`1 - (1 - 1 / ρ) ^ n`, symmetrized by the functional equation involution `ρ ↦ 1 - ρ`.
The real part of the first-order term in the expansion is of order `‖ρ‖⁻²` on the critical
strip. Together with the quadratic remainder, this gives absolute convergence of each half.
Reindexing one half gives the equivalent formula `liCoeff_eq_tsum` with summand
`(1 - (ρ / (ρ - 1)) ^ n).re`.

## References

* E. Bombieri and J. C. Lagarias, *Complements to Li's criterion for the Riemann hypothesis*,
  J. Number Theory 77 (1999), Lemma 1 and Corollary 1.
* J. C. Lagarias, *Li coefficients for automorphic L-functions*, arXiv:math/0404394v4, §1.
-/

public section

open Asymptotics Bornology Complex Filter Topology

namespace TauCeti.LFunctions

/-- The multiplicity-weighted real parts of `1 - (1 - 1 / ρ) ^ n` sum absolutely over the zeros of
the completed Riemann zeta function. -/
theorem summable_zetaZeroMult_mul_re_one_sub_one_div_pow (n : ℕ) :
    Summable fun ρ : ℂ ↦ (zetaZeroMult ρ : ℝ) * (1 - (1 - 1 / ρ) ^ n).re := by
  have htaylor : (fun z : ℂ ↦ (1 + z) ^ n - (1 + (n : ℂ) * z)) =O[𝓝 0]
      fun z ↦ z ^ 2 := by
    convert TauCeti.isBigO_one_add_cpow_sub_sum (n : ℂ) 2 using 1
    funext z
    norm_num [Complex.cpow_natCast, Finset.sum_range_succ, Ring.choose_zero_right,
      Ring.choose_one_right]
  have hinv : Tendsto (fun ρ : ℂ ↦ -ρ⁻¹) (cobounded ℂ) (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_inv₀_cobounded (α := ℂ)).neg
  obtain ⟨C, hC, hrem⟩ := (htaylor.comp_tendsto hinv).exists_pos
  obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1
    (hrem.bound.and (eventually_cobounded_le_norm (E := ℂ) 1))
  refine (summable_zetaZeroMult_div_one_add_norm_sq.mul_left (4 * ((n : ℝ) + C)))
    |>.of_norm_bounded_eventually ?_
  have hfinite := Bornology.IsBounded.finite_inter_support_zetaZeroMult
    (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R))
  filter_upwards [hfinite.eventually_cofinite_notMem] with ρ hρ
  by_cases hm : zetaZeroMult ρ = 0
  · simp [hm]
  have ⟨hremρ, hnorm⟩ := hR (x := ρ) (fun h ↦ hρ ⟨h, hm⟩)
  have hnormpos : 0 < ‖ρ‖ := zero_lt_one.trans_le hnorm
  have hstrip := re_mem_Ioo_of_zetaZeroMult_ne_zero hm
  have hre : |ρ⁻¹.re| ≤ 1 / ‖ρ‖ ^ 2 := by
    rw [Complex.inv_re, normSq_eq_norm_sq, abs_of_nonneg (div_nonneg hstrip.1.le (sq_nonneg _))]
    exact div_le_div_of_nonneg_right hstrip.2.le (sq_nonneg _)
  have herror : ‖1 - (1 - ρ⁻¹) ^ n - (n : ℂ) * ρ⁻¹‖ ≤ C / ‖ρ‖ ^ 2 := by
    have heq : (1 + -ρ⁻¹) ^ n - (1 + (n : ℂ) * -ρ⁻¹) =
        -(1 - (1 - ρ⁻¹) ^ n - (n : ℂ) * ρ⁻¹) := by ring
    simpa only [Function.comp_def, heq, norm_neg, norm_pow, norm_inv, inv_pow,
      div_eq_mul_inv] using hremρ
  have hreal : |(1 - (1 - ρ⁻¹) ^ n).re| ≤ ((n : ℝ) + C) / ‖ρ‖ ^ 2 := by
    have heq : (1 - (1 - ρ⁻¹) ^ n).re =
        (1 - (1 - ρ⁻¹) ^ n - (n : ℂ) * ρ⁻¹).re + (n : ℝ) * ρ⁻¹.re := by
      simp [Complex.sub_re, Complex.mul_re]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlinear : |(n : ℝ) * ρ⁻¹.re| ≤ (n : ℝ) / ‖ρ‖ ^ 2 := by
      simpa only [abs_mul, abs_of_nonneg hn, mul_div_assoc', mul_one] using
        mul_le_mul_of_nonneg_left hre hn
    rw [heq, add_comm (n : ℝ), add_div]
    exact (abs_add_le _ _).trans (add_le_add ((abs_re_le_norm _).trans herror) hlinear)
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs, one_div,
    mul_div_left_comm]
  refine mul_le_mul_of_nonneg_left (hreal.trans ?_) (Nat.cast_nonneg _)
  rw [div_le_div_iff₀ (pow_pos hnormpos 2) (by positivity)]
  calc
    _ ≤ ((n : ℝ) + C) * (2 * ‖ρ‖) ^ 2 := by
      gcongr
      linarith
    _ = _ := by ring

private theorem summable_zetaZeroMult_mul_re_one_sub_one_div_pow_reflect (n : ℕ) :
    Summable fun ρ : ℂ ↦ (zetaZeroMult ρ : ℝ) * (1 - (1 - 1 / (1 - ρ)) ^ n).re := by
  simpa only [Function.comp_def, Equiv.subLeft_apply, zetaZeroMult_one_sub] using
    (Equiv.subLeft (1 : ℂ)).summable_iff.2
      (summable_zetaZeroMult_mul_re_one_sub_one_div_pow n)

/-- The `n`-th Li coefficient of the Riemann zeta function, as the average of the real-part
sum over the zeros and its reflection by `ρ ↦ 1 - ρ`. -/
noncomputable def liCoeff (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑' ρ : ℂ, (zetaZeroMult ρ : ℝ) *
    ((1 - (1 - 1 / ρ) ^ n) + (1 - (1 - 1 / (1 - ρ)) ^ n)).re

/-- The symmetric zero-sum formula defining the `n`-th Li coefficient. -/
theorem liCoeff_def (n : ℕ) :
    liCoeff n = (1 / 2 : ℝ) * ∑' ρ : ℂ, (zetaZeroMult ρ : ℝ) *
      ((1 - (1 - 1 / ρ) ^ n) + (1 - (1 - 1 / (1 - ρ)) ^ n)).re := by
  rfl

/-- The symmetric series defining the `n`-th Li coefficient is absolutely summable. -/
theorem summable_liCoeff (n : ℕ) :
    Summable fun ρ : ℂ ↦ (zetaZeroMult ρ : ℝ) *
      ((1 - (1 - 1 / ρ) ^ n) + (1 - (1 - 1 / (1 - ρ)) ^ n)).re := by
  simpa only [add_re, mul_add] using
    (summable_zetaZeroMult_mul_re_one_sub_one_div_pow n).add
      (summable_zetaZeroMult_mul_re_one_sub_one_div_pow_reflect n)

/-- The zeroth Li coefficient vanishes. -/
@[simp]
theorem liCoeff_zero : liCoeff 0 = 0 := by
  simp [liCoeff_def]

/-- Reindexing by the symmetry of the zeros gives the Bombieri–Lagarias form of the Li
coefficient. -/
theorem liCoeff_eq_tsum (n : ℕ) :
    liCoeff n = ∑' ρ : ℂ, (zetaZeroMult ρ : ℝ) * (1 - (ρ / (ρ - 1)) ^ n).re := by
  have hreindex : (∑' ρ : ℂ, (zetaZeroMult ρ : ℝ) * (1 - (1 - 1 / (1 - ρ)) ^ n).re) =
      ∑' ρ : ℂ, (zetaZeroMult ρ : ℝ) * (1 - (1 - 1 / ρ) ^ n).re := by
    simpa only [Equiv.subLeft_apply, zetaZeroMult_one_sub] using
      (Equiv.subLeft (1 : ℂ)).tsum_eq
        (fun ρ : ℂ ↦ (zetaZeroMult ρ : ℝ) * (1 - (1 - 1 / ρ) ^ n).re)
  simp only [liCoeff_def, add_re, mul_add]
  rw [(summable_zetaZeroMult_mul_re_one_sub_one_div_pow n).tsum_add
    (summable_zetaZeroMult_mul_re_one_sub_one_div_pow_reflect n), ← hreindex]
  rw [← two_mul, ← mul_assoc, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), one_mul]
  refine tsum_congr fun ρ ↦ ?_
  rcases eq_or_ne ρ 1 with rfl | hρ
  · simp [zetaZeroMult_one]
  have hratio : 1 - 1 / (1 - ρ) = ρ / (ρ - 1) := by
    field_simp [sub_ne_zero.mpr hρ, sub_ne_zero.mpr hρ.symm]
    ring
  rw [hratio]

end TauCeti.LFunctions
