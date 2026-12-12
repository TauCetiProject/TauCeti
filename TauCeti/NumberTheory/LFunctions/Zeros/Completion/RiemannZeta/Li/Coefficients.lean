/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Li.TestFunction
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity
import TauCeti.Analysis.Analytic.Binomial

/-!
# Li coefficients of the Riemann zeta function

The Li coefficient `liCoeff n` is the multiplicity-weighted sum of the real parts of
`1 - (1 - 1 / ρ) ^ n`, symmetrized by the functional equation involution `ρ ↦ 1 - ρ`.
The real part of the first-order term in the expansion is of order `‖ρ‖⁻²` on the critical
strip. Together with the quadratic remainder, this gives absolute convergence of each half.
Reindexing one half gives the equivalent formula `liCoeff_eq_tsum` with summand
`(1 - (ρ / (ρ - 1)) ^ n).re`, and shows that both halves have the same sum
(`liCoeff_eq_tsum_re_one_sub_one_sub_one_div_pow`).

## References

* E. Bombieri, [*Remarks on Weil's quadratic functional in the theory of prime
  numbers, I*](https://www.bdim.eu/item?id=RLIN_2000_9_11_3_183_0),
  Rend. Mat. Acc. Lincei (9) 11 (2000), 183–233, equation (3.3), p. 191.
* E. Bombieri and J. C. Lagarias, *Complements to Li's criterion for the Riemann hypothesis*,
  J. Number Theory 77 (1999), Lemma 1 and Corollary 1.
* J. C. Lagarias, *Li coefficients for automorphic L-functions*, arXiv:math/0404394v4, §1.
-/

public section

open Bornology Complex Filter
open scoped ComplexConjugate

namespace TauCeti.LFunctions

/-- The multiplicity-weighted real parts of `1 - (1 - 1 / ρ) ^ n` sum absolutely over the zeros of
the completed Riemann zeta function. -/
theorem summable_zetaZeroMult_mul_re_one_sub_one_sub_one_div_pow (n : ℕ) :
    Summable fun ρ : ℂ ↦ (zetaZeroMult ρ : ℝ) * (1 - (1 - 1 / ρ) ^ n).re := by
  obtain ⟨A, hA, hdecay⟩ := exists_pos_eventually_cobounded_abs_re_one_sub_one_sub_inv_pow_le n 1
  obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1
    (hdecay.and (eventually_cobounded_le_norm (E := ℂ) 1))
  refine (summable_zetaZeroMult_div_one_add_norm_sq.mul_left (4 * A))
    |>.of_norm_bounded_eventually ?_
  have hfinite := Bornology.IsBounded.finite_inter_support_zetaZeroMult
    (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R))
  filter_upwards [hfinite.eventually_cofinite_notMem] with ρ hρ
  by_cases hm : zetaZeroMult ρ = 0
  · simp [hm]
  have ⟨hbound, hnorm⟩ := hR (x := ρ) (fun h ↦ hρ ⟨h, hm⟩)
  have hstrip := re_mem_Ioo_of_zetaZeroMult_ne_zero hm
  have hre : |ρ.re| ≤ 1 := by
    simpa only [abs_of_nonneg hstrip.1.le] using hstrip.2.le
  have hcompare : A / ‖ρ‖ ^ 2 ≤ (4 * A) / (1 + ‖ρ‖) ^ 2 := by
    rw [div_le_div_iff₀ (pow_pos (zero_lt_one.trans_le hnorm) 2) (by positivity)]
    calc
      _ ≤ A * (2 * ‖ρ‖) ^ 2 := by
        gcongr
        linarith
      _ = _ := by ring
  calc
    ‖(zetaZeroMult ρ : ℝ) * (1 - (1 - 1 / ρ) ^ n).re‖ =
        (zetaZeroMult ρ : ℝ) * |(1 - (1 - ρ⁻¹) ^ n).re| := by
      simp [norm_mul, Real.norm_eq_abs, one_div]
    _ ≤ (zetaZeroMult ρ : ℝ) * ((4 * A) / (1 + ‖ρ‖) ^ 2) := by
      gcongr
      exact (hbound hre).trans hcompare
    _ = _ := by ring

/-- The reflected and quotient formulas agree after weighting by the zero multiplicities. -/
private theorem zetaZeroMult_mul_re_one_sub_div_sub_one_pow_eq (n : ℕ) (ρ : ℂ) :
    (zetaZeroMult ρ : ℝ) * (1 - (ρ / (ρ - 1)) ^ n).re =
      (zetaZeroMult ρ : ℝ) * (1 - (1 - 1 / (1 - ρ)) ^ n).re := by
  rcases eq_or_ne ρ 1 with rfl | hρ
  · simp [zetaZeroMult_one]
  rw [← liTestFunction_one_sub n hρ, liTestFunction_def]

/-- The multiplicity-weighted real parts of `1 - (ρ / (ρ - 1)) ^ n` sum absolutely over the
zeros of the completed Riemann zeta function. -/
theorem summable_zetaZeroMult_mul_re_one_sub_div_sub_one_pow (n : ℕ) :
    Summable fun ρ : ℂ ↦ (zetaZeroMult ρ : ℝ) * (1 - (ρ / (ρ - 1)) ^ n).re := by
  simpa only [zetaZeroMult_mul_re_one_sub_div_sub_one_pow_eq, Function.comp_def,
    Equiv.subLeft_apply, zetaZeroMult_one_sub] using
    (Equiv.subLeft (1 : ℂ)).summable_iff.2
      (summable_zetaZeroMult_mul_re_one_sub_one_sub_one_div_pow n)

/-- The `n`-th Li coefficient of the Riemann zeta function. Its definition averages the real-part
sum over the zeros and its reflection by `ρ ↦ 1 - ρ`, using the symmetric summand in
Bombieri (2000), equation (3.3), p. 191. -/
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
  simpa only [add_re, mul_add, zetaZeroMult_mul_re_one_sub_div_sub_one_pow_eq] using
    (summable_zetaZeroMult_mul_re_one_sub_one_sub_one_div_pow n).add
      (summable_zetaZeroMult_mul_re_one_sub_div_sub_one_pow n)

/-- The zeroth Li coefficient vanishes. -/
@[simp]
theorem liCoeff_zero : liCoeff 0 = 0 := by
  simp [liCoeff_def]

/-- Reindexing by `ρ ↦ 1 - ρ` identifies the sums of the two halves of the symmetric summand. -/
private theorem tsum_zetaZeroMult_mul_re_one_sub_div_sub_one_pow_eq (n : ℕ) :
    ∑' ρ : ℂ, (zetaZeroMult ρ : ℝ) * (1 - (ρ / (ρ - 1)) ^ n).re =
      ∑' ρ : ℂ, (zetaZeroMult ρ : ℝ) * (1 - (1 - 1 / ρ) ^ n).re := by
  simpa only [zetaZeroMult_mul_re_one_sub_div_sub_one_pow_eq, Equiv.subLeft_apply,
    zetaZeroMult_one_sub] using
    (Equiv.subLeft (1 : ℂ)).tsum_eq
      (fun ρ : ℂ ↦ (zetaZeroMult ρ : ℝ) * (1 - (1 - 1 / ρ) ^ n).re)

/-- Reindexing by the symmetry of the zeros gives the Bombieri–Lagarias form of the Li
coefficient. -/
theorem liCoeff_eq_tsum (n : ℕ) :
    liCoeff n = ∑' ρ : ℂ, (zetaZeroMult ρ : ℝ) * (1 - (ρ / (ρ - 1)) ^ n).re := by
  simp only [liCoeff_def, add_re, mul_add, ← zetaZeroMult_mul_re_one_sub_div_sub_one_pow_eq]
  rw [(summable_zetaZeroMult_mul_re_one_sub_one_sub_one_div_pow n).tsum_add
    (summable_zetaZeroMult_mul_re_one_sub_div_sub_one_pow n),
    ← tsum_zetaZeroMult_mul_re_one_sub_div_sub_one_pow_eq]
  ring

/-- The Li coefficient is the multiplicity-weighted sum over the zeros of the real parts of the
unsymmetrized summand `1 - (1 - 1 / ρ) ^ n`. -/
theorem liCoeff_eq_tsum_re_one_sub_one_sub_one_div_pow (n : ℕ) :
    liCoeff n = ∑' ρ : ℂ, (zetaZeroMult ρ : ℝ) * (1 - (1 - 1 / ρ) ^ n).re := by
  rw [liCoeff_eq_tsum, tsum_zetaZeroMult_mul_re_one_sub_div_sub_one_pow_eq]

end TauCeti.LFunctions
