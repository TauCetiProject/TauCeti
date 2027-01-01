/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.MonicRecurrence
public import TauCeti.Analysis.OrthogonalPolynomials.Zeros
public import TauCeti.Probability.Moments.Determinacy
import TauCeti.Analysis.Matrix.Eigenvalues.Jacobi
import TauCeti.Analysis.OrthogonalPolynomials.Favard
import TauCeti.Analysis.OrthogonalPolynomials.GaussQuadrature
import TauCeti.MeasureTheory.Integral.Bochner.Markov

/-!
# Uniqueness of the measure of a system of orthogonal polynomials

The monic orthogonal polynomials of a measure `μ` on `ℝ` with finite moments do not change when
`μ` is multiplied by a positive constant. Conversely they determine the moments of `μ` up to such
a constant, and hence determine `μ` up to a constant if `μ` is nonzero and moment-determinate, in
particular if `μ` is a nonzero finite measure concentrated on a bounded interval.

An orthogonality measure is concentrated on `[a, b]` exactly when the zeros of all its monic
orthogonal polynomials lie in `[a, b]`. If the coefficients of the recurrence
`p_{n+1} = (x - α_n) p_n - β_n p_{n-1}` are bounded, `|α_n| ≤ A` and `√β_{n+1} ≤ B`, these zeros
lie in `[-(A + 2B), A + 2B]`. This gives *Favard's theorem for bounded coefficients*: if moreover
`β_{n+1} > 0`, there is exactly one probability orthogonality measure with the recurrence
coefficients `α` and `β`, and it is concentrated on `[-(A + 2B), A + 2B]`.

## Main results

* `TauCeti.OrthogonalPolynomials.measureReal_univ_mul_integral_pow_eq_of_monic_eq`: two measures
  with finite moments and the same monic orthogonal polynomials have proportional moments.
* `MeasureTheory.Measure.IsMomentDeterminate.eq_smul_of_monic_eq`: a nonzero moment-determinate
  measure is determined by its monic orthogonal polynomials, up to a constant factor, among all
  measures with finite moments.
* `TauCeti.OrthogonalPolynomials.eq_smul_of_monic_eq`: the same for a nonzero finite measure
  concentrated on a bounded interval.
* `TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure.ae_mem_Icc_iff_forall_zeros_mem_Icc`: an
  orthogonality measure is concentrated on `[a, b]` iff all the zeros lie in `[a, b]`.
* `TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure.ae_abs_le_of_abs_alpha_le_of_sqrt_beta_le`:
  an orthogonality measure with bounded recurrence coefficients is concentrated on
  `[-(A + 2B), A + 2B]`.
* `TauCeti.OrthogonalPolynomials.favard_bounded`: **Favard's theorem for bounded coefficients**.

## References

* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978, Ch. II,
  Theorem 5.6, p. 67.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, Theorems 2.5.4–2.5.5, p. 32.
* *NIST Digital Library of Mathematical Functions*, §18.2(viii).
-/

public section

open MeasureTheory Polynomial

namespace TauCeti.OrthogonalPolynomials

variable {μ ν : Measure ℝ}

/-! ### The monic orthogonal polynomials determine the measure up to a factor -/

/-- **The monic orthogonal polynomials determine the moments up to a factor.** If `μ` and `ν` have
finite moments and the same monic orthogonal polynomials, then
`μ(ℝ) ∫ xⁿ dν = ν(ℝ) ∫ xⁿ dμ` for every `n`. The supports may be finite. -/
theorem measureReal_univ_mul_integral_pow_eq_of_monic_eq
    (hμ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ)
    (hν : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) ν) (h : monic μ = monic ν) (n : ℕ) :
    μ.real Set.univ * ∫ x, x ^ n ∂ν = ν.real Set.univ * ∫ x, x ^ n ∂μ := by
  -- integration against `ρ` takes the value `ρ(ℝ)` on `p₀ = 1` and `0` on `p_k` for `k > 0`
  have hone {ρ : Measure ℝ} (hρ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) ρ) (k : ℕ) :
      pairing ρ (monic ρ k) 1 = if k = 0 then ρ.real Set.univ else 0 := by
    split_ifs with hk
    · simp [hk, pairing_def]
    · exact pairing_monic_eq_zero hρ (by simpa using Nat.pos_of_ne_zero hk)
  have hpow (ρ : Measure ℝ) : ∫ x, x ^ n ∂ρ = pairing ρ (X ^ n) 1 := by simp [pairing_def]
  -- expand `xⁿ` in the common monic polynomials
  rw [hpow, hpow, X_pow_eq_monic_add_sum μ n, pairing_add_left hν, pairing_add_left hμ,
    pairing_sum_left hν, pairing_sum_left hμ]
  simp only [pairing_smul_left, hone hμ]
  simp only [h, hone hν, mul_add, Finset.mul_sum]
  congr 1
  · split_ifs <;> ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring

/-- **The monic orthogonal polynomials determine a moment-determinate measure up to a factor.**
If `μ ≠ 0` is moment-determinate, every measure `ν` with finite moments and the same monic
orthogonal polynomials as `μ` is `(ν(ℝ) / μ(ℝ)) μ`. -/
theorem _root_.MeasureTheory.Measure.IsMomentDeterminate.eq_smul_of_monic_eq
    (hμ : μ.IsMomentDeterminate) (hμ₀ : μ ≠ 0)
    (hν : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) ν) (h : monic μ = monic ν) :
    ν = (ν Set.univ / μ Set.univ) • μ := by
  have := hμ.isFiniteMeasure
  have : IsFiniteMeasure ν := isFiniteMeasure_of_forall_integrable_pow hν
  have hμ₁ : μ Set.univ ≠ 0 := Measure.measure_univ_ne_zero.2 hμ₀
  refine (hμ.smul (ENNReal.div_ne_top (measure_ne_top ν _) hμ₁)).eq_of_forall_integral_pow_eq
    hν fun n ↦ ?_
  have hμ₂ : μ.real Set.univ ≠ 0 := (measureReal_ne_zero_iff).2 hμ₁
  rw [integral_smul_measure, ENNReal.toReal_div, smul_eq_mul, div_mul_eq_mul_div,
    ← measureReal_def, ← measureReal_def, eq_div_iff hμ₂, mul_comm]
  exact measureReal_univ_mul_integral_pow_eq_of_monic_eq hμ.integrable_pow hν h n

/-- **Orthogonality on a bounded interval determines the measure up to a factor** (Chihara, Ch. II,
Theorem 5.6; DLMF §18.2(viii)). If `μ ≠ 0` is a finite measure concentrated on `[a, b]`, every
measure `ν` with finite moments and the same monic orthogonal polynomials as `μ` is
`(ν(ℝ) / μ(ℝ)) μ`. Nothing is assumed about the support of `ν`. -/
theorem eq_smul_of_monic_eq [IsFiniteMeasure μ] (hμ₀ : μ ≠ 0)
    (hν : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) ν) {a b : ℝ}
    (hab : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) (h : monic μ = monic ν) :
    ν = (ν Set.univ / μ Set.univ) • μ :=
  (Measure.IsMomentDeterminate.of_isCompact_of_measure_compl_eq_zero isCompact_Icc
    (mem_ae_iff.1 hab)).eq_smul_of_monic_eq hμ₀ hν h

/-! ### The zeros and the recurrence coefficients bound the support -/

namespace IsOrthogonalityMeasure

variable (hμ : IsOrthogonalityMeasure μ)
include hμ

/-- **The zeros locate the measure.** An orthogonality measure is concentrated on `[a, b]` iff the
zeros of all its monic orthogonal polynomials lie in `[a, b]`. (By
`TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure.zeros_mem_Ioo` they then even lie in
`(a, b)`.) -/
theorem ae_mem_Icc_iff_forall_zeros_mem_Icc {a b : ℝ} :
    (∀ᵐ x ∂μ, x ∈ Set.Icc a b) ↔ ∀ n i, zeros μ n i ∈ Set.Icc a b := by
  refine ⟨fun h n i ↦ Set.Ioo_subset_Icc_self (hμ.zeros_mem_Ioo h n i), fun h ↦ ?_⟩
  have hab : a ≤ b := (h 1 0).1.trans (h 1 0).2
  simp only [Real.Icc_eq_closedBall, Metric.mem_closedBall, Real.dist_eq] at h ⊢
  set c := (a + b) / 2
  set r := (b - a) / 2
  have heval (k : ℕ) (x : ℝ) : (x - c) ^ k = ((X - C c) ^ k).eval x := by simp
  -- by Gauss quadrature the even moments about `c` are at most `μ(ℝ) r^{2k}`
  have hmom (k : ℕ) : ∫ x, (x - c) ^ (2 * k) ∂μ ≤ μ.real Set.univ * r ^ (2 * k) := by
    have hgauss : ∀ᵐ x ∂gaussMeasure μ (k + 1), |x - c| ≤ r := by
      filter_upwards [ae_gaussMeasure_mem_range_zeros μ (k + 1)]
      rintro _ ⟨i, rfl⟩
      exact h _ i
    calc ∫ x, (x - c) ^ (2 * k) ∂μ = ∫ x, (x - c) ^ (2 * k) ∂gaussMeasure μ (k + 1) := by
          simp only [heval]
          exact (hμ.integral_eval_gaussMeasure (by simp [natDegree_pow])).symm
      _ ≤ (gaussMeasure μ (k + 1)).real Set.univ * r ^ (2 * k) :=
          integral_pow_le_of_ae_abs_le hgauss _
      _ = μ.real Set.univ * r ^ (2 * k) := by
          rw [hμ.measureReal_gaussMeasure_univ k.succ_pos]
  have hnull := measure_lt_abs_eq_zero_of_integral_pow_le (f := fun x ↦ x - c)
    (div_nonneg (sub_nonneg.2 hab) zero_le_two)
    (fun k ↦ by simpa only [heval] using hμ.integrable_eval _) hmom
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx using not_lt.1 hx

/-- **Bounded recurrence coefficients bound the support.** If the recurrence coefficients of an
orthogonality measure `μ` satisfy `|α_n| ≤ A` and `√β_{n+1} ≤ B` for every `n`, then
`|x| ≤ A + 2 B` for `μ`-almost every `x`. -/
theorem ae_abs_le_of_abs_alpha_le_of_sqrt_beta_le {A B : ℝ} (hA : ∀ n, |alpha μ n| ≤ A)
    (hB : ∀ n, √(beta μ (n + 1)) ≤ B) : ∀ᵐ x ∂μ, |x| ≤ A + 2 * B := by
  simp only [abs_le, ← Set.mem_Icc]
  refine hμ.ae_mem_Icc_iff_forall_zeros_mem_Icc.2 fun n i ↦ ?_
  rw [Set.mem_Icc, ← abs_le]
  have hroot := hμ.zeros_mem_roots n i
  rw [monic_eq_monicThreeTerm hμ] at hroot
  refine abs_le_of_mem_roots_monicThreeTerm (fun k _ _ ↦ beta_nonneg μ k) (fun k _ ↦ hA k)
    ((Real.sqrt_nonneg _).trans (hB 0)) (fun k hk _ ↦ ?_) hroot
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
  exact hB k

end IsOrthogonalityMeasure

/-- **Favard's theorem for bounded coefficients** (Ismail, Theorems 2.5.4–2.5.5). Let
`|α_n| ≤ A` and `0 < β_{n+1} ≤ B²` for every `n`, with `B ≥ 0`. Then there is a probability
orthogonality measure `μ` whose monic orthogonal polynomials are the polynomials
`monicThreeTerm α β` of the recurrence, it is concentrated on `[-(A + 2B), A + 2B]`, and it is the
only probability orthogonality measure with these monic orthogonal polynomials. -/
theorem favard_bounded (α β : ℕ → ℝ) (hβ : ∀ n, 0 < β (n + 1)) {A B : ℝ}
    (hα : ∀ n, |α n| ≤ A) (hβB : ∀ n, β (n + 1) ≤ B ^ 2) (hB : 0 ≤ B) :
    ∃ μ : Measure ℝ, (IsProbabilityMeasure μ ∧ IsOrthogonalityMeasure μ ∧
        monic μ = monicThreeTerm α β ∧ ∀ᵐ x ∂μ, x ∈ Set.Icc (-(A + 2 * B)) (A + 2 * B)) ∧
      ∀ ν : Measure ℝ, IsProbabilityMeasure ν → IsOrthogonalityMeasure ν →
        monic ν = monicThreeTerm α β → ν = μ := by
  obtain ⟨μ, hprob, hμ, hmonic⟩ := favard α β hβ
  -- `α` and `β` are the recurrence coefficients of `μ`
  obtain ⟨hαμ, hβμ⟩ := monicThreeTerm_eq_iff.1 ((monic_eq_monicThreeTerm hμ).symm.trans hmonic)
  have hsupp : ∀ᵐ x ∂μ, x ∈ Set.Icc (-(A + 2 * B)) (A + 2 * B) := by
    simp only [Set.mem_Icc, ← abs_le]
    refine hμ.ae_abs_le_of_abs_alpha_le_of_sqrt_beta_le (fun n ↦ hαμ ▸ hα n) fun n ↦ ?_
    exact (Real.sqrt_le_left hB).2 (hβμ n ▸ hβB n)
  refine ⟨μ, ⟨hprob, hμ, hmonic, hsupp⟩, fun ν _ hν hνmonic ↦ ?_⟩
  simpa using eq_smul_of_monic_eq (NeZero.ne μ) hν.integrable_pow hsupp (hmonic.trans hνmonic.symm)

end TauCeti.OrthogonalPolynomials
