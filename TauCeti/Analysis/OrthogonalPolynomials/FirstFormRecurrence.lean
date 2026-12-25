/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.MonicRecurrence

/-!
# The first form of the three-term recurrence

Let `p` be an orthogonal system for a measure `μ` on `ℝ` with finite moments, with leading
coefficients `k_n`, next coefficients `k'_n` (Mathlib's `nextCoeff`), squared norms
`h_n = ⟨p_n, p_n⟩` and moments `h'_n = ∫ x p_n(x)² dμ(x)`. Solving the second-form recurrence
`x p_n = a_n p_{n+1} + b_n p_n + c_n p_{n-1}` of `TauCeti.Analysis.OrthogonalPolynomials.Recurrence`
for `p_{n+1}` yields the *first form* of the three-term recurrence (DLMF 18.2.8;
Andrews–Askey–Roy, Theorem 5.2.2):

  `p_1 = (A_0 x + B_0) p_0`,
  `p_{n+2} = (A_{n+1} x + B_{n+1}) p_{n+1} - C_{n+1} p_n`,

with coefficients

  `A_n = a_n⁻¹ = k_{n+1} / k_n`,
  `B_n = -a_n⁻¹ b_n = -(h'_n / h_n) A_n = (k'_{n+1} / k_{n+1} - k'_n / k_n) A_n`,
  `C_0 = 0`, `C_{n+1} = a_{n+1}⁻¹ c_{n+1} = (A_{n+1} / A_n) (h_{n+1} / h_n)`.

Unlike the sign of `C_{n+1}` alone, which flips when `p_{n+2}` is negated, the product
`A_n A_{n+1} C_{n+1} = A_{n+1}² h_{n+1} / h_n` is invariant in sign under arbitrary nonzero
rescalings `p_n ↦ d_n p_n` and is strictly positive whenever `p_n`, `p_{n+1}`, `p_{n+2}` are
nonzero and `p_n`, `p_{n+1}` have degrees below the cardinality of `μ.support` (DLMF 18.2.9_5;
Andrews–Askey–Roy, Theorem 5.2.2).

Every result that holds for a finite-support measure is stated under the minimal finite-moment
and support-cardinality hypotheses, with clean corollaries for `IsOrthogonalityMeasure μ`.
Specializations to the monic and orthonormal systems, the first-form monic and orthonormal
criteria, and exact conversion formulas to and from `alpha μ`, `beta μ`, and `monicThreeTerm`
are also provided.

## Main definitions

* `TauCeti.OrthogonalPolynomials.firstFormA p n`: `A_n = a_n⁻¹ = k_{n+1} / k_n`.
* `TauCeti.OrthogonalPolynomials.firstFormB μ p n`: `B_n = -a_n⁻¹ b_n`.
* `TauCeti.OrthogonalPolynomials.firstFormC μ p n`: `C_n = a_n⁻¹ c_n` (with `C_0 = 0`).

## Main results

* `firstFormA_eq_div`, `firstFormB_eq_neg_normSqX_div`, `firstFormC_succ`,
  `firstFormC_succ_eq_leadingCoeff`: explicit formulas for `A_n`, `B_n`, `C_n` in terms of
  leading coefficients `k_n` and squared norms `h_n`, `h'_n` (DLMF 18.2.9).
* `recA_eq_inv_firstFormA`, `recB_eq_neg_firstFormB_div_firstFormA`,
  `recC_eq_firstFormC_div_firstFormA`, `firstForm_iff_secondForm`: exact conversion between the
  first and second forms of the three-term recurrence.
* `firstFormA_C_mul`, `firstFormB_C_mul`, `firstFormC_C_mul_succ`: transformation of
  `A_n`, `B_n`, `C_n` under rescaling `p_n ↦ d_n p_n`.
* `IsOrthogonal.succ_eq_of_lt_encard`, `IsOrthogonal.eval_succ_eq_of_lt_encard`,
  `threeTerm_firstForm`, `eval_threeTerm_firstForm`: the first-form three-term recurrence in
  polynomial and pointwise forms (DLMF 18.2.8).
* `firstFormB_eq_coeff`, `sum_firstFormB_div_firstFormA`, `firstFormC_add_two_eq_coeff`,
  `firstFormC_one_eq_coeff`: coefficient forms of `B_n` and `C_n` (DLMF 18.2.9;
  Andrews–Askey–Roy, Corollary 5.2.3).
* `firstFormA_mul_firstFormA_mul_firstFormC_pos`, `threeTerm_firstForm_pos`,
  `firstFormC_pos_of_mul_pos`: positivity `A_n A_{n+1} C_{n+1} > 0` (DLMF 18.2.9_5).
* `forall_normSq_eq_one_iff_firstForm`, `forall_monic_iff_firstForm`: the orthonormal and monic
  criteria in first form.
* `firstFormA_monic`, `firstFormB_monic`, `firstFormC_monic`, `firstFormA_orthonormal`,
  `firstFormB_orthonormal`, `firstFormC_orthonormal`, `orthonormal_succ_firstForm_of_lt_encard`,
  `orthonormal_firstForm`: monic and orthonormal specializations.
* `IsOrthogonal.alpha_eq_neg_firstFormB_div_firstFormA`, `IsOrthogonal.beta_succ_eq_firstFormC_div`,
  `IsOrthogonal.firstFormB_eq_neg_firstFormA_mul_alpha`,
  `IsOrthogonal.firstFormC_succ_eq_mul_beta`,
  `IsOrthogonal.eq_C_leadingCoeff_mul_monicThreeTerm_firstForm`: conversion to and from the monic
  recurrence coefficients `alpha μ`, `beta μ` and `Polynomial.monicThreeTerm`.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Section 5.2, Theorem 5.2.2 and Corollary 5.2.3, pp. 244–245.
* *NIST Digital Library of Mathematical Functions*, 18.2.8–18.2.9_5 and Table 18.9.1.
-/

public section

open MeasureTheory Polynomial

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ} {p : ℕ → ℝ[X]}

/-! ## First-form recurrence coefficients -/

/-- The first-form recurrence coefficient `A_n = a_n⁻¹ = k_{n+1} / k_n` (DLMF 18.2.9). -/
noncomputable def firstFormA (p : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  (recA p n)⁻¹

/-- The first-form recurrence coefficient `B_n = -a_n⁻¹ b_n = -(h'_n / h_n) A_n` (DLMF 18.2.9). -/
noncomputable def firstFormB (μ : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  -(recA p n)⁻¹ * recB μ p n

/-- The first-form recurrence coefficient `C_n = a_n⁻¹ c_n`, with `C_0 = 0` and
`C_{n+1} = (A_{n+1} / A_n) (h_{n+1} / h_n)` (DLMF 18.2.9). -/
noncomputable def firstFormC (μ : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  (recA p n)⁻¹ * recC μ p n

/-- `A_n` is the reciprocal of the second-form coefficient `a_n`. -/
theorem firstFormA_def (p : ℕ → ℝ[X]) (n : ℕ) : firstFormA p n = (recA p n)⁻¹ := (rfl)

/-- `B_n` is `-a_n⁻¹ b_n`. -/
theorem firstFormB_def (μ : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) :
    firstFormB μ p n = -(recA p n)⁻¹ * recB μ p n := (rfl)

/-- `C_n` is `a_n⁻¹ c_n`. -/
theorem firstFormC_def (μ : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) :
    firstFormC μ p n = (recA p n)⁻¹ * recC μ p n := (rfl)

/-- `A_n = k_{n+1} / k_n`, the ratio of consecutive leading coefficients (DLMF 18.2.9). -/
theorem firstFormA_eq_div (p : ℕ → ℝ[X]) (n : ℕ) :
    firstFormA p n = (p (n + 1)).leadingCoeff / (p n).leadingCoeff := by
  rw [firstFormA_def, recA_def, inv_div]

/-- `A_n = 0` iff `p n = 0` or `p (n + 1) = 0`. -/
@[simp]
theorem firstFormA_eq_zero_iff {n : ℕ} : firstFormA p n = 0 ↔ p n = 0 ∨ p (n + 1) = 0 := by
  rw [firstFormA_def, inv_eq_zero, recA_eq_zero_iff]

/-- For nonzero `p n` and `p (n + 1)`, `A_n ≠ 0`. -/
theorem firstFormA_ne_zero {n : ℕ} (hn : p n ≠ 0) (hn' : p (n + 1) ≠ 0) : firstFormA p n ≠ 0 :=
  firstFormA_eq_zero_iff.not.2 (not_or.2 ⟨hn, hn'⟩)

/-- `B_n = -(A_n b_n)`. -/
theorem firstFormB_eq_neg_firstFormA_mul_recB (μ : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) :
    firstFormB μ p n = -(firstFormA p n * recB μ p n) := by
  rw [firstFormB_def, firstFormA_def, neg_mul]

/-- `B_n = -(h'_n / h_n) A_n` (DLMF 18.2.9). -/
theorem firstFormB_eq_neg_normSqX_div (μ : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) :
    firstFormB μ p n = -(normSqX μ p n / normSq μ p n) * firstFormA p n := by
  rw [firstFormB_eq_neg_firstFormA_mul_recB, recB_def, mul_comm, neg_mul]

/-- `C_0 = 0`. -/
@[simp]
theorem firstFormC_zero (μ : Measure ℝ) (p : ℕ → ℝ[X]) : firstFormC μ p 0 = 0 := by
  rw [firstFormC_def, recC_zero, mul_zero]

/-- `C_{n+1} = (A_{n+1} / A_n) (h_{n+1} / h_n)` (DLMF 18.2.9). -/
@[simp]
theorem firstFormC_succ (μ : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) :
    firstFormC μ p (n + 1) =
      firstFormA p (n + 1) / firstFormA p n * (normSq μ p (n + 1) / normSq μ p n) := by
  rw [firstFormC_def, recC_succ, firstFormA_def, firstFormA_def, div_inv_eq_mul]
  ring

/-- `C_{n+1} = (k_{n+2} k_n / k_{n+1}²) (h_{n+1} / h_n)` (DLMF 18.2.9; Andrews–Askey–Roy,
Corollary 5.2.3). -/
theorem firstFormC_succ_eq_leadingCoeff (μ : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) :
    firstFormC μ p (n + 1) =
      (p (n + 2)).leadingCoeff * (p n).leadingCoeff / (p (n + 1)).leadingCoeff ^ 2 *
        (normSq μ p (n + 1) / normSq μ p n) := by
  rw [firstFormC_succ, firstFormA_eq_div, firstFormA_eq_div, div_div_div_eq, sq]

/-! ## Conversion between the first and second forms -/

/-- `a_n = A_n⁻¹`. -/
theorem recA_eq_inv_firstFormA (p : ℕ → ℝ[X]) (n : ℕ) : recA p n = (firstFormA p n)⁻¹ := by
  rw [firstFormA_def, inv_inv]

/-- For nonzero `p n` and `p (n + 1)`, `b_n = -B_n / A_n`. -/
theorem recB_eq_neg_firstFormB_div_firstFormA {n : ℕ} (hn : p n ≠ 0) (hn' : p (n + 1) ≠ 0) :
    recB μ p n = -(firstFormB μ p n / firstFormA p n) := by
  rw [firstFormB_eq_neg_firstFormA_mul_recB, neg_div, neg_neg,
    mul_div_cancel_left₀ _ (firstFormA_ne_zero hn hn')]

/-- For nonzero `p n` and `p (n + 1)`, `c_n = C_n / A_n`. -/
theorem recC_eq_firstFormC_div_firstFormA {n : ℕ} (hn : p n ≠ 0) (hn' : p (n + 1) ≠ 0) :
    recC μ p n = firstFormC μ p n / firstFormA p n := by
  rw [firstFormC_def, ← firstFormA_def, mul_div_cancel_left₀ _ (firstFormA_ne_zero hn hn')]

/-- **Algebraic equivalence of the first and second forms.** Over any field, for `a ≠ 0`,
`Q = (a⁻¹ X - a⁻¹ b) P - (a⁻¹ c) R` iff `X P = a Q + b P + c R`. -/
theorem firstForm_iff_secondForm {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (b c : K)
    (P Q R : K[X]) :
    Q = (C a⁻¹ * X + C (-a⁻¹ * b)) * P - C (a⁻¹ * c) * R ↔
      X * P = C a * Q + C b * P + C c * R := by
  have ha' : C a ≠ 0 := C_ne_zero.2 ha
  constructor
  · intro h
    have h1 := congrArg (C a * ·) h
    simp only [mul_sub, mul_add, ← mul_assoc, ← C_mul, mul_neg, mul_inv_cancel₀ ha,
      mul_inv_cancel_left₀ ha, C_1, one_mul, neg_one_mul, C_neg] at h1
    linear_combination -h1
  · intro h
    refine mul_left_cancel₀ ha' ?_
    simp only [mul_sub, mul_add, ← mul_assoc, ← C_mul, mul_neg, mul_inv_cancel₀ ha,
      mul_inv_cancel_left₀ ha, C_1, one_mul, neg_one_mul, C_neg]
    linear_combination -h

/-! ## Scaling behavior -/

/-- Rescaling `p_k ↦ d_k p_k` multiplies `A_n` by `d_{n+1} / d_n`. -/
theorem firstFormA_C_mul (d : ℕ → ℝ) (n : ℕ) :
    firstFormA (fun k ↦ C (d k) * p k) n = d (n + 1) / d n * firstFormA p n := by
  rw [firstFormA_eq_div, firstFormA_eq_div, leadingCoeff_mul, leadingCoeff_mul,
    leadingCoeff_C, leadingCoeff_C, mul_div_mul_comm]

/-- Rescaling `p_k ↦ d_k p_k` multiplies `B_n` by `d_{n+1} / d_n`. -/
theorem firstFormB_C_mul (d : ℕ → ℝ) (n : ℕ) :
    firstFormB μ (fun k ↦ C (d k) * p k) n = d (n + 1) / d n * firstFormB μ p n := by
  by_cases hd : d n = 0
  · simp [firstFormB_eq_neg_firstFormA_mul_recB, firstFormA_C_mul, hd]
  have hB : recB μ (fun k ↦ C (d k) * p k) n = recB μ p n := by
    rw [recB_def, recB_def, normSqX_eq_pairing, normSqX_eq_pairing, normSq_def, normSq_def,
      show X * (C (d n) * p n) = C (d n) * (X * p n) by ring, pairing_C_mul_left,
      pairing_C_mul_right, pairing_C_mul_left, pairing_C_mul_right, ← mul_assoc, ← mul_assoc,
      mul_div_mul_left _ _ (mul_ne_zero hd hd)]
  rw [firstFormB_eq_neg_firstFormA_mul_recB, firstFormB_eq_neg_firstFormA_mul_recB,
    firstFormA_C_mul, hB]
  ring

/-- Rescaling `p_k ↦ d_k p_k` with `d_{n+1} ≠ 0` multiplies `C_{n+1}` by `d_{n+2} / d_n`. -/
theorem firstFormC_C_mul_succ {d : ℕ → ℝ} {n : ℕ} (hd : d (n + 1) ≠ 0) :
    firstFormC μ (fun k ↦ C (d k) * p k) (n + 1) =
      d (n + 2) / d n * firstFormC μ p (n + 1) := by
  by_cases hd0 : d n = 0
  · simp [firstFormC_succ, firstFormA_C_mul, hd0]
  have hN (k : ℕ) : normSq μ (fun j ↦ C (d j) * p j) k = d k ^ 2 * normSq μ p k := by
    rw [normSq_def, normSq_def, pairing_C_mul_left, pairing_C_mul_right, ← mul_assoc, sq]
  rw [firstFormC_succ, firstFormC_succ, firstFormA_C_mul, firstFormA_C_mul, hN, hN]
  field_simp

/-! ## The first-form three-term recurrence -/

namespace IsOrthogonal

variable (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) (hp : IsOrthogonal μ p)
include hint hp

/-- **The first-form three-term recurrence below the size of the support.** For a measure with
finite moments whose support has more than `n` points, an orthogonal system satisfies
`p_{n+1} = (A_n x + B_n) p_n - C_n p_{n-1}`, where the last term vanishes for `n = 0` since
`C_0 = 0`. -/
theorem succ_eq_of_lt_encard {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) :
    p (n + 1) = (C (firstFormA p n) * X + C (firstFormB μ p n)) * p n -
      C (firstFormC μ p n) * p (n - 1) :=
  (firstForm_iff_secondForm (recA_ne_zero (hp.ne_zero n) (hp.ne_zero (n + 1)))
    (recB μ p n) (recC μ p n) (p n) (p (n + 1)) (p (n - 1))).2
    (hp.X_mul_eq_of_lt_encard hint hn)

/-- Pointwise evaluation of `IsOrthogonal.succ_eq_of_lt_encard`. -/
theorem eval_succ_eq_of_lt_encard {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) (x : ℝ) :
    (p (n + 1)).eval x = (firstFormA p n * x + firstFormB μ p n) * (p n).eval x -
      firstFormC μ p n * (p (n - 1)).eval x := by
  simpa using congrArg (eval x) (hp.succ_eq_of_lt_encard hint hn)

end IsOrthogonal

/-- **The three-term recurrence, first form** (Andrews–Askey–Roy, Theorem 5.2.2; DLMF 18.2.8).
For an orthogonal system `p` of an orthogonality measure `μ`,
`p_1 = (A_0 x + B_0) p_0` and `p_{n+2} = (A_{n+1} x + B_{n+1}) p_{n+1} - C_{n+1} p_n`. -/
theorem threeTerm_firstForm (hμ : IsOrthogonalityMeasure μ) (hp : IsOrthogonal μ p) (n : ℕ) :
    p 1 = (C (firstFormA p 0) * X + C (firstFormB μ p 0)) * p 0 ∧
      p (n + 2) = (C (firstFormA p (n + 1)) * X + C (firstFormB μ p (n + 1))) * p (n + 1) -
        C (firstFormC μ p (n + 1)) * p n := by
  refine ⟨?_, hp.succ_eq_of_lt_encard hμ.integrable_pow (by simp [hμ.encard_support])⟩
  simpa using hp.succ_eq_of_lt_encard hμ.integrable_pow (n := 0) (by simp [hμ.encard_support])

/-- Pointwise evaluation of `threeTerm_firstForm` at `x : ℝ`. -/
theorem eval_threeTerm_firstForm (hμ : IsOrthogonalityMeasure μ) (hp : IsOrthogonal μ p)
    (n : ℕ) (x : ℝ) :
    (p 1).eval x = (firstFormA p 0 * x + firstFormB μ p 0) * (p 0).eval x ∧
      (p (n + 2)).eval x =
        (firstFormA p (n + 1) * x + firstFormB μ p (n + 1)) * (p (n + 1)).eval x -
          firstFormC μ p (n + 1) * (p n).eval x := by
  obtain ⟨h0, h1⟩ := threeTerm_firstForm hμ hp n
  exact ⟨by simpa using congrArg (eval x) h0, by simpa using congrArg (eval x) h1⟩

/-! ## Coefficient forms of `B_n` and `C_n` -/

section CoefficientForms

variable (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) (hp : IsOrthogonal μ p)
include hint hp

/-- **The coefficient form of `B_n`** (DLMF 18.2.9; Andrews–Askey–Roy, Corollary 5.2.3). For an
orthogonal system of a measure with finite moments whose support has more than `n` points,
`B_n = (k'_{n+1} / k_{n+1} - k'_n / k_n) A_n`. -/
theorem firstFormB_eq_coeff {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) :
    firstFormB μ p n =
      ((p (n + 1)).nextCoeff / (p (n + 1)).leadingCoeff - (p n).nextCoeff / (p n).leadingCoeff) *
        firstFormA p n := by
  rw [firstFormB_eq_neg_firstFormA_mul_recB, recB_eq_coeff hint hp hn]
  ring

/-- **The sum of `B_j / A_j`.** For an orthogonal system of a measure with finite moments whose
support has more than `n` points, `∑_{j ≤ n} B_j / A_j = k'_{n+1} / k_{n+1}`. -/
theorem sum_firstFormB_div_firstFormA {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) :
    ∑ j ∈ Finset.range (n + 1), firstFormB μ p j / firstFormA p j =
      (p (n + 1)).nextCoeff / (p (n + 1)).leadingCoeff := by
  have hterm (j : ℕ) : firstFormB μ p j / firstFormA p j = -recB μ p j := by
    rw [firstFormB_eq_neg_firstFormA_mul_recB, neg_div,
      mul_div_cancel_left₀ _ (firstFormA_ne_zero (hp.ne_zero j) (hp.ne_zero (j + 1)))]
  simp only [hterm, Finset.sum_neg_distrib, sum_recB hint hp hn, neg_neg]

/-- **The coefficient form of `C_n`** for `n ≥ 2` (DLMF 18.2.9). For an orthogonal system of a
measure with finite moments whose support has more than `n + 2` points,
`C_{n+2} = (A_{n+2} k''_{n+2} + B_{n+2} k'_{n+2} - k''_{n+3}) / k_{n+1}`, where `k''_m` is the
coefficient of `x^{m-2}` in `p m`. -/
theorem firstFormC_add_two_eq_coeff {n : ℕ} (hn : ((n + 2 : ℕ) : ℕ∞) < μ.support.encard) :
    firstFormC μ p (n + 2) =
      (firstFormA p (n + 2) * (p (n + 2)).coeff n +
          firstFormB μ p (n + 2) * (p (n + 2)).nextCoeff - (p (n + 3)).coeff (n + 1)) /
        (p (n + 1)).leadingCoeff := by
  have ha := recA_ne_zero (hp.ne_zero (n + 2)) (hp.ne_zero (n + 3))
  rw [firstFormC_def, recC_add_two_eq_coeff hint hp hn, firstFormA_def, firstFormB_def]
  field_simp
  ring

/-- **The coefficient form of `C_1`** (DLMF 18.2.9). For an orthogonal system of a measure with
finite moments whose support has more than one point,
`C_1 = (B_1 k'_1 - k''_2) / k_0`, where `k''_2` is the constant coefficient of `p 2`. -/
theorem firstFormC_one_eq_coeff (hn : (1 : ℕ∞) < μ.support.encard) :
    firstFormC μ p 1 =
      (firstFormB μ p 1 * (p 1).nextCoeff - (p 2).coeff 0) / (p 0).leadingCoeff := by
  have ha := recA_ne_zero (hp.ne_zero 1) (hp.ne_zero 2)
  rw [firstFormC_def, recC_one_eq_coeff hint hp hn, firstFormB_def]
  field_simp
  ring

end CoefficientForms

/-! ## Positivity of `A_{n-1} A_n C_n` -/

/-- For nonzero `p n` and `p (n + 1)`, `A_n A_{n+1} C_{n+1} = A_{n+1}² h_{n+1} / h_n`. -/
theorem firstFormA_mul_firstFormA_mul_firstFormC_eq {n : ℕ} (hn : p n ≠ 0)
    (hn' : p (n + 1) ≠ 0) :
    firstFormA p n * firstFormA p (n + 1) * firstFormC μ p (n + 1) =
      firstFormA p (n + 1) ^ 2 * (normSq μ p (n + 1) / normSq μ p n) := by
  have hA : firstFormA p n ≠ 0 := firstFormA_ne_zero hn hn'
  rw [firstFormC_succ]
  field_simp

/-- **Positivity of `A_n A_{n+1} C_{n+1}` below the size of the support** (Andrews–Askey–Roy,
Theorem 5.2.2; DLMF 18.2.9_5). For a measure with finite moments and nonzero `p n`, `p (n + 1)`,
`p (n + 2)` such that `p n` and `p (n + 1)` have degrees less than the cardinality of the support,
`A_n A_{n+1} C_{n+1} > 0`. -/
theorem firstFormA_mul_firstFormA_mul_firstFormC_pos
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) {n : ℕ}
    (hn : p n ≠ 0) (hn' : p (n + 1) ≠ 0) (hn'' : p (n + 2) ≠ 0)
    (hdeg : ((p n).natDegree : ℕ∞) < μ.support.encard)
    (hdeg' : ((p (n + 1)).natDegree : ℕ∞) < μ.support.encard) :
    0 < firstFormA p n * firstFormA p (n + 1) * firstFormC μ p (n + 1) := by
  rw [firstFormA_mul_firstFormA_mul_firstFormC_eq hn hn']
  exact mul_pos (sq_pos_of_ne_zero (firstFormA_ne_zero hn' hn''))
    (div_pos (normSq_pos_of_natDegree_lt hint hn' hdeg')
      (normSq_pos_of_natDegree_lt hint hn hdeg))

/-- **Positivity of `A_n A_{n+1} C_{n+1}`** (Andrews–Askey–Roy, Theorem 5.2.2; DLMF 18.2.9_5).
For an orthogonal system of an orthogonality measure, `A_n A_{n+1} C_{n+1} > 0`. -/
theorem threeTerm_firstForm_pos (hμ : IsOrthogonalityMeasure μ) (hp : IsOrthogonal μ p) (n : ℕ) :
    0 < firstFormA p n * firstFormA p (n + 1) * firstFormC μ p (n + 1) :=
  firstFormA_mul_firstFormA_mul_firstFormC_pos hμ.integrable_pow (hp.ne_zero n)
    (hp.ne_zero (n + 1)) (hp.ne_zero (n + 2)) (by simp [hμ.encard_support])
    (by simp [hμ.encard_support])

/-- When `A_n` and `A_{n+1}` have the same sign (`A_n A_{n+1} > 0`), `C_{n+1} > 0`. -/
theorem firstFormC_pos_of_mul_pos (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ) {n : ℕ}
    (hA : 0 < firstFormA p n * firstFormA p (n + 1))
    (hdeg : ((p n).natDegree : ℕ∞) < μ.support.encard)
    (hdeg' : ((p (n + 1)).natDegree : ℕ∞) < μ.support.encard) :
    0 < firstFormC μ p (n + 1) := by
  have hAn : p n ≠ 0 ∧ p (n + 1) ≠ 0 :=
    not_or.1 (firstFormA_eq_zero_iff.not.1 (left_ne_zero_of_mul hA.ne'))
  have hAn1 : p (n + 1) ≠ 0 ∧ p (n + 2) ≠ 0 :=
    not_or.1 (firstFormA_eq_zero_iff.not.1 (right_ne_zero_of_mul hA.ne'))
  exact pos_of_mul_pos_right
    (firstFormA_mul_firstFormA_mul_firstFormC_pos hint hAn.left hAn.right hAn1.right hdeg hdeg')
    hA.le

/-! ## Orthonormal and monic criteria and specializations -/

/-- **The orthonormal criterion in first form.** A sequence of nonzero polynomials has `h_n = 1`
for every `n` iff `h_0 = 1` and `C_{n+1} = A_{n+1} / A_n` for every `n`, for every measure. -/
theorem forall_normSq_eq_one_iff_firstForm (hp : ∀ n, p n ≠ 0) :
    (∀ n, normSq μ p n = 1) ↔
      normSq μ p 0 = 1 ∧ ∀ n, firstFormC μ p (n + 1) = firstFormA p (n + 1) / firstFormA p n := by
  rw [forall_normSq_eq_one_iff hp]
  refine and_congr_right fun _ ↦ forall_congr' fun n ↦ ?_
  have hA : firstFormA p (n + 1) ≠ 0 := firstFormA_ne_zero (hp (n + 1)) (hp (n + 2))
  rw [firstFormC_def, ← firstFormA_def, div_eq_mul_inv, ← recA_eq_inv_firstFormA,
    mul_right_inj' hA]

/-- **The monic criterion in first form.** A sequence of polynomials is monic iff `p 0` is monic
and `A_n = 1` for every `n`. -/
theorem forall_monic_iff_firstForm :
    (∀ n, (p n).Monic) ↔ (p 0).Monic ∧ ∀ n, firstFormA p n = 1 := by
  simp only [forall_monic_iff, firstFormA_def, inv_eq_one]

/-- The first-form coefficient `A_n` of the monic system is `1`. -/
@[simp]
theorem firstFormA_monic (μ : Measure ℝ) (n : ℕ) : firstFormA (monic μ) n = 1 := by
  rw [firstFormA_def, recA_monic, inv_one]

/-- The first-form coefficient `B_n` of the monic system is `-α_n`. -/
@[simp]
theorem firstFormB_monic (μ : Measure ℝ) (n : ℕ) : firstFormB μ (monic μ) n = -alpha μ n := by
  rw [firstFormB_eq_neg_firstFormA_mul_recB, firstFormA_monic, recB_monic, one_mul]

/-- The first-form coefficient `C_n` of the monic system is `β_n`. -/
@[simp]
theorem firstFormC_monic (μ : Measure ℝ) (n : ℕ) : firstFormC μ (monic μ) n = beta μ n := by
  rw [firstFormC_def, ← firstFormA_def, firstFormA_monic, recC_monic, one_mul]

/-- The first-form coefficient `A_n` of the orthonormal system is `(√β_{n+1})⁻¹`. -/
@[simp]
theorem firstFormA_orthonormal (μ : Measure ℝ) (n : ℕ) :
    firstFormA (orthonormal μ) n = (√(beta μ (n + 1)))⁻¹ := by
  rw [firstFormA_def, recA_orthonormal]

/-- The first-form coefficient `B_n` of the orthonormal system is `-α_n / √β_{n+1}`. -/
@[simp]
theorem firstFormB_orthonormal (μ : Measure ℝ) (n : ℕ) :
    firstFormB μ (orthonormal μ) n = -(alpha μ n / √(beta μ (n + 1))) := by
  rw [firstFormB_eq_neg_firstFormA_mul_recB, firstFormA_orthonormal, recB_orthonormal,
    inv_mul_eq_div]

/-- The first-form coefficient `C_n` of the orthonormal system is `√(β_n / β_{n+1})`. -/
@[simp]
theorem firstFormC_orthonormal (μ : Measure ℝ) (n : ℕ) :
    firstFormC μ (orthonormal μ) n = √(beta μ n / beta μ (n + 1)) := by
  rw [firstFormC_def, ← firstFormA_def, firstFormA_orthonormal, recC_orthonormal,
    inv_mul_eq_div, Real.sqrt_div (beta_nonneg μ n)]

/-- **The finite orthonormal recurrence in first form.** For a measure with finite moments whose
support has more than `n + 1` points, the orthonormal polynomials satisfy
`q_{n+1} = ((√β_{n+1})⁻¹ x - α_n / √β_{n+1}) q_n - √(β_n / β_{n+1}) q_{n-1}`. -/
theorem orthonormal_succ_firstForm_of_lt_encard
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ) {n : ℕ}
    (hn : ((n + 1 : ℕ) : ℕ∞) < μ.support.encard) :
    orthonormal μ (n + 1) =
      (C (√(beta μ (n + 1)))⁻¹ * X - C (alpha μ n / √(beta μ (n + 1)))) * orthonormal μ n -
        C √(beta μ n / beta μ (n + 1)) * orthonormal μ (n - 1) := by
  have hβ : √(beta μ (n + 1)) ≠ 0 :=
    (Real.sqrt_pos.2 (beta_pos_of_lt_encard hint hn)).ne'
  have h := (firstForm_iff_secondForm hβ (alpha μ n) √(beta μ n) (orthonormal μ n)
    (orthonormal μ (n + 1)) (orthonormal μ (n - 1))).2 (X_mul_orthonormal_of_lt_encard hint hn)
  rw [Real.sqrt_div (beta_nonneg μ n), div_eq_inv_mul (√(beta μ n)),
    div_eq_inv_mul (alpha μ n)]
  simpa [sub_eq_add_neg, neg_mul] using h

/-- **The orthonormal recurrence in first form.** For an orthogonality measure,
`q_1 = ((√β_1)⁻¹ x - α_0 / √β_1) q_0` and
`q_{n+2} = ((√β_{n+2})⁻¹ x - α_{n+1} / √β_{n+2}) q_{n+1} - √(β_{n+1} / β_{n+2}) q_n`. -/
theorem orthonormal_firstForm (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    orthonormal μ 1 =
        (C (√(beta μ 1))⁻¹ * X - C (alpha μ 0 / √(beta μ 1))) * orthonormal μ 0 ∧
      orthonormal μ (n + 2) =
        (C (√(beta μ (n + 2)))⁻¹ * X - C (alpha μ (n + 1) / √(beta μ (n + 2)))) *
            orthonormal μ (n + 1) -
          C √(beta μ (n + 1) / beta μ (n + 2)) * orthonormal μ n := by
  refine ⟨?_, orthonormal_succ_firstForm_of_lt_encard hμ.integrable_pow
    (by simp [hμ.encard_support])⟩
  simpa using orthonormal_succ_firstForm_of_lt_encard hμ.integrable_pow (n := 0)
    (by simp [hμ.encard_support])

/-! ## Conversion to and from the monic recurrence -/

/-- Past the cardinality of a finite support, every member of an orthogonal system has vanishing
squared norm. -/
private theorem IsOrthogonal.normSq_eq_zero_of_encard_le
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ) (hp : IsOrthogonal μ p) {n : ℕ}
    (hn : μ.support.encard ≤ n) : normSq μ p n = 0 := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, μ.support.encard = N :=
    (ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hn)).imp
      fun _ h ↦ h.symm
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · rw [normSq_def]
    refine pairing_eq_zero_of_forall_mem_support (fun x hx ↦ ?_) _
    exact (Set.encard_eq_zero.1 hN ▸ hx).elim
  have hNn : N ≤ n := by exact_mod_cast hN ▸ hn
  set r := p n %ₘ monic μ N
  have hr_deg : r.natDegree < N := by
    rcases eq_or_ne r 0 with hr0 | hr0
    · simpa [hr0] using hNpos
    have hlt := degree_modByMonic_lt (p n) (monic_monic μ N)
    rw [degree_monic, degree_eq_natDegree hr0] at hlt
    exact_mod_cast hlt
  have hsub : ∀ x ∈ μ.support, (p n - r).eval x = 0 := fun x hx ↦ by
    have hdiv := modByMonic_add_div (p n) (monic μ N)
    have hvan := eval_monic_eq_zero_of_mem_support hint hN hx
    have hev := congrArg (eval x) hdiv
    simp only [eval_add, eval_mul, hvan, zero_mul, add_zero] at hev
    rw [eval_sub, sub_eq_zero]
    exact hev.symm
  calc normSq μ p n
      = pairing μ (p n) ((p n - r) + r) := by rw [normSq_def, sub_add_cancel]
    _ = pairing μ (p n) (p n - r) + pairing μ (p n) r := pairing_add_right hint _ _ _
    _ = 0 := by
      rw [pairing_comm, pairing_eq_zero_of_forall_mem_support hsub,
        hp.pairing_eq_zero_of_natDegree_lt hint (hr_deg.trans_le hNn), add_zero]

namespace IsOrthogonal

variable (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ) (hp : IsOrthogonal μ p)
include hint hp

/-- For a measure with finite moments and any orthogonal system `p`, the monic recurrence
coefficient `α_n` equals `-B_n / A_n`, in every degree `n`. -/
theorem alpha_eq_neg_firstFormB_div_firstFormA (n : ℕ) :
    alpha μ n = -(firstFormB μ p n / firstFormA p n) := by
  rw [← recB_eq_neg_firstFormB_div_firstFormA (hp.ne_zero n) (hp.ne_zero (n + 1))]
  rcases le_or_gt (n : ℕ∞) μ.support.encard with hn | hn
  · have hk : (p n).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (hp.ne_zero n)
    have hpn := hp.eq_C_leadingCoeff_mul_monic hint hn
    rw [alpha_def, recB_def, normSqX_eq_pairing, normSqX_eq_pairing, normSq_def, normSq_def,
      hpn, show X * (C (p n).leadingCoeff * monic μ n) = C (p n).leadingCoeff * (X * monic μ n)
        by ring,
      pairing_C_mul_left, pairing_C_mul_right, pairing_C_mul_left, pairing_C_mul_right,
      ← mul_assoc, ← mul_assoc, mul_div_mul_left _ _ (mul_ne_zero hk hk)]
  · rw [alpha_eq_zero_of_encard_le hint hn.le, recB_def,
      hp.normSq_eq_zero_of_encard_le hint hn.le, div_zero]

/-- For a measure with finite moments and any orthogonal system `p`, `B_n = -A_n α_n`, in every
degree `n`. -/
theorem firstFormB_eq_neg_firstFormA_mul_alpha (n : ℕ) :
    firstFormB μ p n = -(firstFormA p n * alpha μ n) := by
  have hA := firstFormA_ne_zero (hp.ne_zero n) (hp.ne_zero (n + 1))
  rw [hp.alpha_eq_neg_firstFormB_div_firstFormA hint n]
  field_simp

/-- For a measure with finite moments and any orthogonal system `p`,
`C_{n+1} = A_n A_{n+1} β_{n+1}`, in every degree `n`. -/
theorem firstFormC_succ_eq_mul_beta (n : ℕ) :
    firstFormC μ p (n + 1) = firstFormA p n * firstFormA p (n + 1) * beta μ (n + 1) := by
  rcases le_or_gt ((n + 1 : ℕ) : ℕ∞) μ.support.encard with hn | hn
  · have hn0 : (n : ℕ∞) ≤ μ.support.encard := (Nat.cast_le.2 n.le_succ).trans hn
    have hk0 : (p n).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (hp.ne_zero n)
    have hk1 : (p (n + 1)).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (hp.ne_zero (n + 1))
    have hN (m : ℕ) (hm : (m : ℕ∞) ≤ μ.support.encard) :
        normSq μ p m = (p m).leadingCoeff ^ 2 * normSq μ (monic μ) m := by
      rw [normSq_def]
      conv_lhs => rw [hp.eq_C_leadingCoeff_mul_monic hint hm]
      rw [pairing_C_mul_left, pairing_C_mul_right, ← normSq_def, ← mul_assoc, sq]
    rw [firstFormC_succ, firstFormA_eq_div, firstFormA_eq_div, hN (n + 1) hn, hN n hn0,
      beta_succ]
    field_simp
  · rw [beta_eq_zero_of_encard_le hint hn.le, mul_zero, firstFormC_succ,
      hp.normSq_eq_zero_of_encard_le hint hn.le, zero_div, mul_zero]

/-- For a measure with finite moments and any orthogonal system `p`, the monic recurrence
coefficient `β_{n+1}` equals `C_{n+1} / (A_n A_{n+1})`, in every degree `n`. -/
theorem beta_succ_eq_firstFormC_div (n : ℕ) :
    beta μ (n + 1) = firstFormC μ p (n + 1) / (firstFormA p n * firstFormA p (n + 1)) := by
  have hA := mul_ne_zero (firstFormA_ne_zero (hp.ne_zero n) (hp.ne_zero (n + 1)))
    (firstFormA_ne_zero (hp.ne_zero (n + 1)) (hp.ne_zero (n + 2)))
  rw [hp.firstFormC_succ_eq_mul_beta hint n, mul_div_cancel_left₀ _ hA]

/-- **Conversion to the monic recurrence polynomials.** For an orthogonal system `p` of a measure
with finite moments whose support has at least `n` points, `p_n / k_n` is the monic recurrence
polynomial `monicThreeTerm` with `α_k = -B_k / A_k` and `β_k = C_k / (A_{k-1} A_k)`. -/
theorem eq_C_leadingCoeff_mul_monicThreeTerm_firstForm {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) :
    p n = C (p n).leadingCoeff *
      monicThreeTerm (fun k ↦ -(firstFormB μ p k / firstFormA p k))
        (fun k ↦ firstFormC μ p k / (firstFormA p (k - 1) * firstFormA p k)) n := by
  nth_rw 1 [hp.eq_C_leadingCoeff_mul_monicThreeTerm hint hn]
  congr 1
  refine monicThreeTerm_congr (fun k _ ↦ recB_eq_neg_firstFormB_div_firstFormA
    (hp.ne_zero k) (hp.ne_zero (k + 1))) fun k _ _ ↦ ?_
  rw [recA_eq_inv_firstFormA, recC_eq_firstFormC_div_firstFormA (hp.ne_zero k) (hp.ne_zero (k + 1)),
    inv_mul_eq_div, div_div, mul_comm (firstFormA p k)]

end IsOrthogonal

/-! ## Checks -/

section Checks

/-- Legendre check: with `k_{n+1} / k_n = (2n + 1) / (n + 1)`, `h'_n = 0`, and
`h_n = 2 / (2n + 1)`, the first-form coefficients are
`A_n = (2n + 1) / (n + 1)`, `B_n = 0`, `C_{n+1} = (n + 1) / (n + 2)`. -/
example (μ : Measure ℝ) (p : ℕ → ℝ[X])
    (hk : ∀ n, (p (n + 1)).leadingCoeff / (p n).leadingCoeff = (2 * n + 1 : ℝ) / (n + 1))
    (hX : ∀ n, normSqX μ p n = 0)
    (hN : ∀ n, normSq μ p n = 2 / (2 * n + 1 : ℝ)) (n : ℕ) :
    firstFormA p n = (2 * n + 1 : ℝ) / (n + 1) ∧
      firstFormB μ p n = 0 ∧
      firstFormC μ p (n + 1) = (n + 1 : ℝ) / (n + 2) := by
  have hA (m : ℕ) : firstFormA p m = (2 * m + 1 : ℝ) / (m + 1) := by
    rw [firstFormA_eq_div, hk]
  refine ⟨hA n, ?_, ?_⟩
  · simp [firstFormB_eq_neg_normSqX_div, hX]
  · rw [firstFormC_succ, hA (n + 1), hA n, hN (n + 1), hN n]
    have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * ((n + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have h3 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h4 : (((n + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    push_cast at h2 h4 ⊢
    field_simp
    ring

/-- Hermite check: for the monic probabilists' Hermite polynomials `He_n` with `h_n = n!` and
`h'_n = 0`, the first-form coefficients are `A_n = 1`, `B_n = 0`, `C_n = n`. -/
example (μ : Measure ℝ)
    (hX : ∀ n, normSqX μ (fun k ↦ (hermite k).map (Int.castRingHom ℝ)) n = 0)
    (hN : ∀ n, normSq μ (fun k ↦ (hermite k).map (Int.castRingHom ℝ)) n = n.factorial)
    (n : ℕ) :
    let He : ℕ → ℝ[X] := fun k ↦ (hermite k).map (Int.castRingHom ℝ)
    firstFormA He n = 1 ∧ firstFormB μ He n = 0 ∧ firstFormC μ He n = n := by
  intro He
  have hmon (k : ℕ) : (He k).Monic := (hermite_monic k).map _
  have hA (k : ℕ) : firstFormA He k = 1 :=
    (forall_monic_iff_firstForm.1 hmon).right k
  refine ⟨hA n, by rw [firstFormB_eq_neg_normSqX_div, hX n]; simp, ?_⟩
  cases n with
  | zero => simp
  | succ m =>
    rw [firstFormC_succ, hA (m + 1), hA m, div_one, one_mul, hN (m + 1), hN m,
      Nat.factorial_succ, Nat.cast_mul, mul_div_cancel_right₀ _
        (Nat.cast_ne_zero.2 m.factorial_ne_zero)]

/-- Laguerre check (DLMF Table 18.9.1) with sign check at `α = 1/2`, `n = 1`:
`A_n = -1 / (n + 1)`, `B_n = (2n + α + 1) / (n + 1)`, `C_{n+1} = (n + 1 + α) / (n + 2)`; at
`α = 1/2`, `n = 1` this gives `(A_1, B_1, C_1) = (-1/2, 7/4, 3/4)` with `B_1 ≠ -7/4`. -/
example (μ : Measure ℝ) (p : ℕ → ℝ[X]) (α : ℝ)
    (hk : ∀ n, (p n).leadingCoeff = (-1 : ℝ) ^ n / n.factorial)
    (hB : ∀ n, recB μ p n = 2 * n + α + 1)
    (hN : ∀ n, normSq μ p (n + 1) / normSq μ p n = (n + 1 + α) / (n + 1)) :
    (∀ n, firstFormA p n = -(1 : ℝ) / (n + 1)) ∧
      (∀ n, firstFormB μ p n = (2 * n + α + 1) / (n + 1)) ∧
      (∀ n, firstFormC μ p (n + 1) = (n + 1 + α) / (n + 2)) ∧
      (α = 1 / 2 → firstFormA p 1 = -(1 / 2) ∧ firstFormB μ p 1 = 7 / 4 ∧
        firstFormC μ p 1 = 3 / 4 ∧ firstFormB μ p 1 ≠ -(7 / 4)) := by
  have hA (n : ℕ) : firstFormA p n = -(1 : ℝ) / (n + 1) := by
    rw [firstFormA_eq_div, hk (n + 1), hk n, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  have hB' (n : ℕ) : firstFormB μ p n = (2 * n + α + 1) / (n + 1) := by
    rw [firstFormB_eq_neg_firstFormA_mul_recB, hA n, hB n]
    ring
  have hC' (n : ℕ) : firstFormC μ p (n + 1) = (n + 1 + α) / (n + 2) := by
    rw [firstFormC_succ, hA (n + 1), hA n, hN n]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  refine ⟨hA, hB', hC', fun hα ↦ ?_⟩
  rw [hA 1, hB' 1, hC' 0, hα]
  norm_num

/-- Helper for the two-point check `μ = δ_0 + δ_1`: `h_0 = 2`, `α_0 = 1/2`, `β_1 = 1/4`. -/
private theorem dirac_zero_add_one_constants :
    let μ : Measure ℝ := Measure.dirac 0 + Measure.dirac 1
    normSq μ (monic μ) 0 = 2 ∧ alpha μ 0 = 1 / 2 ∧ beta μ 1 = 1 / 4 := by
  intro μ
  have hint (f : ℝ → ℝ) : ∫ x, f x ∂μ = f 0 + f 1 := by
    rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac]
  have h0 : normSq μ (monic μ) 0 = 2 := by
    rw [normSq_def, pairing_def, hint]; simp; norm_num
  have hα0 : alpha μ 0 = 1 / 2 := by
    rw [alpha_def, normSqX_def, h0, hint]; simp
  have h1 : normSq μ (monic μ) 1 = 1 / 2 := by
    rw [normSq_def, monic_one_eq_X_sub_C_alpha, hα0, pairing_def, hint]; simp; norm_num
  exact ⟨h0, hα0, by rw [beta_succ, h1, h0]; norm_num⟩

/-- Two-point measure `μ = δ_0 + δ_1`: checks for the monic system (`k_n = 1`), the orthonormal
system (`h_n = 1`), and sign-flip invariance of `A_0 A_1 C_1` when `p_2` is negated (making
`C_1 < 0` while `A_0 A_1 C_1 > 0`). -/
example :
    let μ : Measure ℝ := Measure.dirac 0 + Measure.dirac 1
    let q : ℕ → ℝ[X] := fun n ↦ C (if n = 2 then (-1 : ℝ) else 1) * monic μ n
    firstFormA (monic μ) 0 = 1 ∧ firstFormB μ (monic μ) 0 = -(1 / 2) ∧
      firstFormC μ (monic μ) 1 = 1 / 4 ∧
      firstFormA (orthonormal μ) 0 = 2 ∧ firstFormB μ (orthonormal μ) 0 = -1 ∧
      firstFormC μ q 1 = -(1 / 4) ∧
      0 < firstFormA q 0 * firstFormA q 1 * firstFormC μ q 1 := by
  intro μ q
  obtain ⟨_, hα0, hβ1⟩ := dirac_zero_add_one_constants
  have hsq : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hAq0 : firstFormA q 0 = 1 := by simp [q, firstFormA_C_mul]
  have hAq1 : firstFormA q 1 = -1 := by simp [q, firstFormA_C_mul]
  have hCq1 : firstFormC μ q 1 = -(1 / 4) := by
    rw [firstFormC_C_mul_succ (d := fun n ↦ if n = 2 then (-1 : ℝ) else 1) (n := 0) (by norm_num),
      firstFormC_monic, hβ1]
    norm_num
  refine ⟨firstFormA_monic μ 0, by rw [firstFormB_monic, hα0],
    by rw [firstFormC_monic, hβ1], by rw [firstFormA_orthonormal, hβ1, hsq]; norm_num,
    by rw [firstFormB_orthonormal, hα0, hβ1, hsq]; norm_num, hCq1,
    by rw [hAq0, hAq1, hCq1]; norm_num⟩

/-- Sharpness of `p (n + 1) ≠ 0` in `recC_eq_firstFormC_div_firstFormA`, `p (n + 2) ≠ 0` in
`firstFormA_mul_firstFormA_mul_firstFormC_pos`, and `d (n + 1) ≠ 0` in `firstFormC_C_mul_succ`
on `μ = δ_0 + δ_1`. -/
example :
    let μ : Measure ℝ := Measure.dirac 0 + Measure.dirac 1
    let d : ℕ → ℝ := fun n ↦ if n = 1 then 0 else 1
    let p : ℕ → ℝ[X] := fun n ↦ if n < 2 then monic μ n else 0
    recC μ p 1 ≠ firstFormC μ p 1 / firstFormA p 1 ∧
      ¬(0 < firstFormA p 0 * firstFormA p 1 * firstFormC μ p 1) ∧
      firstFormC μ (fun k ↦ C (d k) * monic μ k) 1 ≠
        d 2 / d 0 * firstFormC μ (monic μ) 1 := by
  intro μ d p
  obtain ⟨_, _, hβ1⟩ := dirac_zero_add_one_constants
  have hA1 : firstFormA p 1 = 0 := by rw [firstFormA_eq_zero_iff]; right; simp [p]
  have hC1 : firstFormC μ p 1 = 0 := by rw [firstFormC_def, ← firstFormA_def, hA1, zero_mul]
  have hc1 : recC μ p 1 = 1 / 4 := by
    have hp0 : p 0 = monic μ 0 := by simp [p]
    have hp1 : p 1 = monic μ 1 := by simp [p]
    have hrecA0 : recA p 0 = 1 := by rw [recA_def, hp0, hp1, ← recA_def, recA_monic]
    rw [recC_succ, hrecA0, one_mul, normSq_def, normSq_def, hp0, hp1, ← normSq_def, ← normSq_def,
      ← beta_succ, hβ1]
  refine ⟨by rw [hc1, hC1, hA1]; norm_num, by rw [hA1, hC1]; norm_num, ?_⟩
  have hCd : firstFormC μ (fun k ↦ C (d k) * monic μ k) 1 = 0 := by
    rw [firstFormC_succ, firstFormA_C_mul]
    simp [d]
  rw [hCd, firstFormC_monic, hβ1]
  simp [d]

/-- Helper for the `δ_0` sharpness check: `p_0 = 1`, `p_1 = X`, `p_{k+2} = X^{k+2} + X` is a monic
orthogonal system for `δ_0`. -/
private theorem isOrthogonal_dirac_zero_perturbed :
    let p : ℕ → ℝ[X] := fun n ↦ match n with | 0 => 1 | 1 => X | k + 2 => X ^ (k + 2) + X
    (∀ n, (p n).Monic) ∧ IsOrthogonal (Measure.dirac (0 : ℝ)) p := by
  intro p
  have hmon (n : ℕ) : (p n).Monic ∧ (p n).natDegree = n := by
    match n with
    | 0 => exact ⟨Polynomial.monic_one, natDegree_one⟩
    | 1 => exact ⟨monic_X, natDegree_X⟩
    | k + 2 =>
      have hlt : (X : ℝ[X]).degree < (X ^ (k + 2) : ℝ[X]).degree := by
        rw [degree_X, degree_X_pow]; exact_mod_cast (by omega : 1 < k + 2)
      exact ⟨(monic_X_pow (k + 2)).add_of_left hlt, by
        rw [natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt hlt), natDegree_X_pow]⟩
  have hev (n : ℕ) (hn : n ≠ 0) : (p n).eval 0 = 0 := by
    cases n with
    | zero => exact (hn rfl).elim
    | succ k => cases k <;> simp [p]
  refine ⟨fun n ↦ (hmon n).left, fun n ↦ (hmon n).right, fun n ↦ (hmon n).left.ne_zero,
    fun m n hmn ↦ ?_⟩
  rw [pairing_def, integral_dirac]
  rcases eq_or_ne m 0 with rfl | hm
  · simp [hev n hmn.symm]
  · simp [hev m hm]

/-- Sharpness of `(n : ℕ∞) < μ.support.encard` in `IsOrthogonal.succ_eq_of_lt_encard`,
`firstFormB_eq_coeff`, and `firstFormA_mul_firstFormA_mul_firstFormC_pos`, and of
`(n : ℕ∞) ≤ μ.support.encard` in `IsOrthogonal.eq_C_leadingCoeff_mul_monicThreeTerm_firstForm`:
for `μ = δ_0` (support of cardinality `1`) and `p_0 = 1`, `p_1 = X`, `p_{n+2} = X^{n+2} + X`,
all four conclusions fail past the support cardinality. -/
example :
    let μ : Measure ℝ := Measure.dirac 0
    let p : ℕ → ℝ[X] := fun n ↦ match n with | 0 => 1 | 1 => X | k + 2 => X ^ (k + 2) + X
    IsOrthogonal μ p ∧
      p 2 ≠ (C (firstFormA p 1) * X + C (firstFormB μ p 1)) * p 1 -
        C (firstFormC μ p 1) * p 0 ∧
      firstFormB μ p 1 ≠
        ((p 2).nextCoeff / (p 2).leadingCoeff - (p 1).nextCoeff / (p 1).leadingCoeff) *
          firstFormA p 1 ∧
      ¬(0 < firstFormA p 0 * firstFormA p 1 * firstFormC μ p 1) ∧
      p 2 ≠ C (p 2).leadingCoeff *
        monicThreeTerm (fun k ↦ -(firstFormB μ p k / firstFormA p k))
          (fun k ↦ firstFormC μ p k / (firstFormA p (k - 1) * firstFormA p k)) 2 := by
  intro μ p
  obtain ⟨hmon, hp⟩ := isOrthogonal_dirac_zero_perturbed
  have hA (n : ℕ) : firstFormA p n = 1 := (forall_monic_iff_firstForm.1 hmon).right n
  have hN1 : normSq μ p 1 = 0 := by simp [μ, p, normSq_def, pairing_def]
  have hB0 : firstFormB μ p 0 = 0 := by simp [μ, p, firstFormB_eq_neg_normSqX_div, normSqX_def]
  have hB1 : firstFormB μ p 1 = 0 := by simp [firstFormB_eq_neg_normSqX_div, hN1]
  have hC1 : firstFormC μ p 1 = 0 := by simp [firstFormC_succ, hN1]
  refine ⟨hp, ?_, ?_, by rw [hA 0, hA 1, hC1]; norm_num, ?_⟩
  · intro h; have hc := congrArg (fun q : ℝ[X] ↦ q.coeff 1) h; rw [hA 1, hB1, hC1] at hc
    simp [p] at hc
  · rw [hB1, hp.nextCoeff_succ 1, hp.nextCoeff_succ 0, (hmon 2).leadingCoeff, (hmon 1).leadingCoeff,
      hA 1]
    simp [coeff_X]
  · intro h; have hc := congrArg (fun q : ℝ[X] ↦ q.coeff 1) h
    rw [monicThreeTerm_two, (hmon 2).leadingCoeff, hA 0, hA 1, hB0, hB1, hC1] at hc
    simp [p] at hc

/-- Integration against `⊤ • δ_0 + δ_1`: functions nonzero at `0` have Bochner integral `0`,
while functions vanishing at `0` integrate to `f 1`. -/
private theorem integral_top_dirac_zero_add_one (f : ℝ → ℝ) :
    ∫ x, f x ∂((⊤ : ENNReal) • Measure.dirac 0 + Measure.dirac 1) =
      if f 0 = 0 then f 1 else 0 := by
  set μ : Measure ℝ := (⊤ : ENNReal) • Measure.dirac 0 + Measure.dirac 1
  split_ifs with hf0
  · have hae : f =ᵐ[(⊤ : ENNReal) • Measure.dirac (0 : ℝ)] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      simp [hf0]
    have h0 : Integrable f ((⊤ : ENNReal) • Measure.dirac (0 : ℝ)) :=
      (integrable_zero _ _ _).congr hae.symm
    rw [integral_add_measure h0 (integrable_dirac (by simp)), integral_congr_ae hae]
    simp only [Pi.zero_apply, integral_zero, zero_add, integral_dirac]
  · refine integral_undef fun hint ↦ ?_
    have hfin := hint.hasFiniteIntegral
    dsimp only [HasFiniteIntegral] at hfin
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
      ENNReal.top_mul (by simp [hf0]), top_add] at hfin
    exact hfin.ne rfl

/-- Sharpness of the finite-moment hypothesis in
`IsOrthogonal.alpha_eq_neg_firstFormB_div_firstFormA` and
`IsOrthogonal.firstFormB_eq_neg_firstFormA_mul_alpha`: for `μ = ⊤ • δ_0 + δ_1` and the
orthogonal system `p_0 = 1`, `p_1 = X - 1`, `p_{k+2} = X^{k+2} - X`, we have `α_1 = 1` while
`-B_1 / A_1 = 0`. -/
example :
    let μ : Measure ℝ := (⊤ : ENNReal) • Measure.dirac 0 + Measure.dirac 1
    let p : ℕ → ℝ[X] := fun n ↦ match n with | 0 => 1 | 1 => X - 1 | k + 2 => X ^ (k + 2) - X
    IsOrthogonal μ p ∧ alpha μ 1 = 1 ∧ firstFormB μ p 1 = 0 ∧
      alpha μ 1 ≠ -(firstFormB μ p 1 / firstFormA p 1) := by
  intro μ p
  have hdeg (n : ℕ) : (p n).Monic ∧ (p n).natDegree = n := by
    match n with
    | 0 => exact ⟨Polynomial.monic_one, natDegree_one⟩
    | 1 => exact ⟨monic_X_sub_C 1, natDegree_X_sub_C 1⟩
    | k + 2 =>
      have hlt : (X : ℝ[X]).degree < (X ^ (k + 2) : ℝ[X]).degree := by
        rw [degree_X, degree_X_pow]; exact_mod_cast (by omega : 1 < k + 2)
      exact ⟨(monic_X_pow (k + 2)).sub_of_left hlt, by
        rw [natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hlt), natDegree_X_pow]⟩
  have hp : IsOrthogonal μ p := ⟨fun n ↦ (hdeg n).right, fun n ↦ (hdeg n).left.ne_zero,
    fun m n hmn ↦ by
      rw [pairing_def, integral_top_dirac_zero_add_one]
      match m, n with
      | 0, 1 | 1, 0 | 0, k + 2 | k + 2, 0 | 1, k + 2 | k + 2, 1 | j + 2, k + 2 => simp [p]⟩
  have hm1 : monic μ 1 = X := by
    rw [monic_one, show μ.real Set.univ = 0 by simp [μ, Measure.real], div_zero, C_0, sub_zero]
  have hα1 : alpha μ 1 = 1 := by
    rw [alpha_def, normSqX_def, normSq_def, pairing_def, hm1, integral_top_dirac_zero_add_one,
      integral_top_dirac_zero_add_one]
    simp
  have hB1 : firstFormB μ p 1 = 0 := by
    rw [firstFormB_eq_neg_normSqX_div, normSq_def, pairing_def, integral_top_dirac_zero_add_one]
    simp [p]
  exact ⟨hp, hα1, hB1, by rw [hα1, hB1]; simp⟩

/-- Sharpness of the nonvanishing hypotheses in `recB_eq_neg_firstFormB_div_firstFormA` and
`forall_normSq_eq_one_iff_firstForm`: for `μ = δ_1` and `p_0 = 1`, `p_{n+1} = 0`, we have
`b_0 = 1 ≠ 0 = -B_0 / A_0`, and `h_0 = 1` with `C_{n+1} = A_{n+1} / A_n` for all `n`, yet
`h_1 = 0 ≠ 1`. -/
example :
    let μ : Measure ℝ := Measure.dirac 1
    let p : ℕ → ℝ[X] := fun n ↦ if n = 0 then 1 else 0
    recB μ p 0 ≠ -(firstFormB μ p 0 / firstFormA p 0) ∧
      normSq μ p 0 = 1 ∧
      (∀ n, firstFormC μ p (n + 1) = firstFormA p (n + 1) / firstFormA p n) ∧
      normSq μ p 1 ≠ 1 := by
  intro μ p
  have hA (n : ℕ) : firstFormA p n = 0 := by
    rw [firstFormA_eq_zero_iff]; right; simp [p]
  refine ⟨?_, by simp [μ, p, normSq_def, pairing_def],
    fun n ↦ by simp [firstFormC_succ, hA], by simp [μ, p, normSq_def, pairing_def]⟩
  simp [μ, p, recB_def, normSqX_def, normSq_def, pairing_def, hA]

end Checks

end TauCeti.OrthogonalPolynomials
