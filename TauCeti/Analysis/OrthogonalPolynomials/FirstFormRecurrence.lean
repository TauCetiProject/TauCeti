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
for `p_{n+1}` yields the *first form* of the three-term recurrence (DLMF 18.2.8,
Andrews–Askey–Roy, Theorem 5.2.2). For infinite support this gives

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

For finite support of size `N`, the recurrence solving for `p_{n+1}` and the expression for
`B_n` in terms of next coefficients require `n < N`. The normalized recurrence also holds for
`n + 1 ≥ N`: the next normalized polynomial and both terms on the right then vanish.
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
* `firstFormA_mul_firstFormA_mul_firstFormC_pos`,
  `IsOrthogonal.firstFormA_mul_firstFormA_mul_firstFormC_pos`,
  `firstFormC_pos_of_mul_pos`: positivity `A_n A_{n+1} C_{n+1} > 0` (DLMF 18.2.9_5).
* `forall_normSq_eq_one_iff_firstForm`, `forall_monic_iff_firstForm`: the orthonormal and monic
  criteria in first form.
* `firstFormA_monic`, `firstFormB_monic`, `firstFormC_monic`, `firstFormA_orthonormal`,
  `firstFormB_orthonormal`, `firstFormC_orthonormal`, `orthonormal_succ_firstForm`,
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

/-- If `p (n + 1)` is nonzero, `b_n = -B_n / A_n`. -/
theorem recB_eq_neg_firstFormB_div_firstFormA {n : ℕ} (hn' : p (n + 1) ≠ 0) :
    recB μ p n = -(firstFormB μ p n / firstFormA p n) := by
  by_cases hn : p n = 0
  · simp [recB_def, firstFormB_def, normSq_def, hn]
  rw [firstFormB_eq_neg_firstFormA_mul_recB, neg_div, neg_neg,
    mul_div_cancel_left₀ _ (firstFormA_ne_zero hn hn')]

/-- If `p (n + 1)` is nonzero, `c_n = C_n / A_n`. -/
theorem recC_eq_firstFormC_div_firstFormA {n : ℕ} (hn' : p (n + 1) ≠ 0) :
    recC μ p n = firstFormC μ p n / firstFormA p n := by
  by_cases hn : p n = 0
  · simp [recC_def, firstFormC_def, normSq_def, hn]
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
  rw [firstFormB_eq_neg_firstFormA_mul_recB, firstFormB_eq_neg_firstFormA_mul_recB,
    firstFormA_C_mul, recB_C_mul hd rfl]
  ring

/-- Rescaling `p_k ↦ d_k p_k` with `d_{n+1} ≠ 0` multiplies `C_{n+1}` by `d_{n+2} / d_n`. -/
theorem firstFormC_C_mul_succ {d : ℕ → ℝ} {n : ℕ} (hd : d (n + 1) ≠ 0) :
    firstFormC μ (fun k ↦ C (d k) * p k) (n + 1) =
      d (n + 2) / d n * firstFormC μ p (n + 1) := by
  by_cases hd0 : d n = 0
  · simp [firstFormC_succ, firstFormA_C_mul, hd0]
  have hN (k : ℕ) := normSq_C_mul (μ := μ) (p := fun j ↦ C (d j) * p j)
    (q := p) (n := k) (c := d k) rfl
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
    rw [recB_eq_neg_firstFormB_div_firstFormA (hp.ne_zero (j + 1)), neg_neg]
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

/-- `A_n A_{n+1} C_{n+1} = A_{n+1}² h_{n+1} / h_n`, including zero polynomials. -/
theorem firstFormA_mul_firstFormA_mul_firstFormC_eq (μ : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) :
    firstFormA p n * firstFormA p (n + 1) * firstFormC μ p (n + 1) =
      firstFormA p (n + 1) ^ 2 * (normSq μ p (n + 1) / normSq μ p n) := by
  by_cases hA : firstFormA p n = 0
  · rw [hA, zero_mul, zero_mul]
    rcases firstFormA_eq_zero_iff.mp hA with h | h <;> simp [normSq_def, h]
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
  rw [firstFormA_mul_firstFormA_mul_firstFormC_eq]
  exact mul_pos (sq_pos_of_ne_zero (firstFormA_ne_zero hn' hn''))
    (div_pos (normSq_pos_of_natDegree_lt hint hn' hdeg')
      (normSq_pos_of_natDegree_lt hint hn hdeg))

/-- **Positivity of `A_n A_{n+1} C_{n+1}`** (Andrews–Askey–Roy, Theorem 5.2.2; DLMF 18.2.9_5).
For an orthogonal system of an orthogonality measure, `A_n A_{n+1} C_{n+1} > 0`. -/
theorem IsOrthogonal.firstFormA_mul_firstFormA_mul_firstFormC_pos
    (hp : IsOrthogonal μ p) (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    0 < firstFormA p n * firstFormA p (n + 1) * firstFormC μ p (n + 1) :=
  OrthogonalPolynomials.firstFormA_mul_firstFormA_mul_firstFormC_pos hμ.integrable_pow
    (hp.ne_zero n)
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

/-- **The orthonormal recurrence in first form.** With finite moments,
`q_{n+1} = ((√β_{n+1})⁻¹ x - α_n / √β_{n+1}) q_n - √(β_n / β_{n+1}) q_{n-1}`.
At and beyond the support size, `q_{n+1}` and both coefficients are zero. -/
theorem orthonormal_succ_firstForm
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ) (n : ℕ) :
    orthonormal μ (n + 1) =
      (C (√(beta μ (n + 1)))⁻¹ * X - C (alpha μ n / √(beta μ (n + 1)))) * orthonormal μ n -
        C √(beta μ n / beta μ (n + 1)) * orthonormal μ (n - 1) := by
  by_cases hn : ((n + 1 : ℕ) : ℕ∞) < μ.support.encard
  swap
  · rw [orthonormal_eq_zero_of_encard_le hint (not_lt.mp hn),
      beta_eq_zero_of_encard_le hint (not_lt.mp hn)]
    simp
  have hβ : √(beta μ (n + 1)) ≠ 0 :=
    (Real.sqrt_pos.2 (beta_pos_of_lt_encard hint hn)).ne'
  have h := (firstForm_iff_secondForm hβ (alpha μ n) √(beta μ n) (orthonormal μ n)
    (orthonormal μ (n + 1)) (orthonormal μ (n - 1))).2 (X_mul_orthonormal_of_lt_encard hint hn)
  rw [Real.sqrt_div (beta_nonneg μ n), div_eq_inv_mul (√(beta μ n)),
    div_eq_inv_mul (alpha μ n)]
  simpa [sub_eq_add_neg, neg_mul] using h

/-- **The initial and subsequent orthonormal recurrences.** With finite moments,
`q_1 = ((√β_1)⁻¹ x - α_0 / √β_1) q_0` and
`q_{n+2} = ((√β_{n+2})⁻¹ x - α_{n+1} / √β_{n+2}) q_{n+1} - √(β_{n+1} / β_{n+2}) q_n`. -/
theorem orthonormal_firstForm (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ) (n : ℕ) :
    orthonormal μ 1 =
        (C (√(beta μ 1))⁻¹ * X - C (alpha μ 0 / √(beta μ 1))) * orthonormal μ 0 ∧
      orthonormal μ (n + 2) =
        (C (√(beta μ (n + 2)))⁻¹ * X - C (alpha μ (n + 1) / √(beta μ (n + 2)))) *
            orthonormal μ (n + 1) -
          C √(beta μ (n + 1) / beta μ (n + 2)) * orthonormal μ n := by
  refine ⟨?_, orthonormal_succ_firstForm hint (n + 1)⟩
  simpa using orthonormal_succ_firstForm hint 0

/-! ## Conversion to and from the monic recurrence -/

namespace IsOrthogonal

variable (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ) (hp : IsOrthogonal μ p)
include hint hp

/-- For a measure with finite moments and any orthogonal system `p`, the monic recurrence
coefficient `α_n` equals `-B_n / A_n`, in every degree `n`. -/
theorem alpha_eq_neg_firstFormB_div_firstFormA (n : ℕ) :
    alpha μ n = -(firstFormB μ p n / firstFormA p n) := by
  rw [← hp.recB_eq_alpha hint n, recB_eq_neg_firstFormB_div_firstFormA (hp.ne_zero (n + 1))]

/-- For a measure with finite moments and any orthogonal system `p`, `B_n = -A_n α_n`, in every
degree `n`. -/
theorem firstFormB_eq_neg_firstFormA_mul_alpha (n : ℕ) :
    firstFormB μ p n = -(firstFormA p n * alpha μ n) := by
  rw [firstFormB_eq_neg_firstFormA_mul_recB, hp.recB_eq_alpha hint]

/-- For a measure with finite moments and any orthogonal system `p`,
`C_{n+1} = A_n A_{n+1} β_{n+1}`, in every degree `n`. -/
theorem firstFormC_succ_eq_mul_beta (n : ℕ) :
    firstFormC μ p (n + 1) = firstFormA p n * firstFormA p (n + 1) * beta μ (n + 1) := by
  rcases le_or_gt ((n + 1 : ℕ) : ℕ∞) μ.support.encard with hn | hn
  · have hn0 : (n : ℕ∞) ≤ μ.support.encard := (Nat.cast_le.2 n.le_succ).trans hn
    have hk0 : (p n).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (hp.ne_zero n)
    have hk1 : (p (n + 1)).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (hp.ne_zero (n + 1))
    have hN (m : ℕ) (hm : (m : ℕ∞) ≤ μ.support.encard) :=
      normSq_C_mul (μ := μ) (q := monic μ) (hp.eq_C_leadingCoeff_mul_monic hint hm)
    rw [firstFormC_succ, firstFormA_eq_div, firstFormA_eq_div, hN (n + 1) hn, hN n hn0,
      beta_succ]
    field_simp
  · rw [beta_eq_zero_of_encard_le hint hn.le, mul_zero, firstFormC_succ,
      hp.normSq_eq_zero_of_encard_support_le hn.le, zero_div, mul_zero]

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
    (hp.ne_zero (k + 1))) fun k _ _ ↦ ?_
  rw [recA_eq_inv_firstFormA, recC_eq_firstFormC_div_firstFormA (hp.ne_zero (k + 1)),
    inv_mul_eq_div, div_div, mul_comm (firstFormA p k)]

end IsOrthogonal

end TauCeti.OrthogonalPolynomials
