/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.System

/-!
# The three-term recurrence of an orthogonal system

Let `p` be an orthogonal system for an orthogonality measure `μ`, with leading coefficients
`k_n`, next coefficients `k'_n` (Mathlib's `nextCoeff`), squared norms `h_n = ⟨p_n, p_n⟩` and
moments `h'_n = ∫ x p_n(x)² dμ(x)`. Multiplication by `x` raises the degree by one and is
symmetric for the pairing, so in the finite orthogonal expansion of `x p_n` only the members
`p_{n+1}`, `p_n` and `p_{n-1}` survive. This gives the three-term recurrence in its second form
(DLMF 18.2.10)
`x p_n = a_n p_{n+1} + b_n p_n + c_n p_{n-1}`, with
`a_n = k_n / k_{n+1}`, `b_n = h'_n / h_n`, `c_0 = 0` and `c_n = a_{n-1} h_n / h_{n-1}` for
`n ≥ 1`. Comparing the coefficients of `xⁿ` and `x^{n-1}` gives the coefficient forms of `b_n`
and `c_n` (DLMF 18.2.11); telescoping the first one gives `∑_{j ≤ n} b_j = -k'_{n+1}/k_{n+1}`
(DLMF 18.2.11_1, which prints the opposite sign).

## Main definitions

* `TauCeti.OrthogonalPolynomials.recA p n`: `a_n = k_n / k_{n+1}`.
* `TauCeti.OrthogonalPolynomials.recB μ p n`: `b_n = h'_n / h_n`.
* `TauCeti.OrthogonalPolynomials.recC μ p n`: `c_0 = 0` and `c_n = a_{n-1} h_n / h_{n-1}`.

## Main results

* `recA_eq_zero_iff`: `a_n = 0` iff `p n = 0` or `p (n + 1) = 0`.
* `IsOrthogonal.pairing_X_mul_eq_zero`: `⟨x p_n, p_m⟩ = 0` for `m + 1 < n`.
* `IsOrthogonal.pairing_X_mul_succ`: `⟨x p_n, p_{n+1}⟩ = a_n h_{n+1}`, and
  `IsOrthogonal.pairing_X_mul_pred`: `⟨x p_{n+1}, p_n⟩ = a_n h_{n+1}`.
* `X_mul_eq_recurrence`: the second form of the recurrence, `x p_0 = a_0 p_1 + b_0 p_0` and
  `x p_{n+1} = a_{n+1} p_{n+2} + b_{n+1} p_{n+1} + c_{n+1} p_n`.
* `recB_eq_coeff`: `b_n = k'_n/k_n - k'_{n+1}/k_{n+1}`.
* `recC_add_two_eq_coeff`, `recC_one_eq_coeff`: `c_n` in terms of the coefficients of `x^{n-2}`
  in `p_n` and of `x^{n-1}` in `p_{n+1}`.
* `sum_recB`: `∑_{j ≤ n} b_j = -k'_{n+1}/k_{n+1}`.
* `recA_mul_recC_pos`: `a_n c_{n+1} > 0` (DLMF 18.2.11_2).
* `forall_normSq_eq_one_iff`: a sequence of nonzero polynomials has `h_n = 1` for all `n` iff
  `h_0 = 1` and `c_{n+1} = a_n` for all `n`.
* `forall_monic_iff`: a sequence of polynomials is monic iff `p_0` is monic and `a_n = 1` for
  all `n`.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Proposition 5.6, p. 98 (orthonormal case).
* *NIST Digital Library of Mathematical Functions*, §18.2(iv), 18.2.10–18.2.11_2.

The expansion of `x p_n` and the identification of its coefficients follow the three-term
recurrence of B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/OrthogonalPolynomials/Basic/General.lean` (`three_term_recurrence`, `repr_X_mul_top`,
`repr_X_mul_symm`) and `DLMF/OrthogonalPolynomials/GeneralRecurrenceCoefficients.lean`
(`three_term_recurrence_explicit`), adapted with AI assistance to the finite orthogonal expansion
`eq_sum_pairing`.
-/

public section

open MeasureTheory Polynomial

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ} {p : ℕ → ℝ[X]}

/-- The recurrence coefficient `a_n = k_n / k_{n+1}`, the ratio of the leading coefficients of
`p n` and `p (n + 1)` (DLMF 18.2.11). -/
noncomputable def recA (p : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  (p n).leadingCoeff / (p (n + 1)).leadingCoeff

/-- The recurrence coefficient `b_n = h'_n / h_n` (DLMF 18.2.11). -/
noncomputable def recB (μ : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  normSqX μ p n / normSq μ p n

/-- The recurrence coefficient `c_n = a_{n-1} h_n / h_{n-1}` for `n ≥ 1`, and `c_0 = 0`
(DLMF 18.2.11). -/
noncomputable def recC (μ : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  if n = 0 then 0 else recA p (n - 1) * normSq μ p n / normSq μ p (n - 1)

/-- `a_n` is the ratio `k_n / k_{n+1}` of leading coefficients. -/
theorem recA_def (p : ℕ → ℝ[X]) (n : ℕ) :
    recA p n = (p n).leadingCoeff / (p (n + 1)).leadingCoeff := (rfl)

/-- `b_n` is the ratio `h'_n / h_n`. -/
theorem recB_def (μ : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) :
    recB μ p n = normSqX μ p n / normSq μ p n := (rfl)

/-- `c_n` is `0` for `n = 0` and `a_{n-1} h_n / h_{n-1}` otherwise. -/
theorem recC_def (μ : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) :
    recC μ p n = if n = 0 then 0 else recA p (n - 1) * normSq μ p n / normSq μ p (n - 1) :=
  (rfl)

/-- `c_0 = 0`. -/
@[simp]
theorem recC_zero (μ : Measure ℝ) (p : ℕ → ℝ[X]) : recC μ p 0 = 0 := by
  simp [recC_def]

/-- `c_{n+1} = a_n h_{n+1} / h_n`. -/
@[simp]
theorem recC_succ (μ : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) :
    recC μ p (n + 1) = recA p n * normSq μ p (n + 1) / normSq μ p n := by
  simp [recC_def]

/-- `a_n = 0` exactly when `p n = 0` or `p (n + 1) = 0`. -/
@[simp]
theorem recA_eq_zero_iff {n : ℕ} : recA p n = 0 ↔ p n = 0 ∨ p (n + 1) = 0 := by
  rw [recA_def, div_eq_zero_iff, leadingCoeff_eq_zero, leadingCoeff_eq_zero]

/-- For nonzero `p n` and `p (n + 1)`, `a_n ≠ 0`. -/
theorem recA_ne_zero {n : ℕ} (hn : p n ≠ 0) (hn' : p (n + 1) ≠ 0) : recA p n ≠ 0 :=
  recA_eq_zero_iff.not.2 (not_or.2 ⟨hn, hn'⟩)

namespace IsOrthogonal

variable (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) (hp : IsOrthogonal μ p)
include hint hp

/-- With finite moments, `⟨x p_n, p_m⟩ = 0` for `m + 1 < n`: the polynomial `x p_m` has degree
`m + 1 < n`. -/
theorem pairing_X_mul_eq_zero {m n : ℕ} (h : m + 1 < n) : pairing μ (X * p n) (p m) = 0 := by
  rw [pairing_X_mul]
  exact hp.pairing_eq_zero_of_natDegree_lt hint
    (by rwa [natDegree_X_mul (hp.ne_zero m), hp.natDegree_eq])

/-- With finite moments, `⟨x p_n, p_{n+1}⟩ = a_n h_{n+1}`: the polynomial `x p_n - a_n p_{n+1}`
has degree at most `n`. -/
theorem pairing_X_mul_succ (n : ℕ) :
    pairing μ (X * p n) (p (n + 1)) = recA p n * normSq μ p (n + 1) := by
  have hlc : (p (n + 1)).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (hp.ne_zero _)
  have hX : X * p n ≠ 0 := mul_ne_zero X_ne_zero (hp.ne_zero n)
  have hC : C (recA p n) * p (n + 1) ≠ 0 :=
    mul_ne_zero (C_ne_zero.2 (recA_ne_zero (hp.ne_zero n) (hp.ne_zero _))) (hp.ne_zero _)
  have hXdeg : (X * p n).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hX, natDegree_X_mul (hp.ne_zero n), hp.natDegree_eq]
  -- the leading terms of `x p_n` and `a_n p_{n+1}` cancel
  have hdeg : (X * p n - C (recA p n) * p (n + 1)).natDegree < n + 1 := by
    rcases eq_or_ne (X * p n - C (recA p n) * p (n + 1)) 0 with h0 | h0
    · rw [h0, natDegree_zero]
      exact n.succ_pos
    rw [natDegree_lt_iff_degree_lt h0, ← hXdeg]
    refine degree_sub_lt_left ?_ hX ?_
    · rw [hXdeg, degree_eq_natDegree hC, natDegree_C_mul (C_ne_zero.1 (left_ne_zero_of_mul hC)),
        hp.natDegree_eq]
    · simp [recA_def, hlc]
  have h := hp.pairing_eq_zero_of_natDegree_lt hint hdeg
  rw [pairing_comm] at h
  simpa [pairing_sub_left hint, pairing_C_mul_left, normSq_def, sub_eq_zero] using h

/-- With finite moments, `⟨x p_{n+1}, p_n⟩ = a_n h_{n+1}`, by the symmetry of multiplication by
`x`. -/
theorem pairing_X_mul_pred (n : ℕ) :
    pairing μ (X * p (n + 1)) (p n) = recA p n * normSq μ p (n + 1) := by
  rw [pairing_X_mul, pairing_comm, hp.pairing_X_mul_succ hint]

end IsOrthogonal

/-- The recurrence in the uniform form `x p_n = a_n p_{n+1} + b_n p_n + c_n p_{n-1}`, where the
last term vanishes for `n = 0` since `c_0 = 0`. -/
private theorem X_mul_eq (hμ : IsOrthogonalityMeasure μ) (hp : IsOrthogonal μ p) (n : ℕ) :
    X * p n = C (recA p n) * p (n + 1) + C (recB μ p n) * p n + C (recC μ p n) * p (n - 1) := by
  have hint := hμ.integrable_pow
  have hpos (k : ℕ) : normSq μ p k ≠ 0 := (hμ.normSq_pos (hp.ne_zero k)).ne'
  -- the coefficients of `p (n + 1)` and `p n` in the expansion of `x p_n`
  have htop : pairing μ (X * p n) (p (n + 1)) / normSq μ p (n + 1) = recA p n := by
    rw [hp.pairing_X_mul_succ hint, mul_div_cancel_right₀ _ (hpos _)]
  have hmid : pairing μ (X * p n) (p n) / normSq μ p n = recB μ p n := by
    rw [← normSqX_eq_pairing, recB_def]
  conv_lhs => rw [eq_sum_pairing hμ hp (X * p n)]
  rw [natDegree_X_mul (hp.ne_zero n), hp.natDegree_eq, Finset.sum_range_succ,
    Finset.sum_range_succ, htop, hmid, add_comm _ (C (recA p n) * p (n + 1)), ← add_assoc]
  cases n with
  | zero => simp
  | succ m =>
    -- the members `p k` with `k + 1 < m + 1` do not contribute
    have hlow : ∑ k ∈ Finset.range m,
        C (pairing μ (X * p (m + 1)) (p k) / normSq μ p k) * p k = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [hp.pairing_X_mul_eq_zero hint (by have := Finset.mem_range.1 hk; omega), zero_div,
          C_0, zero_mul]
    rw [Finset.sum_range_succ, hlow, hp.pairing_X_mul_pred hint, recC_succ, Nat.add_sub_cancel]
    ring

/-- **The three-term recurrence, second form** (DLMF 18.2.10; Schmüdgen, Proposition 5.6, for
the orthonormal case). For an orthogonal system `p` of an orthogonality measure `μ`,
`x p_0 = a_0 p_1 + b_0 p_0` and `x p_{n+1} = a_{n+1} p_{n+2} + b_{n+1} p_{n+1} + c_{n+1} p_n`. -/
theorem X_mul_eq_recurrence (hμ : IsOrthogonalityMeasure μ) (hp : IsOrthogonal μ p) (n : ℕ) :
    X * p 0 = C (recA p 0) * p 1 + C (recB μ p 0) * p 0 ∧
      X * p (n + 1) = C (recA p (n + 1)) * p (n + 2) + C (recB μ p (n + 1)) * p (n + 1) +
        C (recC μ p (n + 1)) * p n := by
  refine ⟨?_, X_mul_eq hμ hp (n + 1)⟩
  simpa using X_mul_eq hμ hp 0

/-- The recurrence `x p_0 = a_0 p_1 + b_0 p_0` at a point. -/
theorem eval_mul_eq_recurrence_zero (hμ : IsOrthogonalityMeasure μ)
    (hp : IsOrthogonal μ p) (x : ℝ) :
    x * (p 0).eval x = recA p 0 * (p 1).eval x + recB μ p 0 * (p 0).eval x := by
  simpa only [eval_mul, eval_X, eval_add, eval_C] using
    congrArg (eval x) (X_mul_eq_recurrence hμ hp 0).1

/-- The recurrence `x p_{n+1} = a_{n+1} p_{n+2} + b_{n+1} p_{n+1} + c_{n+1} p_n` at a point. -/
theorem eval_mul_eq_recurrence_succ (hμ : IsOrthogonalityMeasure μ)
    (hp : IsOrthogonal μ p) (n : ℕ) (x : ℝ) :
    x * (p (n + 1)).eval x = recA p (n + 1) * (p (n + 2)).eval x +
      recB μ p (n + 1) * (p (n + 1)).eval x + recC μ p (n + 1) * (p n).eval x := by
  simpa only [eval_mul, eval_X, eval_add, eval_C] using
    congrArg (eval x) (X_mul_eq_recurrence hμ hp n).2

/-- The coefficient of `x^k` in the recurrence. -/
private theorem coeff_X_mul_eq (hμ : IsOrthogonalityMeasure μ) (hp : IsOrthogonal μ p)
    (n k : ℕ) :
    (X * p n).coeff k = recA p n * (p (n + 1)).coeff k + recB μ p n * (p n).coeff k +
      recC μ p n * (p (n - 1)).coeff k := by
  rw [X_mul_eq hμ hp n]
  simp only [coeff_add, coeff_C_mul]

/-- **The coefficient form of `b_n`** (DLMF 18.2.11). For an orthogonal system of an
orthogonality measure, `b_n = k'_n/k_n - k'_{n+1}/k_{n+1}`, where `k_n` and `k'_n` are the
leading and the next coefficient of `p n`. -/
theorem recB_eq_coeff (hμ : IsOrthogonalityMeasure μ) (hp : IsOrthogonal μ p) (n : ℕ) :
    recB μ p n = (p n).nextCoeff / (p n).leadingCoeff -
      (p (n + 1)).nextCoeff / (p (n + 1)).leadingCoeff := by
  have hn : (p n).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (hp.ne_zero n)
  have hn' : (p (n + 1)).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (hp.ne_zero _)
  have h := coeff_X_mul_eq hμ hp n n
  -- the coefficients of `xⁿ` on both sides
  have hleft : (X * p n).coeff n = (p n).nextCoeff := by
    cases n with
    | zero => rw [coeff_X_mul_zero, hp.nextCoeff_zero]
    | succ m => rw [coeff_X_mul, hp.nextCoeff_succ]
  have hlow : recC μ p n * (p (n - 1)).coeff n = 0 := by
    cases n with
    | zero => rw [recC_zero, zero_mul]
    | succ m =>
      rw [Nat.add_sub_cancel, coeff_eq_zero_of_natDegree_lt (by rw [hp.natDegree_eq]; omega),
        mul_zero]
  rw [hleft, hlow, add_zero, ← hp.nextCoeff_succ, hp.coeff_self, recA_def] at h
  rw [h]
  field_simp
  ring

/-- **The coefficient form of `c_n`** for `n ≥ 2` (DLMF 18.2.11). For an orthogonal system of an
orthogonality measure, `c_{n+2} = (k''_{n+2} - a_{n+2} k''_{n+3} - b_{n+2} k'_{n+2}) / k_{n+1}`,
where `k''_m` is the coefficient of `x^{m-2}` in `p m`. -/
theorem recC_add_two_eq_coeff (hμ : IsOrthogonalityMeasure μ) (hp : IsOrthogonal μ p) (n : ℕ) :
    recC μ p (n + 2) = ((p (n + 2)).coeff n - recA p (n + 2) * (p (n + 3)).coeff (n + 1) -
      recB μ p (n + 2) * (p (n + 2)).nextCoeff) / (p (n + 1)).leadingCoeff := by
  have h := coeff_X_mul_eq hμ hp (n + 2) (n + 1)
  have h1 : (p (n + 2)).coeff (n + 1) = (p (n + 2)).nextCoeff := (hp.nextCoeff_succ (n + 1)).symm
  have h2 : (p (n + 2 - 1)).coeff (n + 1) = (p (n + 1)).leadingCoeff := hp.coeff_self (n + 1)
  rw [coeff_X_mul, h1, h2] at h
  rw [eq_div_iff (leadingCoeff_ne_zero.2 (hp.ne_zero _)), h]
  ring

/-- **The coefficient form of `c_1`** (DLMF 18.2.11). For an orthogonal system of an
orthogonality measure, `c_1 = (-a_1 k''_2 - b_1 k'_1) / k_0`, where `k''_2` is the constant
coefficient of `p 2`. -/
theorem recC_one_eq_coeff (hμ : IsOrthogonalityMeasure μ) (hp : IsOrthogonal μ p) :
    recC μ p 1 = (-(recA p 1 * (p 2).coeff 0) - recB μ p 1 * (p 1).nextCoeff) /
      (p 0).leadingCoeff := by
  have h := coeff_X_mul_eq hμ hp 1 0
  have h1 : (p 1).coeff 0 = (p 1).nextCoeff := (hp.nextCoeff_succ 0).symm
  have h2 : (p (1 - 1)).coeff 0 = (p 0).leadingCoeff := hp.coeff_self 0
  rw [coeff_X_mul_zero, h1, h2] at h
  rw [eq_div_iff (leadingCoeff_ne_zero.2 (hp.ne_zero _))]
  linear_combination -h

/-- **The sum of the `b_j`** (DLMF 18.2.11_1, with the sign corrected). For an orthogonal system
of an orthogonality measure, `∑_{j ≤ n} b_j = -k'_{n+1}/k_{n+1}`. -/
theorem sum_recB (hμ : IsOrthogonalityMeasure μ) (hp : IsOrthogonal μ p) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), recB μ p j =
      -((p (n + 1)).nextCoeff / (p (n + 1)).leadingCoeff) := by
  rw [Finset.sum_congr rfl fun j _ => recB_eq_coeff hμ hp j,
    Finset.sum_range_sub' (fun j => (p j).nextCoeff / (p j).leadingCoeff), hp.nextCoeff_zero,
    zero_div, zero_sub]

/-- **Positivity of `a_n c_{n+1}`** (DLMF 18.2.11_2). For an orthogonality measure and nonzero
`p n`, `p (n + 1)`, `a_n c_{n+1} = a_n² h_{n+1} / h_n > 0`. -/
theorem recA_mul_recC_pos (hμ : IsOrthogonalityMeasure μ) {n : ℕ} (hn : p n ≠ 0)
    (hn' : p (n + 1) ≠ 0) : 0 < recA p n * recC μ p (n + 1) := by
  rw [recC_succ, ← mul_div_assoc, ← mul_assoc]
  exact div_pos (mul_pos (mul_self_pos.2 (recA_ne_zero hn hn')) (hμ.normSq_pos hn'))
    (hμ.normSq_pos hn)

/-- **The orthonormal criterion.** A sequence of nonzero polynomials has `h_n = 1` for every `n`
iff `h_0 = 1` and `c_{n+1} = a_n` for every `n`, for every measure. -/
theorem forall_normSq_eq_one_iff (hp : ∀ n, p n ≠ 0) :
    (∀ n, normSq μ p n = 1) ↔ normSq μ p 0 = 1 ∧ ∀ n, recC μ p (n + 1) = recA p n := by
  refine ⟨fun h => ⟨h 0, fun n => by rw [recC_succ, h, h, div_one, mul_one]⟩,
    fun ⟨h0, h⟩ n => ?_⟩
  induction n with
  | zero => exact h0
  | succ n ih =>
    have hc := h n
    rw [recC_succ, ih, div_one] at hc
    exact (mul_eq_left₀ (recA_ne_zero (hp n) (hp _))).1 hc

/-- **The monic criterion.** A sequence of polynomials is monic iff `p 0` is monic and `a_n = 1`
for every `n`. -/
theorem forall_monic_iff : (∀ n, (p n).Monic) ↔ (p 0).Monic ∧ ∀ n, recA p n = 1 := by
  refine ⟨fun h => ⟨h 0, fun n => by rw [recA_def, (h n).leadingCoeff, (h _).leadingCoeff,
    div_one]⟩, fun ⟨h0, h⟩ n => ?_⟩
  induction n with
  | zero => exact h0
  | succ n ih =>
    have ha := h n
    rw [recA_def, ih.leadingCoeff, one_div, inv_eq_one] at ha
    exact Monic.def.2 ha

end TauCeti.OrthogonalPolynomials
