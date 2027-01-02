/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.System
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-!
# The three-term recurrence of an orthogonal system

Let `p` be an orthogonal system for a measure `μ` with finite moments, with leading coefficients
`k_n`, next coefficients `k'_n` (Mathlib's `nextCoeff`), squared norms `h_n = ⟨p_n, p_n⟩` and
moments `h'_n = ∫ x p_n(x)² dμ(x)`. Multiplication by `x` raises the degree by one and is
symmetric for the pairing, so `x p_n` is orthogonal to `p_m` for `m + 1 < n`. This gives the
three-term recurrence in its second form (DLMF 18.2.10)
`x p_n = a_n p_{n+1} + b_n p_n + c_n p_{n-1}`, with
`a_n = k_n / k_{n+1}`, `b_n = h'_n / h_n`, `c_0 = 0` and `c_n = a_{n-1} h_n / h_{n-1}` for
`n ≥ 1`, whenever the support of `μ` has more than `n` points: `x p_n - b_n p_n - c_n p_{n-1}` is
`k_n` times a monic polynomial of degree `n + 1` orthogonal to all polynomials of lower degree, so
it is `a_n p_{n+1}` by the uniqueness of the monic orthogonal polynomials. For an orthogonality
measure this holds in every degree. Comparing the coefficients of `xⁿ` and `x^{n-1}` gives the
coefficient forms of `b_n` and `c_n` (DLMF 18.2.11); telescoping the first one gives
`∑_{j ≤ n} b_j = -k'_{n+1}/k_{n+1}` (DLMF 18.2.11_1, which prints the opposite sign).

## Main definitions

* `TauCeti.OrthogonalPolynomials.recA p n`: `a_n = k_n / k_{n+1}`.
* `TauCeti.OrthogonalPolynomials.recB μ p n`: `b_n = h'_n / h_n`.
* `TauCeti.OrthogonalPolynomials.recC μ p n`: `c_0 = 0` and `c_n = a_{n-1} h_n / h_{n-1}`.

## Main results

* `recA_eq_zero_iff`: `a_n = 0` iff `p n = 0` or `p (n + 1) = 0`.
* `IsOrthogonal.pairing_X_mul_eq_zero`: `⟨x p_n, p_m⟩ = 0` for `m + 1 < n`.
* `IsOrthogonal.pairing_X_mul_succ`: `⟨x p_n, p_{n+1}⟩ = a_n h_{n+1}`, and
  `IsOrthogonal.pairing_X_mul_pred`: `⟨x p_{n+1}, p_n⟩ = a_n h_{n+1}`.
* `IsOrthogonal.X_mul_eq_of_lt_encard`: the second form of the recurrence,
  `x p_n = a_n p_{n+1} + b_n p_n + c_n p_{n-1}`, for a support of more than `n` points.
* `X_mul_eq_recurrence`: the second form of the recurrence for an orthogonality measure,
  `x p_0 = a_0 p_1 + b_0 p_0` and `x p_{n+1} = a_{n+1} p_{n+2} + b_{n+1} p_{n+1} + c_{n+1} p_n`.
* `recB_C_mul`: rescaling a polynomial by a nonzero constant preserves `b_n`.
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

The identification of the coefficients of `x p_n` follows the three-term recurrence of
B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/OrthogonalPolynomials/Basic/General.lean` (`three_term_recurrence`, `repr_X_mul_top`,
`repr_X_mul_symm`) and `DLMF/OrthogonalPolynomials/GeneralRecurrenceCoefficients.lean`
(`three_term_recurrence_explicit`), adapted with AI assistance to the uniqueness of the monic
orthogonal polynomials (`eq_monic`), which also covers a finite support.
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

/-- The second-form coefficient `b_n` is unchanged by nonzero rescaling of `p n`, even
if its squared norm vanishes. -/
theorem recB_C_mul {q : ℕ → ℝ[X]} {n : ℕ} {c : ℝ} (hc : c ≠ 0) (h : p n = C c * q n) :
    recB μ p n = recB μ q n := by
  rw [recB_def, recB_def, normSqX_C_mul h, normSq_C_mul h, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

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

/-- **The three-term recurrence below the size of the support.** For a measure with finite
moments whose support has more than `n` points, an orthogonal system satisfies
`x p_n = a_n p_{n+1} + b_n p_n + c_n p_{n-1}`, where the last term vanishes for `n = 0` since
`c_0 = 0`. The step to the member `p_g` of the size `g` of a finite support is included: the
polynomial `x p_n - b_n p_n - c_n p_{n-1}` has leading coefficient `k_n` and degree `n + 1 ≤ g`,
and it is orthogonal to every polynomial of degree at most `n`, so it is `k_n monic μ (n + 1)` by
uniqueness (`eq_monic`), and that is `a_n p_{n+1}`. -/
theorem X_mul_eq_of_lt_encard {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) :
    X * p n = C (recA p n) * p (n + 1) + C (recB μ p n) * p n + C (recC μ p n) * p (n - 1) := by
  set k := (p n).leadingCoeff
  have hk : k ≠ 0 := leadingCoeff_ne_zero.2 (hp.ne_zero n)
  have hne (j : ℕ) (hj : j ≤ n) : normSq μ p j ≠ 0 :=
    (hp.normSq_eq_zero_iff hint).not.mpr (not_le.mpr ((Nat.cast_le.2 hj).trans_lt hn))
  set R := X * p n - C (recB μ p n) * p n - C (recC μ p n) * p (n - 1)
  -- `R / k_n` is monic of degree `n + 1`
  have hR : IsMonicOfDegree (C k⁻¹ * R) (n + 1) := by
    have hq : IsMonicOfDegree (C k⁻¹ * p n) n := by
      refine ⟨by rw [natDegree_C_mul (inv_ne_zero hk), hp.natDegree_eq], ?_⟩
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hk]
    rw [show C k⁻¹ * R = X * (C k⁻¹ * p n) -
        C k⁻¹ * (C (recB μ p n) * p n + C (recC μ p n) * p (n - 1)) by simp only [R]; ring]
    refine IsMonicOfDegree.sub (by simpa [add_comm] using (isMonicOfDegree_X ℝ).mul hq) ?_
    refine (natDegree_C_mul_le _ _).trans_lt ((natDegree_add_le _ _).trans_lt ?_)
    refine max_lt ((natDegree_C_mul_le _ _).trans_lt ?_) ((natDegree_C_mul_le _ _).trans_lt ?_) <;>
      rw [hp.natDegree_eq] <;> omega
  -- `R` is orthogonal to `p j` for every `j ≤ n`
  have horth (j : ℕ) (hj : j < n + 1) : pairing μ R (p j) = 0 := by
    simp only [R, pairing_sub_left hint, pairing_C_mul_left]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [hp.pairing_eq_zero n j hj.ne', mul_zero, sub_zero]
      rcases n with _ | m
      · omega
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
      · rw [hp.pairing_X_mul_eq_zero hint (by omega), Nat.add_sub_cancel,
          hp.pairing_eq_zero m j hj'.ne', mul_zero, sub_zero]
      · -- `j = n - 1`: `⟨x p_n, p_{n-1}⟩ = a_{n-1} h_n = c_n h_{n-1}`
        rw [hp.pairing_X_mul_pred hint, Nat.add_sub_cancel, ← normSq_def, recC_succ,
          div_mul_cancel₀ _ (hne j j.le_succ), sub_self]
    · -- `j = n`: `⟨x p_n, p_n⟩ = h'_n = b_n h_n`
      have hlow : recC μ p j * pairing μ (p (j - 1)) (p j) = 0 := by
        cases j <;> simp [hp.pairing_eq]
      rw [hlow, sub_zero, ← normSqX_eq_pairing, ← normSq_def, recB_def,
        div_mul_cancel₀ _ (hne j le_rfl), sub_self]
  -- so `R / k_n` is `monic μ (n + 1)`, and `a_n p_{n+1} = k_n monic μ (n + 1)`
  have hn' : ((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard := by exact_mod_cast Order.add_one_le_of_lt hn
  have hmon := eq_monic hint hn' hR.monic hR.natDegree_eq fun q hq ↦ by
    rw [pairing_C_mul_left, pairing_eq_zero_of_mem_span hint (f := p) (s := Set.Iio (n + 1))
      (fun j hj ↦ horth j (Set.mem_Iio.1 hj)) ?_, mul_zero]
    rw [hp.span_image_Iio, mem_degreeLT]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hq)
  have hak : C (recA p n) * C (p (n + 1)).leadingCoeff = C k := by
    rw [← C_mul, recA_def, div_mul_cancel₀ _ (leadingCoeff_ne_zero.2 (hp.ne_zero _))]
  have hRk : R = C k * monic μ (n + 1) := by
    rw [← hmon, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hk, C_1, one_mul]
  rw [hp.eq_C_leadingCoeff_mul_monic hint hn' (n := n + 1)]
  linear_combination hRk - monic μ (n + 1) * hak

end IsOrthogonal

/-- **The three-term recurrence, second form** (DLMF 18.2.10; Schmüdgen, Proposition 5.6, for
the orthonormal case). For an orthogonal system `p` of an orthogonality measure `μ`,
`x p_0 = a_0 p_1 + b_0 p_0` and `x p_{n+1} = a_{n+1} p_{n+2} + b_{n+1} p_{n+1} + c_{n+1} p_n`. -/
theorem X_mul_eq_recurrence (hμ : IsOrthogonalityMeasure μ) (hp : IsOrthogonal μ p) (n : ℕ) :
    X * p 0 = C (recA p 0) * p 1 + C (recB μ p 0) * p 0 ∧
      X * p (n + 1) = C (recA p (n + 1)) * p (n + 2) + C (recB μ p (n + 1)) * p (n + 1) +
        C (recC μ p (n + 1)) * p n := by
  refine ⟨?_, hp.X_mul_eq_of_lt_encard hμ.integrable_pow (by simp [hμ.encard_support])⟩
  simpa using hp.X_mul_eq_of_lt_encard hμ.integrable_pow (n := 0) (by simp [hμ.encard_support])

section FiniteMoments

variable (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) (hp : IsOrthogonal μ p)
include hint hp

/-- The coefficient of `x^k` in the recurrence. -/
private theorem coeff_X_mul_eq {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) (k : ℕ) :
    (X * p n).coeff k = recA p n * (p (n + 1)).coeff k + recB μ p n * (p n).coeff k +
      recC μ p n * (p (n - 1)).coeff k := by
  rw [hp.X_mul_eq_of_lt_encard hint hn]
  simp only [coeff_add, coeff_C_mul]

/-- **The coefficient form of `b_n`** (DLMF 18.2.11). For an orthogonal system of a
measure with finite moments whose support has more than `n` points,
`b_n = k'_n/k_n - k'_{n+1}/k_{n+1}`, where `k_n` and `k'_n` are the leading and the next
coefficient of `p n`. -/
theorem recB_eq_coeff {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) :
    recB μ p n = (p n).nextCoeff / (p n).leadingCoeff -
      (p (n + 1)).nextCoeff / (p (n + 1)).leadingCoeff := by
  have hk : (p n).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (hp.ne_zero n)
  have hk' : (p (n + 1)).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (hp.ne_zero _)
  have h := coeff_X_mul_eq hint hp hn n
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

/-- **The coefficient form of `c_n`** for `n ≥ 2` (DLMF 18.2.11). For an orthogonal system of a
measure with finite moments whose support has more than `n + 2` points,
`c_{n+2} = (k''_{n+2} - a_{n+2} k''_{n+3} - b_{n+2} k'_{n+2}) / k_{n+1}`, where `k''_m` is the
coefficient of `x^{m-2}` in `p m`. -/
theorem recC_add_two_eq_coeff {n : ℕ} (hn : ((n + 2 : ℕ) : ℕ∞) < μ.support.encard) :
    recC μ p (n + 2) = ((p (n + 2)).coeff n - recA p (n + 2) * (p (n + 3)).coeff (n + 1) -
      recB μ p (n + 2) * (p (n + 2)).nextCoeff) / (p (n + 1)).leadingCoeff := by
  have h := coeff_X_mul_eq hint hp hn (n + 1)
  have h1 : (p (n + 2)).coeff (n + 1) = (p (n + 2)).nextCoeff := (hp.nextCoeff_succ (n + 1)).symm
  have h2 : (p (n + 2 - 1)).coeff (n + 1) = (p (n + 1)).leadingCoeff := hp.coeff_self (n + 1)
  rw [coeff_X_mul, h1, h2] at h
  rw [eq_div_iff (leadingCoeff_ne_zero.2 (hp.ne_zero _)), h]
  ring

/-- **The coefficient form of `c_1`** (DLMF 18.2.11). For an orthogonal system of a measure
with finite moments whose support has more than one point,
`c_1 = (-a_1 k''_2 - b_1 k'_1) / k_0`, where `k''_2` is the constant coefficient of `p 2`. -/
theorem recC_one_eq_coeff (hn : 1 < μ.support.encard) :
    recC μ p 1 = (-(recA p 1 * (p 2).coeff 0) - recB μ p 1 * (p 1).nextCoeff) /
      (p 0).leadingCoeff := by
  have h := coeff_X_mul_eq hint hp (n := 1) (by exact_mod_cast hn) 0
  have h1 : (p 1).coeff 0 = (p 1).nextCoeff := (hp.nextCoeff_succ 0).symm
  have h2 : (p (1 - 1)).coeff 0 = (p 0).leadingCoeff := hp.coeff_self 0
  rw [coeff_X_mul_zero, h1, h2] at h
  rw [eq_div_iff (leadingCoeff_ne_zero.2 (hp.ne_zero _))]
  linear_combination -h

/-- **The sum of the `b_j`** (DLMF 18.2.11_1, with the sign corrected). For an orthogonal system
of a measure with finite moments whose support has more than `n` points,
`∑_{j ≤ n} b_j = -k'_{n+1}/k_{n+1}`. -/
theorem sum_recB {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) :
    ∑ j ∈ Finset.range (n + 1), recB μ p j =
      -((p (n + 1)).nextCoeff / (p (n + 1)).leadingCoeff) := by
  rw [Finset.sum_congr rfl fun j hj => recB_eq_coeff hint hp
      ((Nat.cast_le.2 (Finset.mem_range_succ_iff.1 hj)).trans_lt hn),
    Finset.sum_range_sub' (fun j => (p j).nextCoeff / (p j).leadingCoeff), hp.nextCoeff_zero,
    zero_div, zero_sub]

end FiniteMoments

/-- **Positivity of `a_n c_{n+1}`** (DLMF 18.2.11_2). For a measure with finite moments and
nonzero `p n`, `p (n + 1)` of degrees less than the number of points of the support,
`a_n c_{n+1} = a_n² h_{n+1} / h_n > 0`. -/
theorem recA_mul_recC_pos (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) {n : ℕ}
    (hn : p n ≠ 0) (hn' : p (n + 1) ≠ 0) (hdeg : ((p n).natDegree : ℕ∞) < μ.support.encard)
    (hdeg' : ((p (n + 1)).natDegree : ℕ∞) < μ.support.encard) :
    0 < recA p n * recC μ p (n + 1) := by
  rw [recC_succ, ← mul_div_assoc, ← mul_assoc]
  exact div_pos (mul_pos (mul_self_pos.2 (recA_ne_zero hn hn'))
    (normSq_pos_of_natDegree_lt hint hn' hdeg')) (normSq_pos_of_natDegree_lt hint hn hdeg)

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
