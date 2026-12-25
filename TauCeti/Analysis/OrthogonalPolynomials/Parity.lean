/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.MonicRecurrence
import TauCeti.Algebra.Ring.Parity

/-!
# Orthogonal polynomials of reflected and of even measures

Reflecting a measure `μ` on `ℝ` in the origin replaces its monic orthogonal polynomials `pₙ(x)` by
`(-1)ⁿ pₙ(-x)`, changes the sign of the recurrence coefficients `αₙ`, and keeps the `βₙ`. Hence for
an even measure, `μ.map (fun x ↦ -x) = μ`, the polynomial `pₙ` has the parity of `n`, and `αₙ = 0`.
For the monic system of the Gram–Schmidt recursion these statements hold for every measure, with
the conventions of `TauCeti.OrthogonalPolynomials.monic` where moments are infinite or the support
is finite.

## Main results

* `TauCeti.OrthogonalPolynomials.pairing_map_neg`: the pairing of a reflected measure.
* `TauCeti.OrthogonalPolynomials.monic_map_neg`, `alpha_map_neg`, `beta_map_neg`: the monic system
  of a reflected measure and its recurrence coefficients.
* `TauCeti.OrthogonalPolynomials.monic_comp_neg`, `orthonormal_comp_neg`: parity for an even
  measure; `eval_neg_monic` is the pointwise form (DLMF 18.2.21).
* `TauCeti.OrthogonalPolynomials.alpha_eq_zero`: `αₙ = 0` for an even measure.
* `TauCeti.OrthogonalPolynomials.IsOrthogonal.comp_neg`: for an even measure with finite moments,
  every orthogonal system has parity in degree `n` if the support has at least `n` points.
* `TauCeti.OrthogonalPolynomials.IsOrthogonal.recB_eq_zero`: for an even measure with finite
  moments, `bₙ = 0` for every orthogonal system regardless of support size.

## References

* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978, Ch. I,
  Theorem 4.3, p. 21.
* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, Theorem 1.17, p. 6.
* *NIST Digital Library of Mathematical Functions*, 18.2.21, <https://dlmf.nist.gov/18.2.E21>.
* B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
  `DLMF/OrthogonalPolynomials/GeneralIdentities.lean`, has the parity of every orthogonal system
  (`symmetric_measure_parity`), with a different proof.
-/

public section

open MeasureTheory Polynomial

namespace TauCeti.OrthogonalPolynomials

/-! ## Reflected measures -/

section Reflection

variable (μ : Measure ℝ)

/-- The pairing of the reflected measure is the pairing of the reflected polynomials. -/
theorem pairing_map_neg (p q : ℝ[X]) :
    pairing (μ.map fun x ↦ -x) p q = pairing μ (p.comp (-X)) (q.comp (-X)) := by
  rw [pairing_def, pairing_def]
  refine ((MeasurableEquiv.neg ℝ).measurableEmbedding.integral_map _).trans ?_
  simp [eval_comp]

/-- The monic orthogonal polynomials of the reflected measure are `(-1)ⁿ pₙ(-x)`. -/
theorem monic_map_neg (n : ℕ) :
    monic (μ.map fun x ↦ -x) n = (-1) ^ n * (monic μ n).comp (-X) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [monic_def, monic_def μ n, sub_comp, mul_sub, X_pow_comp, sum_comp, Finset.mul_sum]
    congr 1
    · rw [← mul_pow, neg_one_mul, neg_neg]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (monic (μ.map fun x ↦ -x) k).comp (-X) = C ((-1) ^ (k : ℕ)) * monic μ k := by
      rw [ih k k.isLt, ← C_1, ← C_neg, ← C_pow, mul_comp, C_comp, comp_neg_X_comp_neg_X]
    have hs := neg_one_pow_mul_neg_one_pow (α := ℝ) (k : ℕ)
    rw [pairing_map_neg, pairing_map_neg, hk, ih k k.isLt]
    rw [X_pow_comp, neg_pow, smul_comp, ← C_1, ← C_neg]
    simp only [← C_pow,
      pairing_C_mul_left, pairing_C_mul_right, smul_eq_C_mul, ← mul_assoc, ← C_mul, hs, one_mul]
    congr 2
    linear_combination (-1) ^ n * pairing μ (X ^ n) (monic μ k) /
      pairing μ (monic μ k) (monic μ k) * hs

private theorem pairing_mul_monic_map_neg (q : ℝ[X]) (n : ℕ) :
    pairing (μ.map fun x ↦ -x) (q * monic (μ.map fun x ↦ -x) n) (monic (μ.map fun x ↦ -x) n) =
      pairing μ (q.comp (-X) * monic μ n) (monic μ n) := by
  rw [monic_map_neg, pairing_map_neg, ← C_1, ← C_neg, ← C_pow]
  simp only [mul_comp, C_comp, comp_neg_X_comp_neg_X]
  rw [mul_left_comm _ (C _), pairing_C_mul_left, pairing_C_mul_right,
    neg_one_pow_mul_neg_one_pow_mul]

/-- Reflection keeps the squared norms `hₙ` of the monic orthogonal polynomials. -/
@[simp] theorem normSq_monic_map_neg (n : ℕ) :
    normSq (μ.map fun x ↦ -x) (monic (μ.map fun x ↦ -x)) n = normSq μ (monic μ) n := by
  simpa only [one_mul, one_comp, normSq_def] using pairing_mul_monic_map_neg μ 1 n

/-- Reflection changes the sign of the integrals `∫ x pₙ(x)² dμ`. -/
@[simp] theorem normSqX_monic_map_neg (n : ℕ) :
    normSqX (μ.map fun x ↦ -x) (monic (μ.map fun x ↦ -x)) n = -normSqX μ (monic μ) n := by
  simpa only [normSqX_eq_pairing, X_comp, neg_mul, pairing_neg_left] using
    pairing_mul_monic_map_neg μ X n

/-- Reflection changes the sign of the recurrence coefficients `αₙ`. -/
@[simp] theorem alpha_map_neg (n : ℕ) : alpha (μ.map fun x ↦ -x) n = -alpha μ n := by
  rw [alpha_def, alpha_def, normSqX_monic_map_neg, normSq_monic_map_neg, neg_div]

/-- Reflection keeps the recurrence coefficients `βₙ`. -/
@[simp] theorem beta_map_neg (n : ℕ) : beta (μ.map fun x ↦ -x) n = beta μ n := by
  simp only [beta_def, normSq_monic_map_neg]

end Reflection

/-! ## Even measures -/

variable {μ : Measure ℝ}

/-- **Parity (DLMF 18.2.21)**: for an even measure, `pₙ(-x) = (-1)ⁿ pₙ(x)` for the monic orthogonal
polynomials, as an identity of polynomials. -/
@[simp] theorem monic_comp_neg (heven : μ.map (fun x ↦ -x) = μ) (n : ℕ) :
    (monic μ n).comp (-X) = (-1) ^ n * monic μ n := by
  conv_rhs => rw [← heven, monic_map_neg, neg_one_pow_mul_neg_one_pow_mul]

/-- **Parity (DLMF 18.2.21)**, pointwise: `pₙ(-x) = (-1)ⁿ pₙ(x)` for the monic orthogonal
polynomials of an even measure. -/
@[simp] theorem eval_neg_monic (heven : μ.map (fun x ↦ -x) = μ) (n : ℕ) (x : ℝ) :
    (monic μ n).eval (-x) = (-1) ^ n * (monic μ n).eval x := by
  simpa [eval_comp] using congrArg (eval x) (monic_comp_neg heven n)

/-- The orthonormal polynomials of an even measure have the parity of their degree. -/
@[simp] theorem orthonormal_comp_neg (heven : μ.map (fun x ↦ -x) = μ) (n : ℕ) :
    (orthonormal μ n).comp (-X) = (-1) ^ n * orthonormal μ n := by
  rw [orthonormal_def, mul_comp, C_comp, monic_comp_neg heven, mul_left_comm]

/-- For an even measure the recurrence coefficients `αₙ` vanish. -/
@[simp] theorem alpha_eq_zero (heven : μ.map (fun x ↦ -x) = μ) (n : ℕ) : alpha μ n = 0 := by
  have h := alpha_map_neg μ n
  rw [heven] at h
  linarith

namespace IsOrthogonal

variable {p : ℕ → ℝ[X]}

/-- **Parity (DLMF 18.2.21)** for every orthogonal system: if `μ` is even with finite moments and
its support has at least `n` points, then `pₙ(-x) = (-1)ⁿ pₙ(x)`. -/
theorem comp_neg (hp : IsOrthogonal μ p) (hint : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ)
    (heven : μ.map (fun x ↦ -x) = μ) {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
    (p n).comp (-X) = (-1) ^ n * p n := by
  rw [hp.eq_C_leadingCoeff_mul_monic hint hn, mul_comp, C_comp, monic_comp_neg heven,
    mul_left_comm]

/-- For an even measure with finite moments, the second-form recurrence coefficients `bₙ` of every
orthogonal system vanish. -/
@[simp]
theorem recB_eq_zero (hp : IsOrthogonal μ p) (hint : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ)
    (heven : μ.map (fun x ↦ -x) = μ) (n : ℕ) : recB μ p n = 0 := by
  rw [recB_def]
  rcases le_or_gt (n : ℕ∞) μ.support.encard with hn | hn
  · have h : normSqX μ (monic μ) n = 0 := by
      have := normSqX_monic_map_neg μ n
      rw [heven] at this
      linarith
    rw [normSqX_eq_pairing] at h
    rw [normSqX_eq_pairing, hp.eq_C_leadingCoeff_mul_monic hint hn, mul_left_comm,
      pairing_C_mul_left, pairing_C_mul_right, h]
    simp
  · rw [hp.normSq_eq_zero_of_encard_support_le hn.le, div_zero]

end IsOrthogonal

end TauCeti.OrthogonalPolynomials
