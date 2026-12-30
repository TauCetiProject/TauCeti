/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Basic
public import TauCeti.Analysis.OrthogonalPolynomials.MonicRecurrence
public import TauCeti.LinearAlgebra.Matrix.Hankel.ShiftedColumn
import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.CornerMinor
import TauCeti.LinearAlgebra.Matrix.Hankel.RepresentingMeasure
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Moments.Basic

/-!
# Hankel determinants of the moments and the monic orthogonal polynomials

For a measure `μ` on `ℝ` with finite moments `μₖ = ∫ xᵏ dμ` (Mathlib's
`ProbabilityTheory.moment id k μ`), the Hankel matrix `(μ_{i+j})_{i,j<n}` is the Gram matrix of the
pairing `⟨p, q⟩ = ∫ p q dμ` on the monomials `1, x, …, xⁿ⁻¹`. Replacing the monomials by the monic
orthogonal polynomials `monic μ k`, which leaves the determinant unchanged, makes it diagonal, so
the Hankel determinant `Δₙ = det (μ_{i+j})_{i,j<n}` is the product `h₀ h₁ ⋯ h_{n-1}` of the
squared norms `h_k = ⟨monic μ k, monic μ k⟩` (DLMF 18.2.27). Hence `Δₙ > 0` exactly when the
support of `μ` has at least `n` points, and `h_n = Δ_{n+1} / Δ_n`.

Replacing the last column of the bordered moment matrix, whose rows are `(μ_i, …, μ_{i+n})` for
`i < n` and whose last row is `(1, x, …, xⁿ)`, by the combination with the coefficients of
`monic μ n`, gives the determinant formula `Δₙ · p_n(x) = det (…)` (DLMF 18.2.29).

With the determinant `Δ'ₙ`, obtained from `Δₙ` by shifting the last column by one, the second
coefficient of `monic μ n` is `-Δ'ₙ / Δₙ` and `β_{n+1} = Δ_{n+2} Δₙ / Δ_{n+1}²` for measures
with finite moments. For an orthogonality measure we also have
`α_n = Δ'_{n+1} / Δ_{n+1} - Δ'ₙ / Δₙ` (DLMF 18.2.30).

## Main results

* `TauCeti.OrthogonalPolynomials.pairing_eq_rieszFunctional_moment`: with finite moments, the
  pairing `⟨p, q⟩` is the Riesz functional of the moments applied to `p * q`.
  `TauCeti.OrthogonalPolynomials.integral_eval_eq_rieszFunctional_moment` is the same for the
  integral `∫ p dμ`.
* `TauCeti.OrthogonalPolynomials.hankelDet_moment_eq_prod`: `Δₙ = ∏_{k<n} h_k`, for every measure
  with finite moments.
* `TauCeti.OrthogonalPolynomials.hankelDet_moment_pos_iff`: with finite moments, `Δₙ > 0` iff the
  support of `μ` has at least `n` points.
* `TauCeti.OrthogonalPolynomials.hankelDet_pos`: the Hankel determinants of an orthogonality
  measure are positive.
* `TauCeti.OrthogonalPolynomials.normSq_monic_eq`: `h_n = Δ_{n+1} / Δ_n`, for every measure with
  finite moments; when `Δ_n = 0` both sides vanish.
* `TauCeti.OrthogonalPolynomials.det_moment_eq_hankelDet_mul_eval_monic`: with finite moments, the
  bordered moment determinant is `Δₙ · p_n(x)`.
* `TauCeti.OrthogonalPolynomials.eval_monic_eq_det`: for an orthogonality measure,
  `p_{n+1}(x)` is the bordered moment determinant divided by `Δ_{n+1}`.
* `TauCeti.OrthogonalPolynomials.hankelDet_mul_nextCoeff_monic`,
  `TauCeti.OrthogonalPolynomials.nextCoeff_monic_eq`: with finite moments, the second coefficient
  of `p_n` is `-Δ'ₙ / Δₙ`, as a product and as a quotient.
* `TauCeti.OrthogonalPolynomials.alpha_eq_hankelDet`,
  `TauCeti.OrthogonalPolynomials.beta_succ_eq_hankelDet`,
  `TauCeti.OrthogonalPolynomials.alpha_beta_eq_hankel`: the recurrence coefficients `α_n` and
  `β_{n+1}` in terms of `Δ` and `Δ'`. The formula for `α_n` requires `IsOrthogonalityMeasure μ`.
  Finite moments suffice for the formula for `β_{n+1}`.

The determinant formula is adapted from B. Braams, `lean-DLMF`,
<https://github.com/bjbraams/lean-DLMF>, file `DLMF/OrthogonalPolynomials/GeneralIdentities.lean`
(`monic_moment_determinant`, `hankelDeterminant_succ_eq_squaredNorm_mul`). The formulas for the
recurrence coefficients are those of `monic_diagonal_moment_determinant` and
`monic_offdiagonal_moment_determinant` in the same file.

## References

* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978, Ch. I,
  (3.4), p. 12, and Theorem 3.4, p. 15.
* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, Theorem 1.2, p. 2.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, (2.1.6), p. 17.
* K. Schmüdgen, *The Moment Problem*, Springer GTM 277, 2017, Proposition 3.11, p. 65, and
  Proposition 5.6, p. 98.
* *NIST Digital Library of Mathematical Functions*, §18.2, 18.2.27–18.2.30.
-/

public section

open MeasureTheory Polynomial ProbabilityTheory Matrix

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ}

section FiniteMoments

variable (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
include hint

/-- With finite moments, the pairing `⟨p, q⟩ = ∫ p q dμ` is the Riesz functional of the moment
sequence `μₖ = ∫ xᵏ dμ` applied to `p * q`. -/
theorem pairing_eq_rieszFunctional_moment (p q : ℝ[X]) :
    pairing μ p q = rieszFunctional (moment id · μ) (p * q) := by
  have h := integral_eval_eq_sum_support (μ := μ) (g := id) (q := p * q) fun k _ => hint k
  simp only [id_eq, eval_mul] at h
  rw [pairing_def, h, rieszFunctional_apply, Polynomial.sum_def]
  simp [moment_def]

/-- With finite moments, the integral `∫ p dμ` is the Riesz functional of the moment sequence
`μₖ = ∫ xᵏ dμ` applied to `p`. -/
theorem integral_eval_eq_rieszFunctional_moment (p : ℝ[X]) :
    ∫ x, p.eval x ∂μ = rieszFunctional (moment id · μ) p := by
  simpa [pairing_def] using pairing_eq_rieszFunctional_moment hint p 1

/-- **The Hankel determinants as products of squared norms** (DLMF 18.2.27). For a measure with
finite moments, the Hankel determinant `Δₙ = det (μ_{i+j})_{i,j<n}` of its moments is the product
`h₀ h₁ ⋯ h_{n-1}` of the squared norms of the monic orthogonal polynomials. -/
theorem hankelDet_moment_eq_prod (n : ℕ) :
    hankelDet (moment id · μ) n = ∏ k ∈ Finset.range n, normSq μ (monic μ) k := by
  have h := det_apply_mul_eq_hankelDet_of_monic (L := rieszFunctional (moment id · μ))
    (p := fun i : Fin n => monic μ i) (q := fun i => monic μ i) (fun i => monic_monic μ i)
    (fun i => natDegree_monic μ i) (fun i => monic_monic μ i) (fun i => natDegree_monic μ i)
  simp only [rieszFunctional_X_pow] at h
  rw [← h, ← Fin.prod_univ_eq_prod_range, ← det_diagonal]
  congr 1
  ext i j
  rw [of_apply, ← pairing_eq_rieszFunctional_moment hint, (isOrthogonal_monic hint).pairing_eq,
    diagonal_apply]
  by_cases hij : i = j <;> simp [hij, Fin.val_inj]

/-- **Positivity of the Hankel determinants.** For a measure with finite moments, `Δₙ > 0` iff the
support of `μ` has at least `n` points. -/
theorem hankelDet_moment_pos_iff {n : ℕ} :
    0 < hankelDet (moment id · μ) n ↔ (n : ℕ∞) ≤ μ.support.encard := by
  rw [hankelDet_moment_eq_prod hint]
  refine ⟨fun h => ?_, fun h => Finset.prod_pos fun k hk => normSq_def μ (monic μ) k ▸
    pairing_monic_self_pos hint ((Nat.cast_lt.2 (Finset.mem_range.1 hk)).trans_le h)⟩
  by_contra! hlt
  -- the support has `K < n` points, and then `monic μ K` vanishes on it
  obtain ⟨K, hK⟩ := ENat.ne_top_iff_exists.1 hlt.ne_top
  have hKn : K < n := by exact_mod_cast hK ▸ hlt
  refine h.ne' (Finset.prod_eq_zero (Finset.mem_range.2 hKn) ?_)
  exact (normSq_def μ (monic μ) K).trans <| pairing_eq_zero_of_forall_mem_support
    (fun _ hx => eval_monic_eq_zero_of_mem_support hint hK.symm hx) _

/-- **The squared norms as quotients of Hankel determinants.** For a measure with finite moments,
`h_n = Δ_{n+1} / Δ_n`. When `Δ_n = 0`, that is when the support has fewer than `n` points, both
sides are `0`. -/
theorem normSq_monic_eq (n : ℕ) :
    normSq μ (monic μ) n =
      hankelDet (moment id · μ) (n + 1) / hankelDet (moment id · μ) n := by
  rw [hankelDet_moment_eq_prod hint, hankelDet_moment_eq_prod hint, Finset.prod_range_succ]
  by_cases h0 : ∏ k ∈ Finset.range n, normSq μ (monic μ) k = 0
  · obtain ⟨k, hk, hk0⟩ := Finset.prod_eq_zero_iff.1 h0
    rw [h0, div_zero]
    exact normSq_monic_eq_zero_of_le hint hk0 (Finset.mem_range.1 hk).le
  · rw [mul_div_cancel_left₀ _ h0]

/-- **The determinant formula for the monic orthogonal polynomials** (DLMF 18.2.29), in product
form. For a measure with finite moments, the determinant of the bordered moment matrix, with rows
`(μ_i, …, μ_{i+n})` for `i < n` and last row `(1, x, …, xⁿ)`, is `Δₙ · p_n(x)`. -/
theorem det_moment_eq_hankelDet_mul_eval_monic (n : ℕ) (x : ℝ) :
    (Matrix.of fun i j : Fin (n + 1) =>
      if (i : ℕ) = n then x ^ (j : ℕ) else moment id (i + j) μ).det =
        hankelDet (moment id · μ) n * (monic μ n).eval x := by
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j => if (i : ℕ) = n then x ^ (j : ℕ) else moment id (i + j) μ
  -- add to the last column the combination of the others with the coefficients of `monic μ n`
  set B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    A.updateCol (Fin.last n) fun i => ∑ j : Fin (n + 1), (monic μ n).coeff j • A i j
  have hc : (monic μ n).coeff n = 1 := by
    simpa using (monic_monic μ n).coeff_natDegree
  have hdet : B.det = A.det := by
    rw [det_updateCol_sum A (Fin.last n) fun j => (monic μ n).coeff j, Fin.val_last, hc, one_smul]
  -- its entries above the corner are the pairings `⟨Xⁱ, monic μ n⟩ = 0`
  have hcol (i : Fin (n + 1)) (hi : i ≠ Fin.last n) : B i (Fin.last n) = 0 := by
    have hin : (i : ℕ) ≠ n := fun h => hi (Fin.ext h)
    have hil : (i : ℕ) < n := lt_of_le_of_ne (Nat.lt_succ_iff.1 i.isLt) hin
    simp only [B, updateCol_self]
    refine Eq.trans ?_ (pairing_monic_eq_zero hint (q := X ^ (i : ℕ)) (by simpa using hil))
    rw [pairing_comm, pairing_eq_rieszFunctional_moment hint]
    conv_rhs => rw [(monic μ n).as_sum_range_C_mul_X_pow]
    simp only [A, of_apply, hin, ite_false, smul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun j => (monic μ n).coeff j * moment id (i + j) μ),
      natDegree_monic, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, ← pow_add, C_mul_X_pow_eq_monomial, rieszFunctional_monomial]
  have hcorner : B (Fin.last n) (Fin.last n) = (monic μ n).eval x := by
    simp only [B, A, updateCol_self, of_apply, Fin.val_last, ite_true, smul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun j => (monic μ n).coeff j * x ^ j), eval_eq_sum_range,
      natDegree_monic]
  have hminor : B.submatrix Fin.castSucc Fin.castSucc = hankelMatrix (moment id · μ) n := by
    ext i j
    simp [B, A, (Fin.castSucc_lt_last j).ne, i.isLt.ne]
  rw [← hdet, det_eq_mul_det_submatrix_castSucc_of_col B hcol, hcorner, hminor,
    det_hankelMatrix, mul_comm]

/-- **`β_{n+1}` in terms of Hankel determinants** (DLMF 18.2.30). For a measure with finite moments,
`β_{n+1} = Δ_{n+2} Δₙ / Δ_{n+1}²`. When `Δ_{n+1} = 0`, that is when the support has at most `n`
points, both sides are `0`. -/
theorem beta_succ_eq_hankelDet (n : ℕ) :
    beta μ (n + 1) = hankelDet (moment id · μ) (n + 2) * hankelDet (moment id · μ) n /
      hankelDet (moment id · μ) (n + 1) ^ 2 := by
  rw [beta_succ, normSq_monic_eq hint, normSq_monic_eq hint, div_div_div_eq, sq]

/-- **The second coefficient of the monic orthogonal polynomials**, in product form. For a measure
with finite moments, `Δₙ · k'ₙ = -Δ'ₙ`, where `k'ₙ` is the coefficient of `xⁿ⁻¹` in `monic μ n`
(and `k'₀ = 0`). -/
theorem hankelDet_mul_nextCoeff_monic (n : ℕ) :
    hankelDet (moment id · μ) n * (monic μ n).nextCoeff = -hankelDet' (moment id · μ) n := by
  cases n with
  | zero => rw [(isOrthogonal_monic hint).nextCoeff_zero, mul_zero, hankelDet'_zero, neg_zero]
  | succ n =>
    have hcoeff : (monic μ (n + 1)).coeff (n + 1) = 1 := by
      simpa using (monic_monic μ (n + 1)).coeff_natDegree
    rw [(isOrthogonal_monic hint).nextCoeff_succ,
      hankelDet_succ_mul_coeff (natDegree_monic μ (n + 1)).le fun i hi => ?_, hcoeff, neg_one_mul]
    rw [← pairing_eq_rieszFunctional_moment hint, pairing_comm]
    exact pairing_monic_eq_zero hint (by simpa using Nat.lt_succ_of_le hi)

/-- **The second coefficient of the monic orthogonal polynomials.** For a measure with finite
moments, the coefficient of `xⁿ⁻¹` in `monic μ n` is `-Δ'ₙ / Δₙ`. For `n = 0`, and when `Δₙ = 0`,
that is when the support has fewer than `n` points, both sides are `0`. -/
theorem nextCoeff_monic_eq (n : ℕ) :
    (monic μ n).nextCoeff = -(hankelDet' (moment id · μ) n / hankelDet (moment id · μ) n) := by
  by_cases h0 : hankelDet (moment id · μ) n = 0
  · rw [h0, div_zero, neg_zero]
    cases n with
    | zero => exact (isOrthogonal_monic hint).nextCoeff_zero
    | succ n =>
      -- the squared norm of `monic μ n` vanishes, and the other terms of the Gram–Schmidt sum have
      -- degree less than `n`
      have hn : normSq μ (monic μ) n = 0 := by
        rw [normSq_monic_eq hint, h0, zero_div]
      rw [normSq_def] at hn
      rw [(isOrthogonal_monic hint).nextCoeff_succ, monic_def, coeff_sub, coeff_X_pow]
      rw [finsetSum_coeff, Fin.sum_univ_castSucc]
      rw [Finset.sum_eq_zero fun i _ => ?_]
      · simp [hn]
      · rw [smul_eq_C_mul, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by simp), mul_zero]
  · rw [← neg_div, ← hankelDet_mul_nextCoeff_monic hint, mul_div_cancel_left₀ _ h0]

end FiniteMoments

/-- With nonnegative weight `u^d` and the moments needed for the size `n` section, the shifted
Hankel determinant is positive iff the weighted measure has at least `n` support points. -/
theorem hankelDet_shifted_moment_pos_iff {d n : ℕ} (hpos : ∀ᵐ u ∂μ, 0 ≤ u ^ d)
    (hint : ∀ k, k + 2 ≤ 2 * n → Integrable (fun u : ℝ ↦ u ^ (d + k)) μ) :
    0 < hankelDet (fun k ↦ ∫ u, u ^ (d + k) ∂μ) n ↔
      (n : ℕ∞) ≤ (μ.withDensity fun u ↦ ENNReal.ofReal (u ^ d)).support.encard := by
  cases n with
  | zero => simp [← det_hankelMatrix]
  | succ n =>
    have hrep : RepresentsUpTo (μ.withDensity fun u ↦ ENNReal.ofReal (u ^ d))
        (fun k ↦ ∫ u, u ^ (d + k) ∂μ) (2 * n) := by
      apply representsUpTo_iff.mpr
      intro k hk
      refine ⟨?_, by simpa [moment_def] using moment_withDensity_pow hpos k⟩
      rw [MeasureTheory.integrable_withDensity_ofReal_iff (ρ := fun u : ℝ ↦ u ^ d)
        (by fun_prop) hpos]
      simpa only [smul_eq_mul, pow_add] using hint k (by omega)
    rw [← det_hankelMatrix, Nat.cast_succ, ← hrep.posDef_hankelMatrix_iff_le_encard]
    exact ⟨fun h ↦ hrep.posSemidef_hankelMatrix.posDef_iff_det_ne_zero.mpr h.ne',
      fun h ↦ h.det_pos⟩

/-- The Hankel determinants of an orthogonality measure are positive (Chihara, Ch. I,
Theorem 3.4). -/
theorem hankelDet_pos (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    0 < hankelDet (moment id · μ) n :=
  (hankelDet_moment_pos_iff hμ.integrable_pow).2 (hμ.natCast_le_encard_support n)

/-- **The determinant formula for the monic orthogonal polynomials** (DLMF 18.2.29). For an
orthogonality measure, `p_{n+1}(x)` is the determinant of the bordered moment matrix, with rows
`(μ_i, …, μ_{i+n+1})` for `i ≤ n` and last row `(1, x, …, x^{n+1})`, divided by `Δ_{n+1}`. -/
theorem eval_monic_eq_det (hμ : IsOrthogonalityMeasure μ) (n : ℕ) (x : ℝ) :
    (monic μ (n + 1)).eval x = (Matrix.of fun i j : Fin (n + 2) =>
      if (i : ℕ) = n + 1 then x ^ (j : ℕ) else moment id (i + j) μ).det /
        hankelDet (moment id · μ) (n + 1) := by
  rw [det_moment_eq_hankelDet_mul_eval_monic hμ.integrable_pow,
    mul_div_cancel_left₀ _ (hankelDet_pos hμ (n + 1)).ne']

/-- **`α_n` in terms of Hankel determinants** (DLMF 18.2.30). For an orthogonality measure,
`α_n = Δ'_{n+1} / Δ_{n+1} - Δ'ₙ / Δₙ`. -/
theorem alpha_eq_hankelDet (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    alpha μ n = hankelDet' (moment id · μ) (n + 1) / hankelDet (moment id · μ) (n + 1) -
      hankelDet' (moment id · μ) n / hankelDet (moment id · μ) n := by
  rw [← recB_monic, recB_eq_coeff hμ.integrable_pow (isOrthogonal_monic hμ.integrable_pow)
      (by simp [hμ.encard_support]),
    (monic_monic μ _).leadingCoeff, (monic_monic μ _).leadingCoeff, div_one, div_one,
    nextCoeff_monic_eq hμ.integrable_pow, nextCoeff_monic_eq hμ.integrable_pow]
  ring

/-- **The recurrence coefficients from the moments** (DLMF 18.2.30). For an orthogonality measure,
`α_n = Δ'_{n+1} / Δ_{n+1} - Δ'ₙ / Δₙ` and `β_{n+1} = Δ_{n+2} Δₙ / Δ_{n+1}²`. -/
theorem alpha_beta_eq_hankel (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    alpha μ n = hankelDet' (moment id · μ) (n + 1) / hankelDet (moment id · μ) (n + 1) -
        hankelDet' (moment id · μ) n / hankelDet (moment id · μ) n ∧
      beta μ (n + 1) = hankelDet (moment id · μ) (n + 2) * hankelDet (moment id · μ) n /
        hankelDet (moment id · μ) (n + 1) ^ 2 :=
  ⟨alpha_eq_hankelDet hμ n, beta_succ_eq_hankelDet hμ.integrable_pow n⟩

end TauCeti.OrthogonalPolynomials
