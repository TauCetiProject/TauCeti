/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Probability.RandomMatrix.Wigner.Basic
import TauCeti.Algebra.BigOperators.Finset.Pairs.Diagonal
import TauCeti.Data.Matrix.Basis

/-!
# A Wigner matrix as a sum over its coordinates

A normalized Wigner matrix of size `n` is a function of its coordinates: the entries `z_{ij}` above
the diagonal and the diagonal entries `z_{ii}`. It is the sum over the coordinates of matrices of
rank at most two,

`n^(-1/2) (z_{ij} E_{ij} + conj z_{ij} E_{ji})` for `i < j`, and `n^(-1/2) z_{ii} E_{ii}`.

This file defines these matrices, `wignerCoordinateMatrix`, and proves the identities and bounds
used to expand the trace of a product of Wigner matrices and other matrices in one coordinate at a
time.

## Main definitions

* `TauCeti.wignerCoordinateMatrix`: the contribution of one coordinate.

## Main results

* `TauCeti.wignerMatrix_eq_sum_wignerCoordinateMatrix`: a Wigner matrix is the sum of the
  contributions of its coordinates.
* `TauCeti.wignerCoordinateMatrix_add` and `TauCeti.wignerCoordinateMatrix_sub`: the contribution of
  a coordinate is additive in its value.
* `TauCeti.wignerCoordinateMatrix_inl_isHermitian` and
  `TauCeti.conjTranspose_wignerCoordinateMatrix_inr`: the contribution of a coordinate above the
  diagonal is Hermitian, and the adjoint of that of a diagonal coordinate conjugates its value.
* `TauCeti.trace_wignerCoordinateMatrix_inl_mul_mul_mul`: the trace of `Δ U Δ V`, for the matrix `Δ`
  of a coordinate above the diagonal, as a quadratic form in the coordinate.
* `TauCeti.l2_opNorm_wignerCoordinateMatrix_le` and
  `TauCeti.norm_trace_wignerCoordinateMatrix_mul_le`: the operator norm of `Δ` and the trace of
  `Δ A` are of order `n^(-1/2)`.
* `TauCeti.sum_norm_trace_wignerCoordinateMatrix_mul_sq_le`: the squares of the traces of `Δ A`,
  summed over all the coordinates, are bounded uniformly in the dimension.
-/

public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace TauCeti

variable {Ω : Type*} {n : ℕ}

/-- The contribution of one coordinate to a normalized Wigner matrix of size `n`. A coordinate with
value `z` above the diagonal, at `i < j`, contributes `n^(-1/2) (z E_{ij} + conj z E_{ji})`; a
coordinate on the diagonal contributes `n^(-1/2) z E_{ii}`. -/
noncomputable def wignerCoordinateMatrix (k : WignerCoordinateIndex n) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ((Real.sqrt n)⁻¹ : ℂ) •
    k.elim (fun u ↦ single u.val.1 u.val.2 z + single u.val.2 u.val.1 (star z))
      fun i ↦ single i i z

/-- The matrix of a coordinate above the diagonal. -/
theorem wignerCoordinateMatrix_inl (u : FinStrictUpper n) (z : ℂ) :
    wignerCoordinateMatrix (.inl u) z = ((Real.sqrt n)⁻¹ : ℂ) •
      (single u.val.1 u.val.2 z + single u.val.2 u.val.1 (star z)) := by
  simp [wignerCoordinateMatrix]

/-- The matrix of a diagonal coordinate. -/
theorem wignerCoordinateMatrix_inr (i : Fin n) (z : ℂ) :
    wignerCoordinateMatrix (.inr i) z = ((Real.sqrt n)⁻¹ : ℂ) • single i i z := by
  simp [wignerCoordinateMatrix]

/-- A coordinate equal to zero contributes nothing. -/
@[simp]
theorem wignerCoordinateMatrix_zero (k : WignerCoordinateIndex n) :
    wignerCoordinateMatrix k 0 = 0 := by
  cases k <;> simp [wignerCoordinateMatrix]

/-- The contribution of a coordinate is additive in its value. -/
theorem wignerCoordinateMatrix_add (k : WignerCoordinateIndex n) (z w : ℂ) :
    wignerCoordinateMatrix k (z + w) = wignerCoordinateMatrix k z + wignerCoordinateMatrix k w := by
  cases k with
  | inl u =>
    simp only [wignerCoordinateMatrix_inl, star_add, single_add, ← smul_add, add_add_add_comm]
  | inr i => simp only [wignerCoordinateMatrix_inr, single_add, smul_add]

/-- The contribution of a coordinate commutes with subtraction of its values. -/
theorem wignerCoordinateMatrix_sub (k : WignerCoordinateIndex n) (z w : ℂ) :
    wignerCoordinateMatrix k (z - w) = wignerCoordinateMatrix k z - wignerCoordinateMatrix k w := by
  rw [eq_sub_iff_add_eq, ← wignerCoordinateMatrix_add, sub_add_cancel]

/-- The matrix of a coordinate above the diagonal is Hermitian. -/
theorem wignerCoordinateMatrix_inl_isHermitian (u : FinStrictUpper n) (z : ℂ) :
    (wignerCoordinateMatrix (.inl u) z).IsHermitian := by
  rw [Matrix.IsHermitian, wignerCoordinateMatrix_inl, conjTranspose_smul, conjTranspose_add,
    conjTranspose_single, conjTranspose_single, star_star, add_comm, star_inv₀, Complex.star_def,
    Complex.conj_ofReal]

/-- The adjoint of the matrix of a diagonal coordinate conjugates the value of the coordinate. In
particular, that matrix is Hermitian if the value is real. -/
@[simp]
theorem conjTranspose_wignerCoordinateMatrix_inr (i : Fin n) (z : ℂ) :
    (wignerCoordinateMatrix (.inr i) z)ᴴ = wignerCoordinateMatrix (.inr i) (star z) := by
  rw [wignerCoordinateMatrix_inr, wignerCoordinateMatrix_inr, conjTranspose_smul,
    conjTranspose_single, star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-- The contribution of a coordinate depends continuously on its value. -/
@[fun_prop]
theorem continuous_wignerCoordinateMatrix (k : WignerCoordinateIndex n) :
    Continuous (wignerCoordinateMatrix k) := by
  have hs (i j : Fin n) {f : ℂ → ℂ} (hf : Continuous f) : Continuous fun z ↦ single i j (f z) :=
    continuous_matrix fun i' j' ↦ by
      simp only [single_apply]
      split_ifs <;> fun_prop
  cases k with
  | inl u =>
    simp only [funext (wignerCoordinateMatrix_inl u)]
    exact ((hs _ _ continuous_id).fun_add (hs _ _ continuous_star)).fun_const_smul _
  | inr i =>
    simp only [funext (wignerCoordinateMatrix_inr i)]
    exact (hs _ _ continuous_id).fun_const_smul _

/-- **A Wigner matrix is the sum of the contributions of its coordinates.** -/
theorem wignerMatrix_eq_sum_wignerCoordinateMatrix (ξ : StrictUpper → Ω → ℂ) (η : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    wignerMatrix ξ η n ω = ∑ k : WignerCoordinateIndex n, wignerCoordinateMatrix k
      (Sum.elim (fun u ↦ ξ u.toStrictUpper ω) (fun i : Fin n ↦ (η i.val ω : ℂ)) k) := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, wignerCoordinateMatrix_inl, wignerCoordinateMatrix_inr,
    ← smul_sum]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← mul_add]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [wignerMatrix_apply_of_lt _ _ _ h, Fintype.sum_eq_single ⟨(i, j), h⟩, sum_eq_zero]
    · simp [h.ne, h.ne']
    · intro k _
      simp only [single_apply]
      exact ite_eq_right fun hk ↦ h.ne (hk.1.symm.trans hk.2)
    · intro u hu
      have h₁ : ¬(u.val.1 = i ∧ u.val.2 = j) := fun hk ↦ hu (Subtype.ext (Prod.ext hk.1 hk.2))
      have h₂ : ¬(u.val.2 = i ∧ u.val.1 = j) := fun hk ↦
        (u.prop.trans (hk.1 ▸ hk.2 ▸ h)).false
      simp [h₁, h₂]
  · rw [wignerMatrix_apply_self, sum_eq_zero, Fintype.sum_eq_single i]
    · simp
    · intro k hk
      simp [hk]
    · intro u _
      have h₁ : ¬(u.val.1 = i ∧ u.val.2 = i) := fun hk ↦ u.prop.ne (hk.1.trans hk.2.symm)
      have h₂ : ¬(u.val.2 = i ∧ u.val.1 = i) := fun hk ↦ u.prop.ne (hk.2.trans hk.1.symm)
      simp [h₁, h₂]
  · rw [wignerMatrix_apply_of_gt _ _ _ h, Fintype.sum_eq_single ⟨(j, i), h⟩, sum_eq_zero]
    · simp [h.ne, h.ne']
    · intro k _
      simp only [single_apply]
      exact ite_eq_right fun hk ↦ h.ne (hk.2.symm.trans hk.1)
    · intro u hu
      have h₁ : ¬(u.val.1 = i ∧ u.val.2 = j) := fun hk ↦
        (u.prop.trans (hk.1 ▸ hk.2 ▸ h)).false
      have h₂ : ¬(u.val.2 = i ∧ u.val.1 = j) := fun hk ↦ hu (Subtype.ext (Prod.ext hk.2 hk.1))
      simp [h₁, h₂]

/-- The trace of a product with the matrix of a coordinate above the diagonal. -/
theorem trace_wignerCoordinateMatrix_inl_mul (u : FinStrictUpper n) (z : ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (wignerCoordinateMatrix (.inl u) z * A).trace = ((Real.sqrt n)⁻¹ : ℂ) *
      (z * A u.val.2 u.val.1 + star z * A u.val.1 u.val.2) := by
  rw [wignerCoordinateMatrix_inl, smul_mul_assoc, trace_smul, add_mul, trace_add,
    trace_single_mul, trace_single_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-- The trace of a product with the matrix of a diagonal coordinate. -/
theorem trace_wignerCoordinateMatrix_inr_mul (i : Fin n) (z : ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (wignerCoordinateMatrix (.inr i) z * A).trace = ((Real.sqrt n)⁻¹ : ℂ) * (z * A i i) := by
  rw [wignerCoordinateMatrix_inr, smul_mul_assoc, trace_smul, trace_single_mul, smul_eq_mul,
    smul_eq_mul]

/-- The trace of a product `Δ U Δ V` with two occurrences of the matrix `Δ` of one coordinate above
the diagonal, as a quadratic form in the value of the coordinate. -/
theorem trace_wignerCoordinateMatrix_inl_mul_mul_mul (u : FinStrictUpper n) (z : ℂ)
    (U V : Matrix (Fin n) (Fin n) ℂ) :
    (wignerCoordinateMatrix (.inl u) z * (U * wignerCoordinateMatrix (.inl u) z * V)).trace =
      (n : ℂ)⁻¹ * (z ^ 2 * (U u.val.2 u.val.1 * V u.val.2 u.val.1) +
        (‖z‖ ^ 2 : ℝ) * (U u.val.2 u.val.2 * V u.val.1 u.val.1 +
          U u.val.1 u.val.1 * V u.val.2 u.val.2) +
        star z ^ 2 * (U u.val.1 u.val.2 * V u.val.1 u.val.2)) := by
  have hc : ((Real.sqrt n)⁻¹ : ℂ) * ((Real.sqrt n)⁻¹ : ℂ) = (n : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt n.cast_nonneg, Complex.ofReal_natCast]
  have hz : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    rfl
  have hent (i j : Fin n) : (U * wignerCoordinateMatrix (.inl u) z * V) i j =
      ((Real.sqrt n)⁻¹ : ℂ) * (U i u.val.1 * z * V u.val.2 j +
        U i u.val.2 * star z * V u.val.1 j) := by
    rw [wignerCoordinateMatrix_inl, mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, mul_add,
      add_mul, Matrix.add_apply, mul_single_mul_apply, mul_single_mul_apply, smul_eq_mul]
  rw [trace_wignerCoordinateMatrix_inl_mul, hent, hent, hz, ← hc]
  ring

/-- The matrix of a coordinate with value `z` has operator norm at most `2 n^(-1/2) ‖z‖`. -/
theorem l2_opNorm_wignerCoordinateMatrix_le (k : WignerCoordinateIndex n) (z : ℂ) :
    ‖wignerCoordinateMatrix k z‖ ≤ 2 * (Real.sqrt n)⁻¹ * ‖z‖ := by
  have hc : ‖((Real.sqrt n)⁻¹ : ℂ)‖ = (Real.sqrt n)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h0 : 0 ≤ (Real.sqrt n)⁻¹ * ‖z‖ := by positivity
  cases k with
  | inl u =>
    rw [wignerCoordinateMatrix_inl, norm_smul, hc]
    have h := norm_add_le (single u.val.1 u.val.2 z) (single u.val.2 u.val.1 (star z))
    rw [l2_opNorm_single, l2_opNorm_single, norm_star] at h
    nlinarith [inv_nonneg.2 (Real.sqrt_nonneg n)]
  | inr i =>
    rw [wignerCoordinateMatrix_inr, norm_smul, hc, l2_opNorm_single]
    linarith

/-- The trace of a product with the matrix of one coordinate is at most
`2 n^(-1/2) ‖z‖ ‖A‖`. Since that matrix has rank at most two, there is no factor `n`. -/
theorem norm_trace_wignerCoordinateMatrix_mul_le (k : WignerCoordinateIndex n) (z : ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖(wignerCoordinateMatrix k z * A).trace‖ ≤ 2 * (Real.sqrt n)⁻¹ * ‖z‖ * ‖A‖ := by
  have hc : ‖((Real.sqrt n)⁻¹ : ℂ)‖ = (Real.sqrt n)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hc0 : 0 ≤ (Real.sqrt n)⁻¹ := by positivity
  cases k with
  | inl u =>
    rw [trace_wignerCoordinateMatrix_inl_mul, norm_mul, hc]
    calc _ ≤ (Real.sqrt n)⁻¹ * (‖z‖ * ‖A‖ + ‖z‖ * ‖A‖) := by
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_star]
          gcongr <;> exact A.norm_apply_le_l2_opNorm _ _
      _ = _ := by ring
  | inr i =>
    rw [trace_wignerCoordinateMatrix_inr_mul, norm_mul, hc, norm_mul]
    calc _ ≤ (Real.sqrt n)⁻¹ * (‖z‖ * ‖A‖) := by
          gcongr
          exact A.norm_apply_le_l2_opNorm _ _
      _ ≤ _ := by nlinarith [mul_nonneg hc0 (mul_nonneg (norm_nonneg z) (norm_nonneg A))]

/-- **Square sums of first-order terms.** For a fixed matrix `A` and coordinate values of norm at
most `r`, the squared traces of the products of `A` with the matrices of all coordinates sum to at
most `2 r² ‖A‖²`, uniformly in the dimension. -/
theorem sum_norm_trace_wignerCoordinateMatrix_mul_sq_le {z : WignerCoordinateIndex n → ℂ} {r : ℝ}
    (hz : ∀ k, ‖z k‖ ≤ r) (A : Matrix (Fin n) (Fin n) ℂ) :
    ∑ k, ‖(wignerCoordinateMatrix k (z k) * A).trace‖ ^ 2 ≤ 2 * r ^ 2 * ‖A‖ ^ 2 := by
  have hc : ‖((Real.sqrt n)⁻¹ : ℂ)‖ ^ 2 = (n : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt n.cast_nonneg]
  have hn : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have hu (u : FinStrictUpper n) : ‖(wignerCoordinateMatrix (.inl u) (z (.inl u)) * A).trace‖ ^ 2 ≤
      2 * (n : ℝ)⁻¹ * r ^ 2 * (‖A u.val.1 u.val.2‖ ^ 2 + ‖A u.val.2 u.val.1‖ ^ 2) := by
    rw [trace_wignerCoordinateMatrix_inl_mul, norm_mul, mul_pow, hc]
    have h : ‖z (.inl u) * A u.val.2 u.val.1 + star (z (.inl u)) * A u.val.1 u.val.2‖ ≤
        r * (‖A u.val.1 u.val.2‖ + ‖A u.val.2 u.val.1‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_star]
      nlinarith [hz (.inl u), norm_nonneg (A u.val.1 u.val.2), norm_nonneg (A u.val.2 u.val.1)]
    calc _ ≤ (n : ℝ)⁻¹ * (r * (‖A u.val.1 u.val.2‖ + ‖A u.val.2 u.val.1‖)) ^ 2 := by gcongr
      _ ≤ (n : ℝ)⁻¹ * (r ^ 2 * (2 * (‖A u.val.1 u.val.2‖ ^ 2 + ‖A u.val.2 u.val.1‖ ^ 2))) := by
          rw [mul_pow]
          gcongr
          exact add_sq_le
      _ = _ := by ring
  have hi (i : Fin n) : ‖(wignerCoordinateMatrix (.inr i) (z (.inr i)) * A).trace‖ ^ 2 ≤
      2 * (n : ℝ)⁻¹ * r ^ 2 * ‖A i i‖ ^ 2 := by
    rw [trace_wignerCoordinateMatrix_inr_mul, norm_mul, mul_pow, hc, norm_mul, mul_pow]
    have h := pow_le_pow_left₀ (norm_nonneg _) (hz (.inr i)) 2
    calc _ ≤ (n : ℝ)⁻¹ * (r ^ 2 * ‖A i i‖ ^ 2) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ (n : ℝ)⁻¹ * (r ^ 2 * ‖A i i‖ ^ 2) := by positivity
        linarith
  rw [Fintype.sum_sum_type]
  refine (add_le_add (sum_le_sum fun u _ ↦ hu u) (sum_le_sum fun i _ ↦ hi i)).trans ?_
  rw [← mul_sum, ← mul_sum, ← mul_add,
    ← sum_sum_eq_sum_finStrictUpper_add_diag fun i j ↦ ‖A i j‖ ^ 2]
  calc _ ≤ 2 * (n : ℝ)⁻¹ * r ^ 2 * (n * ‖A‖ ^ 2) := by
        gcongr
        simpa using A.sum_sum_norm_sq_le_card_mul_l2_opNorm_sq
    _ ≤ _ := by
        rcases eq_or_ne n 0 with rfl | h
        · simpa using by positivity
        · refine le_of_eq ?_
          field_simp

end TauCeti
