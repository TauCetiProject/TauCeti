/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Group.Continuity
public import TauCeti.Analysis.Normed.Group.PiSumNormSq

/-!
# Matrix quadratic-form and coordinate sup-norm comparisons

This file compares the real part of a complex matrix quadratic expression with the coordinate
supremum norm under explicit lower and upper Loewner bounds, including the zero-dimensional case.
These comparisons transfer bounds and convergence statements for matrix-weighted norms to
coordinatewise statements; applications include vector-valued modular functions.
-/

namespace Matrix

open Matrix
open Filter
open scoped ComplexOrder MatrixOrder Topology

public noncomputable section

/-- The real part of the star-dot-product of `v` with `H *ᵥ v`. -/
@[expose] public def reDotProductMulVec {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n → ℂ) : ℝ :=
  Complex.re (star v ⬝ᵥ (H *ᵥ v))

/-- Unfold `reDotProductMulVec` to its defining star-dot-product expression. -/
theorem reDotProductMulVec_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n → ℂ) : reDotProductMulVec H v = Complex.re (star v ⬝ᵥ (H *ᵥ v)) := rfl

@[simp]
theorem reDotProductMulVec_zero_left {n : ℕ} (v : Fin n → ℂ) :
    reDotProductMulVec (0 : Matrix (Fin n) (Fin n) ℂ) v = 0 := by
  simp [reDotProductMulVec]

@[simp]
theorem reDotProductMulVec_zero_right {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    reDotProductMulVec H 0 = 0 := by
  simp [reDotProductMulVec]

theorem reDotProductMulVec_nonneg_of_posSemidef {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosSemidef) (v : Fin n → ℂ) :
    0 ≤ reDotProductMulVec H v :=
  hH.re_dotProduct_nonneg v

theorem reDotProductMulVec_smul_one {n : ℕ} (c : ℝ) (v : Fin n → ℂ) :
    reDotProductMulVec ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) v =
      c * ∑ i, ‖v i‖ ^ 2 := by
  simp only [reDotProductMulVec, Matrix.smul_one_eq_diagonal, dotProduct,
    Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def,
    Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
    sub_neg_eq_add, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_im, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem reDotProductMulVec_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n → ℂ) :
    reDotProductMulVec (A - B) v = reDotProductMulVec A v - reDotProductMulVec B v := by
  simp only [reDotProductMulVec, sub_mulVec, dotProduct_sub, Complex.sub_re]

theorem reDotProductMulVec_mono {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : A ≤ B) (v : Fin n → ℂ) :
    reDotProductMulVec A v ≤ reDotProductMulVec B v := by
  rw [← sub_nonneg, ← reDotProductMulVec_sub]
  exact (Matrix.le_iff.mp h).re_dotProduct_nonneg v

/-- A lower scalar Loewner bound gives a lower bound for `reDotProductMulVec`. -/
theorem mul_sum_norm_sq_le_reDotProductMulVec {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℂ)
    {m : ℝ} (hm : (m : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ≤ H)
    (v : Fin n → ℂ) :
    m * (∑ i, ‖v i‖ ^ 2) ≤ reDotProductMulVec H v := by
  rw [← reDotProductMulVec_smul_one]
  exact reDotProductMulVec_mono hm v

/-- An upper scalar Loewner bound gives an upper bound for `reDotProductMulVec`. -/
theorem reDotProductMulVec_le_mul_sum_norm_sq {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℂ)
    {M : ℝ} (hM : H ≤ (M : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
    (v : Fin n → ℂ) :
    reDotProductMulVec H v ≤ M * (∑ i, ‖v i‖ ^ 2) := by
  rw [← reDotProductMulVec_smul_one]
  exact reDotProductMulVec_mono hM v

/-- A lower Loewner bound controls the coordinate norm by the square root of
`reDotProductMulVec`. -/
theorem sqrt_mul_norm_le_sqrt_reDotProductMulVec {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℂ)
    {m : ℝ} (hm : (m : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ≤ H)
    (v : Fin n → ℂ) :
    Real.sqrt m * ‖v‖ ≤ Real.sqrt (reDotProductMulVec H v) := by
  by_cases hm0 : 0 ≤ m
  · rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      mul_pow, Real.sq_sqrt hm0]
    exact Real.sqrt_le_sqrt <|
      (mul_le_mul_of_nonneg_left (Pi.norm_sq_le_sum_norm_sq v) hm0).trans
        (mul_sum_norm_sq_le_reDotProductMulVec H hm v)
  · simp [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hm0)]

/-- An upper Loewner bound controls the square root of `reDotProductMulVec` by the
coordinate sup norm. This formulation also covers `n = 0`. -/
theorem sqrt_reDotProductMulVec_le_sqrt_mul_nat_mul_norm {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℂ)
    {M : ℝ} (hM : H ≤ (M : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
    (v : Fin n → ℂ) :
    Real.sqrt (reDotProductMulVec H v) ≤ Real.sqrt (M * n) * ‖v‖ := by
  by_cases hM0 : 0 ≤ M
  · rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      mul_pow, Real.sq_sqrt (mul_nonneg hM0 (Nat.cast_nonneg _))]
    exact Real.sqrt_le_sqrt <|
      (reDotProductMulVec_le_mul_sum_norm_sq H hM v).trans <|
        by simpa [mul_assoc] using
          mul_le_mul_of_nonneg_left (Pi.sum_norm_sq_le_card_mul_norm_sq v) hM0
  · have hq : reDotProductMulVec H v ≤ 0 :=
      (reDotProductMulVec_le_mul_sum_norm_sq H hM v).trans <|
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hM0)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hMn : M * (n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hM0) (Nat.cast_nonneg _)
    simp [Real.sqrt_eq_zero_of_nonpos hq, Real.sqrt_eq_zero_of_nonpos hMn]

/-- Loewner bounds control every diagonal entry. -/
theorem le_re_diag_and_re_diag_le {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    {m M : ℝ}
    (hm : (m : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ≤ H)
    (hM : H ≤ (M : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
    (i : Fin n) : m ≤ (H i i).re ∧ (H i i).re ≤ M := by
  constructor
  · have h := (Matrix.le_iff.mp hm).diag_nonneg (i := i)
    simpa using (RCLike.nonneg_iff.mp h).1
  · have h := (Matrix.le_iff.mp hM).diag_nonneg (i := i)
    simpa using (RCLike.nonneg_iff.mp h).1

/-- In dimension zero both the coordinate norm and the quadratic value vanish. -/
theorem norm_eq_zero_and_reDotProductMulVec_eq_zero
    (H : Matrix (Fin 0) (Fin 0) ℂ) (v : Fin 0 → ℂ) :
    ‖v‖ = 0 ∧ reDotProductMulVec H v = 0 := by
  have hv : v = 0 := Subsingleton.elim _ _
  simp [hv, reDotProductMulVec]

/-- A pointwise bound on `√(reDotProductMulVec H v)` gives a coordinate sup-norm bound. -/
theorem norm_le_div_sqrt_of_sqrt_reDotProductMulVec_le {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℂ)
    {m B : ℝ} (hm0 : 0 < m)
    (hm : (m : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ≤ H)
    (v : Fin n → ℂ) (hv : Real.sqrt (reDotProductMulVec H v) ≤ B) :
    ‖v‖ ≤ B / Real.sqrt m := by
  rw [le_div_iff₀ (Real.sqrt_pos.2 hm0)]
  simpa [mul_comm] using (sqrt_mul_norm_le_sqrt_reDotProductMulVec H hm v).trans hv

/-- If `H ≥ m • 1` with `0 < m` and `√(reDotProductMulVec H (f x)) → 0` along
`l`, then `f → 0` along `l`. -/
theorem tendsto_zero_of_tendsto_sqrt_reDotProductMulVec {α : Type*} {n : ℕ}
    {l : Filter α} (H : Matrix (Fin n) (Fin n) ℂ) {m : ℝ} (hm0 : 0 < m)
    (hm : (m : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ≤ H)
    (f : α → Fin n → ℂ)
    (hf : Tendsto (fun x ↦ Real.sqrt (reDotProductMulVec H (f x))) l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g := fun x ↦ (Real.sqrt m)⁻¹ *
    Real.sqrt (reDotProductMulVec H (f x))) (fun x ↦ norm_nonneg (f x)) (fun x ↦ ?_) ?_
  · simpa [div_eq_inv_mul] using
      norm_le_div_sqrt_of_sqrt_reDotProductMulVec_le H hm0 hm (f x) le_rfl
  · simpa using tendsto_const_nhds.mul hf

end

end Matrix
