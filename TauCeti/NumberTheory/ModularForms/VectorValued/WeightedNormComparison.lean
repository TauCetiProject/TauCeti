/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Group.Continuity

/-!
# Weighted Hermitian norm comparisons

This file compares a Hermitian quadratic form with the coordinate supremum norm under
explicit lower and upper Loewner bounds, including the zero-dimensional case.
-/

namespace TauCetiRoadmap.VectorValuedModularFunctions

open Matrix
open Filter
open scoped ComplexOrder MatrixOrder Topology

public noncomputable section

/-- The real quadratic value associated to a complex matrix. -/
def hermitianQuadratic {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n → ℂ) : ℝ :=
  Complex.re (star v ⬝ᵥ (H *ᵥ v))

private lemma norm_sq_le_sum_norm_sq {n : ℕ} (v : Fin n → ℂ) :
    ‖v‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2 := by
  cases n with
  | zero =>
      have hv : v = 0 := Subsingleton.elim _ _
      simp [hv]
  | succ n =>
      obtain ⟨⟨i, hi⟩, -⟩ := IsGreatest.pi_norm v
      rw [← hi]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v j‖) (Finset.mem_univ i)

private lemma sum_norm_sq_le_card_mul_norm_sq {n : ℕ} (v : Fin n → ℂ) :
    ∑ i, ‖v i‖ ^ 2 ≤ (n : ℝ) * ‖v‖ ^ 2 := by
  calc
    ∑ i, ‖v i‖ ^ 2 ≤ ∑ _ : Fin n, ‖v‖ ^ 2 := by
      gcongr with i
      exact norm_le_pi_norm v i
    _ = (n : ℝ) * ‖v‖ ^ 2 := by simp

private lemma lower_quadratic_bound {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    {m : ℝ} (hm : (m : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ≤ H)
    (v : Fin n → ℂ) :
    m * (∑ i, ‖v i‖ ^ 2) ≤ hermitianQuadratic H v := by
  have h := (Matrix.le_iff.mp hm).re_dotProduct_nonneg v
  rw [← sub_nonneg]
  convert h using 1
  simp only [hermitianQuadratic, dotProduct, Pi.star_apply, RCLike.star_def,
    Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
    sub_neg_eq_add, Finset.mul_sum, Complex.coe_smul, sub_mulVec, smul_mulVec,
    one_mulVec, Pi.sub_apply, Pi.smul_apply, Complex.real_smul, map_sum,
    RCLike.mul_re, RCLike.conj_re, RCLike.re_to_complex, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, RCLike.conj_im,
    RCLike.im_to_complex, Complex.sub_im, Complex.mul_im, add_zero]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma upper_quadratic_bound {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    {M : ℝ} (hM : H ≤ (M : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
    (v : Fin n → ℂ) :
    hermitianQuadratic H v ≤ M * (∑ i, ‖v i‖ ^ 2) := by
  have h := (Matrix.le_iff.mp hM).re_dotProduct_nonneg v
  rw [← sub_nonneg]
  convert h using 1
  simp only [Finset.mul_sum, hermitianQuadratic, dotProduct, Pi.star_apply,
    RCLike.star_def, Complex.re_sum, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, neg_mul, sub_neg_eq_add, Complex.coe_smul, sub_mulVec,
    smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, Complex.real_smul,
    map_sum, RCLike.mul_re, RCLike.conj_re, RCLike.re_to_complex,
    Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    RCLike.conj_im, RCLike.im_to_complex, Complex.sub_im, Complex.mul_im, add_zero]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- A lower Loewner bound gives the reverse comparison needed to recover the
coordinate norm from the weighted quadratic norm. -/
theorem sqrt_mul_norm_le_weighted {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    {m : ℝ} (hm : (m : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ≤ H)
    (v : Fin n → ℂ) :
    Real.sqrt m * ‖v‖ ≤ Real.sqrt (hermitianQuadratic H v) := by
  by_cases hm0 : 0 ≤ m
  · rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      mul_pow, Real.sq_sqrt hm0]
    exact Real.sqrt_le_sqrt <|
      (mul_le_mul_of_nonneg_left (norm_sq_le_sum_norm_sq v) hm0).trans
        (lower_quadratic_bound H hm v)
  · simp [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hm0)]

/-- Loewner lower and upper bounds compare the associated Hermitian square root
with the coordinate sup norm. This formulation also covers `n = 0`. -/
theorem weighted_sqrt_bounds {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    {m M : ℝ} (hm : (m : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ≤ H)
    (hM : H ≤ (M : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
    (v : Fin n → ℂ) :
    Real.sqrt m * ‖v‖ ≤ Real.sqrt (hermitianQuadratic H v) ∧
      Real.sqrt (hermitianQuadratic H v) ≤ Real.sqrt (M * n) * ‖v‖ := by
  constructor
  · exact sqrt_mul_norm_le_weighted H hm v
  · by_cases hM0 : 0 ≤ M
    · rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
        mul_pow, Real.sq_sqrt (mul_nonneg hM0 (Nat.cast_nonneg _))]
      exact Real.sqrt_le_sqrt <|
        (upper_quadratic_bound H hM v).trans <|
          by simpa [mul_assoc] using
            mul_le_mul_of_nonneg_left (sum_norm_sq_le_card_mul_norm_sq v) hM0
    · have hq : hermitianQuadratic H v ≤ 0 :=
        (upper_quadratic_bound H hM v).trans <|
          mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hM0)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hMn : M * (n : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hM0) (Nat.cast_nonneg _)
      simp [Real.sqrt_eq_zero_of_nonpos hq, Real.sqrt_eq_zero_of_nonpos hMn]

/-- Loewner bounds control every diagonal entry. -/
theorem diagonal_bounds {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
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
theorem zero_dimensional_values (H : Matrix (Fin 0) (Fin 0) ℂ) (v : Fin 0 → ℂ) :
    ‖v‖ = 0 ∧ hermitianQuadratic H v = 0 := by
  have hv : v = 0 := Subsingleton.elim _ _
  simp [hv, hermitianQuadratic]

/-- A pointwise weighted bound gives a coordinate sup-norm bound. -/
theorem norm_le_of_weighted_le {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    {m B : ℝ} (hm0 : 0 < m)
    (hm : (m : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ≤ H)
    (v : Fin n → ℂ) (hv : Real.sqrt (hermitianQuadratic H v) ≤ B) :
    ‖v‖ ≤ B / Real.sqrt m := by
  rw [le_div_iff₀ (Real.sqrt_pos.2 hm0)]
  simpa [mul_comm] using (sqrt_mul_norm_le_weighted H hm v).trans hv

/-- Vanishing of the weighted quadratic norm at a cusp implies coordinatewise
vanishing, with no choice of an `H`-orthonormal basis. -/
theorem tendsto_zero_of_weighted_tendsto_zero {α : Type*} {n : ℕ}
    {l : Filter α} (H : Matrix (Fin n) (Fin n) ℂ) {m : ℝ} (hm0 : 0 < m)
    (hm : (m : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ≤ H)
    (f : α → Fin n → ℂ)
    (hf : Tendsto (fun x ↦ Real.sqrt (hermitianQuadratic H (f x))) l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g := fun x ↦ (Real.sqrt m)⁻¹ *
    Real.sqrt (hermitianQuadratic H (f x))) (fun x ↦ norm_nonneg (f x)) (fun x ↦ ?_) ?_
  · simpa [div_eq_inv_mul] using norm_le_of_weighted_le H hm0 hm (f x) le_rfl
  · simpa using tendsto_const_nhds.mul hf

end

end TauCetiRoadmap.VectorValuedModularFunctions
