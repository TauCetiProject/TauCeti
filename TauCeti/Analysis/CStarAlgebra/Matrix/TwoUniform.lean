/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Matrix.Schatten
import TauCeti.Analysis.CStarAlgebra.Matrix.Holder

/-!
# Duality of two-uniform convexity and smoothness for the Schatten gauges of matrices

For conjugate exponents `1 < p, q` and `0 < c`, the Schatten gauge `‖·‖ₚ`
(`TauCeti.matrixLpGauge`) on `CStarMatrix n n ℂ` satisfies the two-uniform convexity inequality
`‖u‖ₚ ^ 2 + c ‖v‖ₚ ^ 2 ≤ (‖u + v‖ₚ ^ 2 + ‖u - v‖ₚ ^ 2) / 2` for all `u` and `v` exactly when
`‖·‖_q` satisfies the two-uniform smoothness inequality
`(‖x + y‖_q ^ 2 + ‖x - y‖_q ^ 2) / 2 ≤ ‖x‖_q ^ 2 + c⁻¹ ‖y‖_q ^ 2` for all `x` and `y`. With
`c = p - 1`, so that `c⁻¹ = q - 1`, these are the two Ball–Carlen–Lieb inequalities: the one for
the exponent `1 < p ≤ 2` is equivalent to the reversed one for the dual exponent `2 ≤ q`, in each
matrix size. This is the matrix case of the duality between the two notions
(`TauCeti.isTwoUniformlySmooth_strongDual_iff`), which does not apply directly because
`matrixLpGauge` is not the norm of `CStarMatrix n n ℂ`; the trace pairing and Hölder duality of
`TauCeti.Analysis.CStarAlgebra.Matrix.Holder` take the place of the dual space.

## Proof

For the smoothness of `‖·‖_q`, pair `x + y` and `x - y` with dual elements `u` and `v`, so that
`‖x + y‖_q ^ 2 + ‖x - y‖_q ^ 2 = re tr (u (x + y)) + re tr (v (x - y))`. Writing `u = a + b` and
`v = a - b`, the right side is `2 re tr (a x) + 2 re tr (b y)`, which Hölder's inequality and
`2 s t ≤ s ^ 2 + t ^ 2` bound by `‖a‖ₚ ^ 2 + c ‖b‖ₚ ^ 2 + ‖x‖_q ^ 2 + c⁻¹ ‖y‖_q ^ 2`, and the
convexity inequality bounds `‖a‖ₚ ^ 2 + c ‖b‖ₚ ^ 2` by half the left side. The converse pairs `u`
and `v` with dual elements `x` and `c⁻¹ y` in the same way.

## Main statements

* `TauCeti.forall_matrixLpGauge_twoUniformlyConvex_iff_forall_twoUniformlySmooth`: the duality
  for a general constant `0 < c`.
* `TauCeti.forall_matrixLpGauge_twoUniformlyConvex_sub_one_iff_forall_twoUniformlySmooth_sub_one`:
  the Ball–Carlen–Lieb constants `p - 1` and `q - 1`.

## References

* K. Ball, E. A. Carlen and E. H. Lieb, *Sharp uniform convexity and smoothness inequalities for
  trace norms*, Invent. Math. 115 (1994), 463–482 (the duality between the two inequalities).
-/

public section

noncomputable section

open scoped NNReal

namespace TauCeti

variable {n : Type*} [Fintype n]

/-- The real trace pairing turns the two polarizations into a sum:
`re tr ((a + b) (x + y)) + re tr ((a - b) (x - y)) = 2 re tr (a x) + 2 re tr (b y)`. -/
private theorem re_trace_add_mul_add_add_re_trace_sub_mul_sub (a b x y : CStarMatrix n n ℂ) :
    (Matrix.trace (CStarMatrix.ofMatrix.symm ((a + b) * (x + y)))).re +
        (Matrix.trace (CStarMatrix.ofMatrix.symm ((a - b) * (x - y)))).re =
      2 * (Matrix.trace (CStarMatrix.ofMatrix.symm (a * x))).re +
        2 * (Matrix.trace (CStarMatrix.ofMatrix.symm (b * y))).re := by
  simp only [add_mul, mul_add, sub_mul, mul_sub, CStarMatrix.ofMatrix_symm_add,
    CStarMatrix.ofMatrix_symm_sub, Matrix.trace_add, Matrix.trace_sub, Complex.add_re,
    Complex.sub_re]
  ring

/-- Two-uniform convexity of `‖·‖ₚ` with constant `c` gives two-uniform smoothness of the dual
gauge `‖·‖_q` with constant `c⁻¹`. -/
private theorem twoUniformlySmooth_of_twoUniformlyConvex {p q : ℝ≥0} (hpq : p.HolderConjugate q)
    {c : ℝ} (hc : 0 < c)
    (h : ∀ u v : CStarMatrix n n ℂ, matrixLpGauge p u ^ 2 + c * matrixLpGauge p v ^ 2 ≤
      (matrixLpGauge p (u + v) ^ 2 + matrixLpGauge p (u - v) ^ 2) / 2)
    (x y : CStarMatrix n n ℂ) :
    (matrixLpGauge q (x + y) ^ 2 + matrixLpGauge q (x - y) ^ 2) / 2 ≤
      matrixLpGauge q x ^ 2 + c⁻¹ * matrixLpGauge q y ^ 2 := by
  obtain ⟨u, hu, hux⟩ := exists_matrixLpGauge_eq_and_re_trace_mul_eq hpq (x + y)
  obtain ⟨v, hv, hvx⟩ := exists_matrixLpGauge_eq_and_re_trace_mul_eq hpq (x - y)
  set a : CStarMatrix n n ℂ := (2⁻¹ : ℂ) • (u + v)
  set b : CStarMatrix n n ℂ := (2⁻¹ : ℂ) • (u - v)
  have hab : a + b = u := by simp only [a, b, ← smul_add]; module
  have hab' : a - b = v := by simp only [a, b, ← smul_sub]; module
  have hconv := h a b
  rw [hab, hab', hu, hv] at hconv
  have hsum := re_trace_add_mul_add_add_re_trace_sub_mul_sub a b x y
  rw [hab, hab', hux, hvx] at hsum
  have hax := re_trace_mul_le_matrixLpGauge_mul_matrixLpGauge hpq a x
  have hby := re_trace_mul_le_matrixLpGauge_mul_matrixLpGauge hpq b y
  -- `2 s t ≤ s ^ 2 + t ^ 2`, and `2 s t ≤ c s ^ 2 + c⁻¹ t ^ 2` for the second pair.
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
  have h₁ := two_mul_le_add_sq (matrixLpGauge p a) (matrixLpGauge q x)
  have h₂ : 2 * (matrixLpGauge p b * matrixLpGauge q y) ≤
      c * matrixLpGauge p b ^ 2 + c⁻¹ * matrixLpGauge q y ^ 2 := by
    nlinarith [mul_nonneg (inv_pos.mpr hc).le
      (sq_nonneg (c * matrixLpGauge p b - matrixLpGauge q y))]
  -- `S = 2 re tr (a x) + 2 re tr (b y) ≤ 2 ‖a‖ₚ ‖x‖_q + 2 ‖b‖ₚ ‖y‖_q
  --   ≤ ‖a‖ₚ ^ 2 + c ‖b‖ₚ ^ 2 + ‖x‖_q ^ 2 + c⁻¹ ‖y‖_q ^ 2 ≤ S / 2 + ‖x‖_q ^ 2 + c⁻¹ ‖y‖_q ^ 2`.
  linarith

/-- Two-uniform smoothness of `‖·‖_q` with constant `c` gives two-uniform convexity of the dual
gauge `‖·‖ₚ` with constant `c⁻¹`. -/
private theorem twoUniformlyConvex_of_twoUniformlySmooth {p q : ℝ≥0} (hpq : p.HolderConjugate q)
    {c : ℝ} (hc : 0 < c)
    (h : ∀ x y : CStarMatrix n n ℂ,
      (matrixLpGauge q (x + y) ^ 2 + matrixLpGauge q (x - y) ^ 2) / 2 ≤
        matrixLpGauge q x ^ 2 + c * matrixLpGauge q y ^ 2)
    (u v : CStarMatrix n n ℂ) :
    matrixLpGauge p u ^ 2 + c⁻¹ * matrixLpGauge p v ^ 2 ≤
      (matrixLpGauge p (u + v) ^ 2 + matrixLpGauge p (u - v) ^ 2) / 2 := by
  obtain ⟨x, hx, hxu⟩ := exists_matrixLpGauge_eq_and_re_trace_mul_eq hpq.symm u
  obtain ⟨y, hy, hyv⟩ := exists_matrixLpGauge_eq_and_re_trace_mul_eq hpq.symm v
  rw [CStarMatrix.ofMatrix_symm_mul, Matrix.trace_mul_comm, ← CStarMatrix.ofMatrix_symm_mul]
    at hxu hyv
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  -- Pair `v` with `c⁻¹ y` in place of `y`.
  have hy' : matrixLpGauge q ((c⁻¹ : ℂ) • y) = c⁻¹ * matrixLpGauge p v := by
    rw [matrixLpGauge_smul hpq.symm.pos, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg hci.le, hy]
  have hyv' : (Matrix.trace (CStarMatrix.ofMatrix.symm (v * (c⁻¹ : ℂ) • y))).re =
      c⁻¹ * matrixLpGauge p v ^ 2 := by
    rw [mul_smul_comm, CStarMatrix.ofMatrix_symm_smul, Matrix.trace_smul, smul_eq_mul,
      ← Complex.ofReal_inv, Complex.re_ofReal_mul, hyv]
  have hsmooth := h x ((c⁻¹ : ℂ) • y)
  rw [hx, hy'] at hsmooth
  have hsum := re_trace_add_mul_add_add_re_trace_sub_mul_sub u v x ((c⁻¹ : ℂ) • y)
  rw [hxu, hyv'] at hsum
  have h₁ := re_trace_mul_le_matrixLpGauge_mul_matrixLpGauge hpq (u + v) (x + (c⁻¹ : ℂ) • y)
  have h₂ := re_trace_mul_le_matrixLpGauge_mul_matrixLpGauge hpq (u - v) (x - (c⁻¹ : ℂ) • y)
  have h₃ := two_mul_le_add_sq (matrixLpGauge p (u + v)) (matrixLpGauge q (x + (c⁻¹ : ℂ) • y))
  have h₄ := two_mul_le_add_sq (matrixLpGauge p (u - v)) (matrixLpGauge q (x - (c⁻¹ : ℂ) • y))
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
  have hsq : c * (c⁻¹ * matrixLpGauge p v) ^ 2 = c⁻¹ * matrixLpGauge p v ^ 2 := by
    rw [mul_pow, ← mul_assoc, sq c⁻¹, ← mul_assoc, hcc, one_mul]
  -- `2 ‖u‖ₚ ^ 2 + 2 c⁻¹ ‖v‖ₚ ^ 2 = re tr ((u + v) (x + c⁻¹ y)) + re tr ((u - v) (x - c⁻¹ y))
  --   ≤ (‖u + v‖ₚ ^ 2 + ‖u - v‖ₚ ^ 2 + ‖x + c⁻¹ y‖_q ^ 2 + ‖x - c⁻¹ y‖_q ^ 2) / 2`, and smoothness
  -- bounds the last two terms by `‖u‖ₚ ^ 2 + c⁻¹ ‖v‖ₚ ^ 2`.
  linarith

/-- **Duality of two-uniform convexity and smoothness for the Schatten gauges.** For conjugate
exponents `p` and `q` and `0 < c`, `‖u‖ₚ ^ 2 + c ‖v‖ₚ ^ 2 ≤ (‖u + v‖ₚ ^ 2 + ‖u - v‖ₚ ^ 2) / 2` for
all `u` and `v` exactly when `(‖x + y‖_q ^ 2 + ‖x - y‖_q ^ 2) / 2 ≤ ‖x‖_q ^ 2 + c⁻¹ ‖y‖_q ^ 2` for
all `x` and `y`. -/
theorem forall_matrixLpGauge_twoUniformlyConvex_iff_forall_twoUniformlySmooth {p q : ℝ≥0}
    (hpq : p.HolderConjugate q) {c : ℝ} (hc : 0 < c) :
    (∀ u v : CStarMatrix n n ℂ, matrixLpGauge p u ^ 2 + c * matrixLpGauge p v ^ 2 ≤
      (matrixLpGauge p (u + v) ^ 2 + matrixLpGauge p (u - v) ^ 2) / 2) ↔
    ∀ x y : CStarMatrix n n ℂ,
      (matrixLpGauge q (x + y) ^ 2 + matrixLpGauge q (x - y) ^ 2) / 2 ≤
        matrixLpGauge q x ^ 2 + c⁻¹ * matrixLpGauge q y ^ 2 := by
  refine ⟨twoUniformlySmooth_of_twoUniformlyConvex hpq hc, fun h ↦ ?_⟩
  simpa only [inv_inv] using twoUniformlyConvex_of_twoUniformlySmooth hpq (inv_pos.mpr hc) h

/-- **Duality of the Ball–Carlen–Lieb inequalities for matrices.** For conjugate exponents `p`
and `q`, `‖u‖ₚ ^ 2 + (p - 1) ‖v‖ₚ ^ 2 ≤ (‖u + v‖ₚ ^ 2 + ‖u - v‖ₚ ^ 2) / 2` for all `u` and `v`
exactly when `(‖x + y‖_q ^ 2 + ‖x - y‖_q ^ 2) / 2 ≤ ‖x‖_q ^ 2 + (q - 1) ‖y‖_q ^ 2` for all `x`
and `y`. -/
theorem forall_matrixLpGauge_twoUniformlyConvex_sub_one_iff_forall_twoUniformlySmooth_sub_one
    {p q : ℝ≥0} (hpq : p.HolderConjugate q) :
    (∀ u v : CStarMatrix n n ℂ, matrixLpGauge p u ^ 2 + ((p : ℝ) - 1) * matrixLpGauge p v ^ 2 ≤
      (matrixLpGauge p (u + v) ^ 2 + matrixLpGauge p (u - v) ^ 2) / 2) ↔
    ∀ x y : CStarMatrix n n ℂ,
      (matrixLpGauge q (x + y) ^ 2 + matrixLpGauge q (x - y) ^ 2) / 2 ≤
        matrixLpGauge q x ^ 2 + ((q : ℝ) - 1) * matrixLpGauge q y ^ 2 := by
  have hpq' := NNReal.holderConjugate_coe_iff.mpr hpq
  have hinv : ((p : ℝ) - 1)⁻¹ = (q : ℝ) - 1 := by
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination hpq'.mul_eq_add
  simpa only [hinv] using
    forall_matrixLpGauge_twoUniformlyConvex_iff_forall_twoUniformlySmooth hpq hpq'.sub_one_pos

end TauCeti
