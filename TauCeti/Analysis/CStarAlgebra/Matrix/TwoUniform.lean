/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Matrix.Schatten
import TauCeti.Analysis.CStarAlgebra.Matrix.Holder
import TauCeti.Analysis.Matrix.Resolvent.HermitianDilation

/-!
# Two-uniform convexity and smoothness for the Schatten gauges of matrices: duality and reduction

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

Both inequalities also reduce to self-adjoint matrices: the Hermitian dilation
`x ↦ [[0, x⋆], [x, 0]]` is additive, has self-adjoint values of twice the size, and multiplies
`‖·‖ₚ` by `2 ^ (1 / p)` (`TauCeti.matrixLpGauge_fromBlocks_zero_conjTranspose`), so an inequality
for all self-adjoint matrices of size `n ⊕ n` gives the same inequality for all matrices of size
`n`. In particular the Ball–Carlen–Lieb inequalities need only be proved for self-adjoint
matrices.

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
* `TauCeti.forall_matrixLpGauge_twoUniformlyConvex_of_forall_isSelfAdjoint`,
  `TauCeti.forall_matrixLpGauge_twoUniformlySmooth_of_forall_isSelfAdjoint`: reduction of either
  inequality to self-adjoint matrices of twice the size.

## References

* K. Ball, E. A. Carlen and E. H. Lieb, *Sharp uniform convexity and smoothness inequalities for
  trace norms*, Invent. Math. 115 (1994), 463–482 (the duality between the two inequalities).
* É. Ricard and Q. Xu, *A noncommutative martingale convexity inequality*, Ann. Probab. 44
  (2016), 867–882 (the reduction to self-adjoint elements through `[[0, x⋆], [x, 0]]`).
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

section SelfAdjoint

/-! ### Reduction to self-adjoint matrices

The Hermitian dilation `x ↦ [[0, x⋆], [x, 0]]` is additive, takes values in the self-adjoint
matrices of twice the size, and multiplies `‖·‖ₚ` by `2 ^ (1 / p)`. Both sides of each two-uniform
inequality are homogeneous of degree two in the gauges, so an inequality that holds for all
self-adjoint matrices of size `n ⊕ n` holds for all matrices of size `n`. -/

open scoped _root_.Matrix

/-- The Hermitian dilation `[[0, x⋆], [x, 0]]` of a square C⋆-matrix
(`Matrix.hermitianDilationCLM`), as an additive map into the C⋆-matrices of twice the size. -/
private def dilation : CStarMatrix n n ℂ →+ CStarMatrix (n ⊕ n) (n ⊕ n) ℂ where
  toFun x := CStarMatrix.ofMatrix (Matrix.hermitianDilationCLM (CStarMatrix.ofMatrix.symm x))
  map_zero' := by simp
  map_add' x y := by rw [CStarMatrix.ofMatrix_symm_add, map_add, CStarMatrix.of_add_of]

private theorem dilation_apply (x : CStarMatrix n n ℂ) :
    dilation x =
      CStarMatrix.ofMatrix (Matrix.hermitianDilationCLM (CStarMatrix.ofMatrix.symm x)) :=
  rfl

private theorem isSelfAdjoint_dilation (x : CStarMatrix n n ℂ) : IsSelfAdjoint (dilation x) := by
  rw [dilation_apply]
  exact CStarMatrix.isSelfAdjoint_ofMatrix_iff.mpr (Matrix.isHermitian_hermitianDilationCLM _)

private theorem matrixLpGauge_dilation_sq (p : ℝ≥0) (x : CStarMatrix n n ℂ) :
    matrixLpGauge p (dilation x) ^ 2 = 4 ^ (1 / (p : ℝ)) * matrixLpGauge p x ^ 2 := by
  rw [dilation_apply, Matrix.hermitianDilationCLM_apply,
    matrixLpGauge_fromBlocks_zero_conjTranspose, Equiv.apply_symm_apply, mul_pow, sq (2 ^ _),
    ← Real.mul_rpow (by norm_num) (by norm_num)]
  norm_num

/-- The side `‖x‖ₚ ^ 2 + c ‖y‖ₚ ^ 2` of the two-uniform inequalities, evaluated at the dilations,
is `4 ^ (1 / p)` times its value at `x` and `y`. -/
private theorem matrixLpGauge_dilation_sq_add_mul_sq (p : ℝ≥0) (c : ℝ)
    (x y : CStarMatrix n n ℂ) :
    matrixLpGauge p (dilation x) ^ 2 + c * matrixLpGauge p (dilation y) ^ 2 =
      4 ^ (1 / (p : ℝ)) * (matrixLpGauge p x ^ 2 + c * matrixLpGauge p y ^ 2) := by
  rw [matrixLpGauge_dilation_sq, matrixLpGauge_dilation_sq]
  ring

/-- The side `(‖x + y‖ₚ ^ 2 + ‖x - y‖ₚ ^ 2) / 2` of the two-uniform inequalities, evaluated at the
dilations, is `4 ^ (1 / p)` times its value at `x` and `y`. -/
private theorem matrixLpGauge_dilation_parallelogram (p : ℝ≥0) (x y : CStarMatrix n n ℂ) :
    (matrixLpGauge p (dilation x + dilation y) ^ 2 +
        matrixLpGauge p (dilation x - dilation y) ^ 2) / 2 =
      4 ^ (1 / (p : ℝ)) *
        ((matrixLpGauge p (x + y) ^ 2 + matrixLpGauge p (x - y) ^ 2) / 2) := by
  rw [← map_add, ← map_sub, matrixLpGauge_dilation_sq, matrixLpGauge_dilation_sq]
  ring

/-- **Two-uniform convexity of the Schatten gauges reduces to self-adjoint matrices.** If
`‖u‖ₚ ^ 2 + c ‖v‖ₚ ^ 2 ≤ (‖u + v‖ₚ ^ 2 + ‖u - v‖ₚ ^ 2) / 2` for all self-adjoint `u` and `v` of
size `n ⊕ n`, then the same inequality holds for all `x` and `y` of size `n`. With `c = p - 1`
this reduces the Ball–Carlen–Lieb inequality for `1 < p ≤ 2` to self-adjoint matrices. -/
theorem forall_matrixLpGauge_twoUniformlyConvex_of_forall_isSelfAdjoint {p : ℝ≥0} {c : ℝ}
    (h : ∀ u v : CStarMatrix (n ⊕ n) (n ⊕ n) ℂ, IsSelfAdjoint u → IsSelfAdjoint v →
      matrixLpGauge p u ^ 2 + c * matrixLpGauge p v ^ 2 ≤
        (matrixLpGauge p (u + v) ^ 2 + matrixLpGauge p (u - v) ^ 2) / 2) :
    ∀ x y : CStarMatrix n n ℂ, matrixLpGauge p x ^ 2 + c * matrixLpGauge p y ^ 2 ≤
      (matrixLpGauge p (x + y) ^ 2 + matrixLpGauge p (x - y) ^ 2) / 2 := by
  intro x y
  have hxy := h (dilation x) (dilation y) (isSelfAdjoint_dilation x) (isSelfAdjoint_dilation y)
  rw [matrixLpGauge_dilation_sq_add_mul_sq, matrixLpGauge_dilation_parallelogram] at hxy
  exact le_of_mul_le_mul_left hxy (by positivity)

/-- **Two-uniform smoothness of the Schatten gauges reduces to self-adjoint matrices.** If
`(‖u + v‖ₚ ^ 2 + ‖u - v‖ₚ ^ 2) / 2 ≤ ‖u‖ₚ ^ 2 + c ‖v‖ₚ ^ 2` for all self-adjoint `u` and `v` of
size `n ⊕ n`, then the same inequality holds for all `x` and `y` of size `n`. With `c = p - 1`
this reduces the Ball–Carlen–Lieb inequality for `2 ≤ p` to self-adjoint matrices. -/
theorem forall_matrixLpGauge_twoUniformlySmooth_of_forall_isSelfAdjoint {p : ℝ≥0} {c : ℝ}
    (h : ∀ u v : CStarMatrix (n ⊕ n) (n ⊕ n) ℂ, IsSelfAdjoint u → IsSelfAdjoint v →
      (matrixLpGauge p (u + v) ^ 2 + matrixLpGauge p (u - v) ^ 2) / 2 ≤
        matrixLpGauge p u ^ 2 + c * matrixLpGauge p v ^ 2) :
    ∀ x y : CStarMatrix n n ℂ, (matrixLpGauge p (x + y) ^ 2 + matrixLpGauge p (x - y) ^ 2) / 2 ≤
      matrixLpGauge p x ^ 2 + c * matrixLpGauge p y ^ 2 := by
  intro x y
  have hxy := h (dilation x) (dilation y) (isSelfAdjoint_dilation x) (isSelfAdjoint_dilation y)
  rw [matrixLpGauge_dilation_sq_add_mul_sq, matrixLpGauge_dilation_parallelogram] at hxy
  exact le_of_mul_le_mul_left hxy (by positivity)

end SelfAdjoint

end TauCeti
