/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import TauCeti.Algebra.Algebra.Spectrum.Quasispectrum
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Loewner-order bounds on the matrix exponential

For a matrix `A` with `0 ≤ A ≤ L` in the Loewner order, the eigenvalues of `A` lie in `[0, L]`
(`TauCeti.spectrum_subset_Icc_of_nonneg_of_le_algebraMap`), so scalar bounds on `x ↦ e^{θ x}`
over `[0, L]` transfer to `exp (θ A)` through the continuous functional calculus. These are the
deterministic inputs of the matrix Chernoff inequality. For Hermitian matrices with eigenvalues
bounded above, the tangent and quadratic bounds below supply the matrix Bernstein inequality,
while the exponential norm bound gives integrability under a finite measure.

## Main results

* `Matrix.exp_smul_le_one_add_smul`: the chord bound `exp (θ A) ≤ 1 + ((e^{θ L} - 1) / L) A`.
* `Matrix.exp_smul_mem_Icc`: `e^{-|θ| L} ≤ exp (θ A) ≤ e^{|θ| L}`.
* `Matrix.IsHermitian.one_add_le_exp`: the tangent bound `1 + A ≤ exp A`.
* `Matrix.IsHermitian.exp_smul_le_one_add_smul_add_smul_sq`: the quadratic majorant of
  `exp (θ A)` for eigenvalues bounded above.
* `Matrix.IsHermitian.norm_exp_le`: `‖exp A‖ ≤ e^r` for eigenvalues at most `r`.

## References

* R. Ahlswede and A. Winter, *Strong converse for identification via quantum channels*, IEEE
  Transactions on Information Theory **48** (2002), 569–579, Theorem 19.
* J. A. Tropp, *User-friendly tail bounds for sums of random matrices*, Foundations of
  Computational Mathematics **12** (2012), 389–434, proof of Lemma 5.8 and Lemma 6.7.
-/

public section

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- **The chord bound on the matrix exponential** (Ahlswede and Winter 2002, Theorem 19; Tropp
2012, proof of Lemma 5.8). If `0 ≤ A ≤ L` in the Loewner order, then
`exp (θ A) ≤ 1 + ((e^{θ L} - 1) / L) A` for every real `θ`. This is the transfer of the convexity
bound `e^{θ x} ≤ 1 + ((e^{θ L} - 1) / L) x` on `[0, L]`. At `L = 0` the hypotheses force `A = 0`,
and both sides are `1`. -/
theorem exp_smul_le_one_add_smul (A : Matrix n n 𝕜) {L : ℝ} (hA₀ : 0 ≤ A) (hAL : A ≤ L • 1)
    (θ : ℝ) : NormedSpace.exp (θ • A) ≤ 1 + ((Real.exp (θ * L) - 1) / L) • A := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hA : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA₀
  have hspec := TauCeti.spectrum_subset_Icc_of_nonneg_of_le_algebraMap hA₀
    (hAL.trans_eq (Algebra.algebraMap_eq_smul_one L).symm)
  rw [← CFC.real_exp_eq_normedSpace_exp ((IsSelfAdjoint.all θ).smul hA),
    ← cfc_comp_smul θ Real.exp A]
  calc cfc (fun x ↦ Real.exp (θ • x)) A
      ≤ cfc (fun x ↦ 1 + (Real.exp (θ * L) - 1) / L * x) A := by
        refine cfc_mono fun x hx ↦ ?_
        obtain ⟨hx₀, hxL⟩ := hspec hx
        rcases hx₀.eq_or_lt with rfl | hx₀
        · simp
        have hL : 0 < L := hx₀.trans_le hxL
        have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (θ * L))
          (sub_nonneg.2 ((div_le_one hL).2 hxL)) (div_nonneg hx₀.le hL.le)
          (sub_add_cancel 1 (x / L))
        simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
        calc Real.exp (θ • x) = Real.exp (x / L * (θ * L)) := by
              rw [smul_eq_mul]; congr 1; field_simp
          _ ≤ 1 - x / L + x / L * Real.exp (θ * L) := h
          _ = 1 + (Real.exp (θ * L) - 1) / L * x := by ring
    _ = 1 + ((Real.exp (θ * L) - 1) / L) • A := by
        rw [cfc_const_add .., cfc_const_mul_id .., map_one]

/-- If `0 ≤ A ≤ L` in the Loewner order, then `e^{-|θ| L} ≤ exp (θ A) ≤ e^{|θ| L}` for every real
`θ`, since the eigenvalues of `θ A` lie in `[-|θ| L, |θ| L]`. -/
theorem exp_smul_mem_Icc (A : Matrix n n 𝕜) {L : ℝ} (hA₀ : 0 ≤ A) (hAL : A ≤ L • 1) (θ : ℝ) :
    NormedSpace.exp (θ • A) ∈ Set.Icc (algebraMap ℝ (Matrix n n 𝕜) (Real.exp (-(|θ| * L))))
      (algebraMap ℝ (Matrix n n 𝕜) (Real.exp (|θ| * L))) := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hA : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA₀
  have hspec : ∀ x ∈ spectrum ℝ A, |θ • x| ≤ |θ| * L := fun x hx ↦ by
    obtain ⟨hx₀, hxL⟩ := TauCeti.spectrum_subset_Icc_of_nonneg_of_le_algebraMap hA₀
      (hAL.trans_eq (Algebra.algebraMap_eq_smul_one L).symm) hx
    rw [smul_eq_mul, abs_mul, abs_of_nonneg hx₀]
    exact mul_le_mul_of_nonneg_left hxL (abs_nonneg θ)
  rw [← CFC.real_exp_eq_normedSpace_exp ((IsSelfAdjoint.all θ).smul hA),
    ← cfc_comp_smul θ Real.exp A, ← cfc_const (Real.exp (-(|θ| * L))) A,
    ← cfc_const (Real.exp (|θ| * L)) A]
  exact ⟨cfc_mono fun x hx ↦ Real.exp_le_exp.2 (neg_le_of_abs_le (hspec x hx)),
    cfc_mono fun x hx ↦ Real.exp_le_exp.2 (le_of_abs_le (hspec x hx))⟩

/-- For a Hermitian matrix `A`, `1 + A ≤ exp A` in the Loewner order: the transfer of
`1 + x ≤ e^x`. -/
theorem IsHermitian.one_add_le_exp {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    1 + A ≤ NormedSpace.exp A := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hsa : IsSelfAdjoint A := hA.isSelfAdjoint
  have h : 1 + A = cfc (fun x : ℝ ↦ 1 + x) A := by
    rw [cfc_const_add 1 (fun x : ℝ ↦ x) A, cfc_id' ℝ A, map_one]
  rw [← CFC.real_exp_eq_normedSpace_exp hsa, h]
  exact cfc_mono fun x _ ↦ by linarith [Real.add_one_le_exp x]

/-- **The Bernstein bound on the matrix exponential** (Tropp 2012, Lemma 6.7). If every
eigenvalue of the Hermitian matrix `A` is at most `b`, with `0 ≤ b`, `0 ≤ θ` and `θ * b < 3`, then
`exp (θ A) ≤ 1 + θ A + (θ² / (2 (1 - θ b / 3))) A²` in the Loewner order. This is the transfer of
the scalar bound `Real.exp_mul_le_one_add_mul_add_mul_sq_of_le`. -/
theorem IsHermitian.exp_smul_le_one_add_smul_add_smul_sq {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {b θ : ℝ} (hAb : ∀ x ∈ spectrum ℝ A, x ≤ b) (hb : 0 ≤ b) (hθ : 0 ≤ θ) (hθb : θ * b < 3) :
    NormedSpace.exp (θ • A) ≤ 1 + θ • A + (θ ^ 2 / (2 * (1 - θ * b / 3))) • (A * A) := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hsa : IsSelfAdjoint A := hA.isSelfAdjoint
  have h1 : NormedSpace.exp (θ • A) = cfc (fun x : ℝ ↦ Real.exp (θ * x)) A := by
    rw [← CFC.real_exp_eq_normedSpace_exp ((IsSelfAdjoint.all θ).smul hsa),
      ← cfc_comp_smul θ Real.exp A]
    simp only [smul_eq_mul]
  have h2 : 1 + θ • A + (θ ^ 2 / (2 * (1 - θ * b / 3))) • (A * A) =
      cfc (fun x : ℝ ↦ 1 + θ * x + θ ^ 2 / (2 * (1 - θ * b / 3)) * x ^ 2) A := by
    rw [cfc_add A (fun x : ℝ ↦ 1 + θ * x) fun x ↦ θ ^ 2 / (2 * (1 - θ * b / 3)) * x ^ 2,
      cfc_const_add 1 (fun x : ℝ ↦ θ * x) A, cfc_const_mul_id θ A,
      cfc_const_mul _ (fun x : ℝ ↦ x ^ 2) A, cfc_pow_id A 2, map_one, pow_two A]
  rw [h1, h2]
  exact cfc_mono fun x hx ↦ Real.exp_mul_le_one_add_mul_add_mul_sq_of_le (hAb x hx) hb hθ hθb

/-- If every eigenvalue of the Hermitian matrix `A` is at most `r`, then `‖exp A‖ ≤ e^r` in the
Euclidean operator norm. -/
theorem IsHermitian.norm_exp_le {A : Matrix n n 𝕜} (hA : A.IsHermitian) {r : ℝ}
    (hr : ∀ x ∈ spectrum ℝ A, x ≤ r) : ‖NormedSpace.exp A‖ ≤ Real.exp r := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  rw [← CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint]
  refine norm_cfc_le (Real.exp_pos r).le fun x hx ↦ ?_
  rw [Real.norm_of_nonneg (Real.exp_pos x).le]
  exact Real.exp_le_exp.2 (hr x hx)

end Matrix
