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

/-!
# Loewner-order bounds on the matrix exponential

For a matrix `A` with `0 ≤ A ≤ L` in the Loewner order, the eigenvalues of `A` lie in `[0, L]`
(`TauCeti.spectrum_subset_Icc_of_nonneg_of_le_algebraMap`), so scalar bounds on `x ↦ e^{θ x}`
over `[0, L]` transfer to `exp (θ A)` through the continuous functional calculus. These are the
deterministic inputs of the matrix Chernoff inequality.

## Main results

* `Matrix.exp_smul_le_one_add_smul`: the chord bound `exp (θ A) ≤ 1 + ((e^{θ L} - 1) / L) A`.
* `Matrix.exp_smul_mem_Icc`: `e^{-|θ| L} ≤ exp (θ A) ≤ e^{|θ| L}`.

## References

* R. Ahlswede and A. Winter, *Strong converse for identification via quantum channels*, IEEE
  Transactions on Information Theory **48** (2002), 569–579, Theorem 19.
* J. A. Tropp, *User-friendly tail bounds for sums of random matrices*, Foundations of
  Computational Mathematics **12** (2012), 389–434, proof of Lemma 5.8.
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

end Matrix
