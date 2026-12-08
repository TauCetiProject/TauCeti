/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Trace.MonotoneConvex

/-!
# Order bounds for the trace exponential of a Hermitian matrix

For a Hermitian matrix `A` over `𝕜 = ℝ, ℂ` the trace exponential `Tr exp A = ∑ᵢ e^{λᵢ}` is a sum
of positive terms, one for each eigenvalue `λᵢ` of `A`. This file records the order bounds on
`Tr exp` that the matrix Laplace transform method uses to turn bounds on trace exponentials into
tail bounds for eigenvalues, together with the continuity of `Tr exp` that makes it measurable.

* `Matrix.continuous_re_trace_exp_add`: `A ↦ Tr exp (H + A)` is continuous.
* `Matrix.IsHermitian.re_trace_exp_le_of_le`: `Tr exp` is monotone in the Loewner order.
* `Matrix.IsHermitian.re_trace_exp_nonneg`: `Tr exp A` is nonnegative.
* `Matrix.IsHermitian.exp_le_re_trace_exp`: `e^x ≤ Tr exp A` for every eigenvalue `x` of `A`.
* `Matrix.IsHermitian.re_trace_exp_add_le`: `Tr exp (H + X) ≤ e^r Tr exp X` when every eigenvalue
  of `H` is at most `r`.
* `Matrix.IsHermitian.re_trace_exp_le_card_mul_exp`: `Tr exp A ≤ d e^r` for a `d × d` Hermitian
  matrix `A` whose eigenvalues are at most `r`.

## References

* J. A. Tropp, *User-friendly tail bounds for sums of random matrices*, Foundations of
  Computational Mathematics **12** (2012), 389–434, Section 2.
-/

public section

noncomputable section

open NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The real part of the trace exponential `Tr exp (H + A)` is continuous as a function of
`A`. -/
theorem continuous_re_trace_exp_add (H : Matrix n n 𝕜) :
    Continuous fun A : Matrix n n 𝕜 ↦ RCLike.re (NormedSpace.exp (H + A)).trace := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix n n 𝕜) := .restrictScalars ℚ ℝ _
  exact RCLike.continuous_re.comp
    ((NormedSpace.exp_continuous.comp (continuous_const.add continuous_id)).matrix_trace)

/-- The trace exponential is monotone in the Loewner order: if `A` is Hermitian and `A ≤ B`, then
`Tr exp A ≤ Tr exp B`. -/
theorem IsHermitian.re_trace_exp_le_of_le {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hAB : A ≤ B) :
    RCLike.re (NormedSpace.exp A).trace ≤ RCLike.re (NormedSpace.exp B).trace := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hB : B.IsHermitian := by simpa using hA.add (Matrix.le_iff.1 hAB).isHermitian
  rw [← CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint,
    ← CFC.real_exp_eq_normedSpace_exp hB.isSelfAdjoint]
  exact TauCeti.re_trace_cfc_le_of_le (Real.exp_monotone.monotoneOn Set.univ) (Set.subset_univ _)
    (Set.subset_univ _) hAB

/-- The trace exponential of a Hermitian matrix has nonnegative real part. -/
theorem IsHermitian.re_trace_exp_nonneg {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    0 ≤ RCLike.re (NormedSpace.exp A).trace :=
  (RCLike.nonneg_iff.1 hA.posDef_exp.posSemidef.trace_nonneg).1

/-- The exponential of each eigenvalue of a Hermitian matrix `A` is at most `Tr exp A`. -/
theorem IsHermitian.exp_le_re_trace_exp {A : Matrix n n 𝕜} (hA : A.IsHermitian) {x : ℝ}
    (hx : x ∈ spectrum ℝ A) : Real.exp x ≤ RCLike.re (NormedSpace.exp A).trace := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  obtain ⟨i, rfl⟩ := hA.spectrum_real_eq_range_eigenvalues ▸ hx
  rw [← CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint, hA.trace_cfc, map_sum]
  simp only [RCLike.ofReal_re]
  exact Finset.single_le_sum (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)

/-- If every eigenvalue of the Hermitian matrix `H` is at most `r`, then
`Tr exp (H + X) ≤ e^r Tr exp X` for every Hermitian `X`. -/
theorem IsHermitian.re_trace_exp_add_le {H X : Matrix n n 𝕜} (hH : H.IsHermitian)
    (hX : X.IsHermitian) {r : ℝ} (hr : ∀ x ∈ spectrum ℝ H, x ≤ r) :
    RCLike.re (NormedSpace.exp (H + X)).trace ≤
      Real.exp r * RCLike.re (NormedSpace.exp X).trace := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hle : H + X ≤ algebraMap ℝ (Matrix n n 𝕜) r + X :=
    add_le_add_left (le_algebraMap_of_spectrum_le hr hH.isSelfAdjoint) X
  refine (IsHermitian.re_trace_exp_le_of_le (hH.add hX) hle).trans_eq ?_
  rw [Matrix.exp_add_of_commute _ _ (Algebra.commutes r X), ← algebraMap_exp_comm]
  simp [Algebra.algebraMap_eq_smul_one, trace_smul, RCLike.smul_re, Real.exp_eq_exp_ℝ]

/-- If every eigenvalue of the Hermitian `d × d` matrix `A` is at most `r`, then
`Tr exp A ≤ d e^r`. -/
theorem IsHermitian.re_trace_exp_le_card_mul_exp {A : Matrix n n 𝕜} (hA : A.IsHermitian) {r : ℝ}
    (hr : ∀ x ∈ spectrum ℝ A, x ≤ r) :
    RCLike.re (NormedSpace.exp A).trace ≤ Fintype.card n * Real.exp r := by
  simpa [mul_comm] using hA.re_trace_exp_add_le isHermitian_zero hr

end Matrix
