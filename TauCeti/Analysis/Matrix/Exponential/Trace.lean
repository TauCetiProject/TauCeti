/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Trace.MonotoneConvex
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# The derivative and order bounds of the trace exponential

For a Hermitian matrix `A` over `𝕜 = ℝ, ℂ` the trace exponential `Tr exp A = ∑ᵢ e^{λᵢ}` is a sum
of positive terms, one for each eigenvalue `λᵢ` of `A`. This file records the order bounds on
`Tr exp` that the matrix Laplace transform method uses to turn bounds on trace exponentials into
tail bounds for eigenvalues, together with the continuity of `Tr exp` that makes it measurable.

It also records the derivative `d/dt Tr exp (H + t K) = Tr (exp (H + t K) * K)` of the trace
exponential along a line, for all square matrices `H` and `K`, Hermitian or not: the Fréchet
derivative of the exponential at `X` inserts the direction `K` in every position of each power
`X ^ m` of its series, and the trace of each insertion `X ^ (m - i) * K * X ^ i` equals
`Tr (X ^ m * K)` by cyclicity, so the trace of the derivative is the trace of the series of
`exp X * K`.

* `Matrix.hasDerivAt_trace_exp_add_smul`: `d/dt Tr exp (H + t K) = Tr (exp (H + t K) * K)`.
* `Matrix.continuous_re_trace_exp_add`: `A ↦ Tr exp (H + A)` is continuous.
* `Matrix.IsHermitian.re_trace_exp_le_of_le`: `Tr exp` is monotone in the Loewner order.
* `Matrix.IsHermitian.re_trace_exp_nonneg`: `Tr exp A` is nonnegative.
* `Matrix.IsHermitian.exp_le_re_trace_exp`: `e^x ≤ Tr exp A` for every eigenvalue `x` of `A`.
* `Matrix.IsHermitian.re_trace_exp_add_le`: `Tr exp (H + X) ≤ e^r Tr exp X` when every eigenvalue
  of `H` is at most `r`.
* `Matrix.IsHermitian.re_trace_exp_le_card_mul_exp`: `Tr exp A ≤ d e^r` for a `d × d` Hermitian
  matrix `A` whose eigenvalues are at most `r`.
* `Matrix.IsHermitian.re_trace_exp_le_exp_norm_sub_mul`: `Tr exp A ≤ e^‖A - B‖ Tr exp B` for
  Hermitian `A` and `B`.
* `Matrix.IsHermitian.abs_log_re_trace_exp_sub_log_re_trace_exp_le`: `log Tr exp` is `1`-Lipschitz
  on the Hermitian matrices, `|log Tr exp A - log Tr exp B| ≤ ‖A - B‖`. This is the estimate
  behind the continuity of the pressure of a quantum spin system in its interaction.

## References

* J. A. Tropp, *User-friendly tail bounds for sums of random matrices*, Foundations of
  Computational Mathematics **12** (2012), 389–434, Section 2.
-/

public section

noncomputable section

open NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Nat

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- **The derivative of the trace exponential.** For square matrices `H` and `K`, the trace of
`exp (H + t K)` has derivative `Tr (exp (H + t K) * K)` in the real variable `t`. The matrices
need not commute or be Hermitian. -/
theorem hasDerivAt_trace_exp_add_smul (H K : Matrix n n 𝕜) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (exp (H + t • K)).trace) (exp (H + s • K) * K).trace s := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  set X := H + s • K
  have hline : HasDerivAt (fun t : ℝ ↦ H + t • K) K s := by
    simpa using ((hasDerivAt_id s).smul_const K).const_add H
  have hexp := (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) X).comp_hasDerivAt s hline
  have htr := (traceLinearMap n ℝ 𝕜).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hexp
  refine htr.congr_deriv ?_
  -- Compare the trace of the derivative series with the trace of the series of `exp X * K`.
  simp only [LinearMap.coe_toContinuousLinearMap', traceLinearMap_apply]
  have hder : HasSum (fun m : ℕ ↦ (TauCeti.expFDerivTerm ℝ X m K).trace)
      (TauCeti.expFDeriv ℝ X K).trace := by
    rw [TauCeti.expFDeriv_apply]
    exact (TauCeti.summable_expFDerivTerm_apply X K).hasSum.matrix_trace
  have hexpK : HasSum (fun m : ℕ ↦ ((m !⁻¹ : ℝ) • X ^ m * K).trace) (exp X * K).trace :=
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X).mul_right K).matrix_trace
  refine hder.unique (hexpK.congr_fun fun m ↦ ?_)
  -- Each insertion `X ^ (m - i) * K * X ^ i` has trace `Tr (X ^ m * K)`.
  have hcyc (i : ℕ) (hi : i ∈ Finset.range (m + 1)) :
      (X ^ (m - i) * K * X ^ i).trace = (X ^ m * K).trace := by
    rw [trace_mul_comm, ← mul_assoc, ← pow_add,
      Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  rw [TauCeti.expFDerivTerm_apply, trace_smul, trace_sum, Finset.sum_congr rfl hcyc]
  simp [Nat.factorial_succ, trace_smul, RCLike.real_smul_eq_coe_mul]
  field_simp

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
  have hB : B.IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr ((IsSelfAdjoint.iff_of_le hAB).mp hA.isSelfAdjoint)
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

/-- For Hermitian `A` and `B`, `Tr exp A ≤ e^‖A - B‖ Tr exp B`, for the `ℓ²` operator norm. -/
theorem IsHermitian.re_trace_exp_le_exp_norm_sub_mul {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    RCLike.re (NormedSpace.exp A).trace ≤
      Real.exp ‖A - B‖ * RCLike.re (NormedSpace.exp B).trace := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  simpa using (hA.sub hB).re_trace_exp_add_le hB fun x hx ↦
    (Real.le_norm_self x).trans (spectrum.norm_le_norm_of_mem hx)

/-- **`log Tr exp` is `1`-Lipschitz** on the Hermitian matrices, for the `ℓ²` operator norm:
`|log Tr exp A - log Tr exp B| ≤ ‖A - B‖`. -/
theorem IsHermitian.abs_log_re_trace_exp_sub_log_re_trace_exp_le {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |Real.log (RCLike.re (NormedSpace.exp A).trace) -
        Real.log (RCLike.re (NormedSpace.exp B).trace)| ≤ ‖A - B‖ := by
  cases isEmpty_or_nonempty n
  · simp [trace]
  have hpos {C : Matrix n n 𝕜} (hC : C.IsHermitian) : 0 < RCLike.re (NormedSpace.exp C).trace :=
    (RCLike.pos_iff.1 hC.posDef_exp.trace_pos).1
  -- each trace exponential is at most `e^‖A - B‖` times the other
  have hle {C D : Matrix n n 𝕜} (hC : C.IsHermitian) (hD : D.IsHermitian) :
      Real.log (RCLike.re (NormedSpace.exp C).trace) ≤
        ‖C - D‖ + Real.log (RCLike.re (NormedSpace.exp D).trace) := by
    have h := Real.log_le_log (hpos hC) (hC.re_trace_exp_le_exp_norm_sub_mul hD)
    rwa [Real.log_mul (Real.exp_pos _).ne' (hpos hD).ne', Real.log_exp] at h
  rw [abs_sub_le_iff]
  constructor
  · linarith [hle hA hB]
  · linarith [hle hB hA, norm_sub_rev A B]

end Matrix
