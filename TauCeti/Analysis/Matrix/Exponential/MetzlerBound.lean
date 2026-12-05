/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Exponential.Metzler

/-!
# Entrywise lower bounds for the matrix exponential

A single term of the shifted matrix exponential bounds the corresponding entry from below
when the remaining terms at that entry are nonnegative. For a nonnegative time it is
enough that the shifted generator be entrywise nonnegative.

The single-term argument is adapted from [Axiom Math's `CycleCutoff`](https://github.com/AxiomMath/CycleCutoff/blob/4e849131d4de455192aaae9ef510b90a1e81fb2b/CycleCutoff/Generator/SemigroupLower.lean#L38-L64).
-/

public section

open NormedSpace
open scoped Matrix.Norms.Operator

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A shifted exponential term bounds the same entry of `exp B` when the remaining powers
of the shifted matrix are nonnegative at that entry. -/
theorem exp_shifted_series_term_le_exp_apply (B : Matrix ι ι ℝ) (c : ℝ) (k : ℕ) (i j : ι)
    (hrest : ∀ l : ℕ, l ≠ k → 0 ≤ ((B + c • 1) ^ l) i j) :
    Real.exp (-c) * ((k.factorial : ℝ)⁻¹ * ((B + c • 1) ^ k) i j) ≤ exp B i j := by
  have hexp : exp B = Real.exp (-c) • exp (B + c • 1) := by
    conv_lhs => rw [← add_neg_cancel_right B (c • 1), ← neg_smul]
    exact exp_add_real_smul_one _ _
  have hterm := le_hasSum (exp_series_hasSum_exp_apply (B + c • 1) i j) k fun l hne ↦ by
    rw [Rat.smul_def]
    exact mul_nonneg (by positivity) (hrest l hne)
  rw [hexp, Matrix.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (by simpa [Rat.smul_def] using hterm) (Real.exp_pos _).le

/-- At nonnegative time, an entrywise nonnegative shift of the generator bounds the
exponential from below by each term of its shifted power series. -/
theorem exp_shifted_series_term_le_exp_smul_apply {B : Matrix ι ι ℝ} {c t : ℝ}
    (ht : 0 ≤ t) (hshift : ∀ i j, 0 ≤ (B + c • 1) i j) (k : ℕ) (i j : ι) :
    Real.exp (-(c * t)) * (t ^ k / k.factorial) * ((B + c • 1) ^ k) i j ≤ exp (t • B) i j := by
  have hscaled : t • B + (c * t) • (1 : Matrix ι ι ℝ) = t • (B + c • 1) := by
    rw [smul_add, smul_smul, mul_comm c t]
  have hnonneg (u v : ι) : 0 ≤ (t • (B + c • 1)) u v := mul_nonneg ht (hshift u v)
  have h := exp_shifted_series_term_le_exp_apply (t • B) (c * t) k i j
    (fun l _ ↦ hscaled ▸ pow_apply_nonneg hnonneg l i j)
  rw [hscaled, smul_pow, Matrix.smul_apply, smul_eq_mul] at h
  convert h using 1
  ring

end Matrix
