/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Matrix.PositivelyStable
public import TauCeti.Analysis.Matrix.SchurStable
import TauCeti.Analysis.Matrix.Exponential.Spectrum
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential.Spectrum

/-!
# Hurwitz stability and decay of the matrix exponential

A real matrix `A` is Hurwitz when all its complex eigenvalues lie in the open left half-plane.
The complex spectrum matters: the generator of a plane rotation has eigenvalues `±i` and no
real eigenvalues, yet its exponential does not decay.

For the system `x' = A x`, `Matrix.isHurwitz_iff_tendsto_exp` states that the solution operator
`exp (t • A)` tends to zero as `t → +∞` exactly when `A` is Hurwitz.
We apply the spectral criterion in a complex Banach algebra to the
complexification of `A`, which preserves the matrix exponential and the Euclidean operator norm.
This also covers matrices with nontrivial Jordan blocks. The quantitative form of one direction
is the exponential decay of the entries of `exp (t • A)` for a Hurwitz matrix
(`Matrix.IsHurwitz.exists_abs_exp_smul_apply_le`).

The spectral mapping theorem for the matrix exponential (`Matrix.spectrum_exp`) shows that `A` is
Hurwitz exactly when `exp A` is Schur stable (`Matrix.isHurwitz_iff_isSchurStable_exp`).

## References

* E. D. Sontag, *Mathematical Control Theory*, second edition, Proposition C.5.1(1), p. 491.
* K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for Scientists and Engineers*,
  second edition, 2020: Theorem 5.1, p. 5-13.
-/

public section

open Filter Topology NormedSpace

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator in
/-- A real matrix `A` is Hurwitz if and only if `exp (t • A)` tends to zero as `t → +∞`. -/
theorem isHurwitz_iff_tendsto_exp (A : Matrix n n ℝ) :
    A.IsHurwitz ↔ Tendsto (fun t : ℝ ↦ exp (t • A)) atTop (𝓝 0) := by
  have hmap (t : ℝ) : (t : ℂ) • A.map ((↑) : ℝ → ℂ) = (t • A).map ((↑) : ℝ → ℂ) := by
    ext i j
    simp [smul_eq_mul]
  rw [isHurwitz_iff, Complex.coe_algebraMap, ← TauCeti.tendsto_exp_smul_iff_forall_re_neg,
    tendsto_zero_iff_norm_tendsto_zero]
  simp only [hmap, exp_map_ofReal, l2_opNorm_map_ofReal]
  exact tendsto_zero_iff_norm_tendsto_zero.symm

/-- The exponential `exp (t • A)` of a Hurwitz matrix `A` tends to `0` as `t → ∞`. -/
theorem IsHurwitz.tendsto_exp {A : Matrix n n ℝ} (hA : A.IsHurwitz) :
    Tendsto (fun t : ℝ ↦ exp (t • A)) atTop (𝓝 0) :=
  (isHurwitz_iff_tendsto_exp A).1 hA

open scoped Matrix.Norms.L2Operator in
/-- **Exponential decay for a Hurwitz matrix.** The entries of `exp (t • A)` for a Hurwitz
matrix `A` satisfy `|exp (t • A) i j| ≤ K * exp (-α t)` for all `t ≥ 0`, with constants
`K, α > 0`. -/
theorem IsHurwitz.exists_abs_exp_smul_apply_le {A : Matrix n n ℝ} (hA : A.IsHurwitz) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ t : ℝ, 0 ≤ t → ∀ i j, |exp (t • A) i j| ≤ K * Real.exp (-α * t) := by
  obtain ⟨K, α, hK, hα, h⟩ :=
    TauCeti.exists_norm_exp_smul_le_of_re_neg (A.map (algebraMap ℝ ℂ)) (isHurwitz_iff.1 hA)
  refine ⟨K, α, hK, hα, fun t ht i j ↦ ?_⟩
  calc |exp (t • A) i j| = ‖exp ((t : ℂ) • A.map (algebraMap ℝ ℂ)) i j‖ := by
        rw [exp_ofReal_smul_map_algebraMap, map_apply, Complex.coe_algebraMap, Complex.norm_real,
          Real.norm_eq_abs]
    _ ≤ ‖exp ((t : ℂ) • A.map (algebraMap ℝ ℂ))‖ := norm_apply_le_l2_opNorm _ _ _
    _ ≤ K * Real.exp (-α * t) := h t ht

/-- **Hurwitz and Schur stability.** A real square matrix `A` is Hurwitz if and only if its
exponential `exp A` is Schur stable. -/
theorem isHurwitz_iff_isSchurStable_exp {A : Matrix n n ℝ} :
    A.IsHurwitz ↔ (exp A).IsSchurStable := by
  have hexp : (exp A).map (algebraMap ℝ ℂ) = exp (A.map (algebraMap ℝ ℂ)) := by
    rw [Complex.coe_algebraMap, exp_map_ofReal]
  simp only [isHurwitz_iff, isSchurStable_iff, hexp, spectrum_exp, Set.forall_mem_image,
    ← Complex.exp_eq_exp_ℂ, Complex.norm_exp, Real.exp_lt_one_iff]

end Matrix
