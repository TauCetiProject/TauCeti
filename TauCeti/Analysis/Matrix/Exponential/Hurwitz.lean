/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Matrix.PositivelyStable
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
This also covers matrices with nontrivial Jordan blocks.

## References

* E. D. Sontag, *Mathematical Control Theory*, second edition, Proposition C.5.1(1), p. 491.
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

end Matrix
