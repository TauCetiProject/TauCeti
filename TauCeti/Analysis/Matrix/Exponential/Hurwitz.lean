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
# Hurwitz stability of real matrices

A real matrix `A` is Hurwitz when all its complex eigenvalues lie in the open left half-plane.
The complex spectrum matters: the generator of a plane rotation has eigenvalues `±i` and no
real eigenvalues, yet its exponential does not decay.

For the system `x' = A x`, the solution operator `exp (t • A)` tends to zero as `t → +∞` exactly
when `A` is Hurwitz. We apply the spectral criterion in a complex Banach algebra to the
complexification of `A`, which preserves the matrix exponential and the Euclidean operator norm.
This also covers matrices with nontrivial Jordan blocks.

## Main results

* `Matrix.isHurwitz_iff_isPositivelyStable_neg`: `A` is Hurwitz iff `-A` is positively stable.
* `Matrix.isHurwitz_iff_tendsto_exp`: `A` is Hurwitz iff `exp (t • A)` tends to zero.

## References

* E. D. Sontag, *Mathematical Control Theory*, second edition, Proposition C.5.1(1), p. 491.
-/

public section

open Filter Topology NormedSpace

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real square matrix is *Hurwitz* if every complex eigenvalue has negative real part. -/
def IsHurwitz (A : Matrix n n ℝ) : Prop :=
  ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), μ.re < 0

/-- The spectral condition for a real matrix to be Hurwitz. -/
theorem isHurwitz_iff {A : Matrix n n ℝ} :
    A.IsHurwitz ↔ ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), μ.re < 0 :=
  Iff.rfl

/-- A real matrix is Hurwitz precisely when its negative is positively stable. -/
theorem isHurwitz_iff_isPositivelyStable_neg {A : Matrix n n ℝ} :
    A.IsHurwitz ↔ (-A).IsPositivelyStable := by
  rw [isHurwitz_iff, isPositivelyStable_iff, Matrix.map_neg _ (map_neg _), ← spectrum.neg_eq]
  simp [Set.mem_neg]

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
