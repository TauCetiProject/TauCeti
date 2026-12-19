/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.ComplexCovariance
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrices acting on circular Gaussian sums

A rectangular complex matrix transforms a finite family of vectors by taking the linear
combinations specified by its rows. The moment norm of the resulting circular Gaussian sum
is at most the Euclidean operator norm of the matrix times the original moment norm.
This holds for every finite exponent, including positive exponents below one, in arbitrary
complex normed spaces.

The scalar square-sum estimate `Matrix.sum_norm_sq_mulVec_le` supplies the covariance
domination required by `TauCeti.eLpNorm_complexGaussianSum_le_of_weakTwo_le`.
The circular coefficients are normalized to have second absolute moment one.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 14–16.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace Matrix

/-- A rectangular complex matrix acts on a circular Gaussian sum with bound given by its
Euclidean operator norm, for every finite moment exponent. At exponent zero both sides
vanish. Empty index types and incomplete complex normed spaces are allowed. -/
theorem eLpNorm_complexGaussianSum_le {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : Matrix ι κ ℂ) (x : κ → E) {p : ℝ≥0∞} (hptop : p ≠ ∞) :
    eLpNorm (fun z : ι → ℂ ↦ ∑ i, z i • ∑ j, A i j • x j) p
        (Measure.pi fun _ ↦ TauCeti.Probability.properComplexGaussianScalar) ≤
      ENNReal.ofReal ‖A‖ * eLpNorm (fun z : κ → ℂ ↦ ∑ j, z j • x j) p
        (Measure.pi fun _ ↦ TauCeti.Probability.properComplexGaussianScalar) := by
  classical
  have hcov (f : StrongDual ℂ E) :
      ∑ i, ‖f (∑ j, A i j • x j)‖ ^ 2 ≤
        ∑ j, ‖f ((‖A‖ : ℂ) • x j)‖ ^ 2 := by
    simpa only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg A), mul_pow,
      Finset.mul_sum] using A.sum_norm_sq_mulVec_le (fun j ↦ f (x j))
  have h := TauCeti.eLpNorm_complexGaussianSum_le_of_weakTwo_le
    (fun i ↦ ∑ j, A i j • x j) (fun j ↦ (‖A‖ : ℂ) • x j) hcov hptop
  have hsum : (fun z : κ → ℂ ↦ ∑ j, z j • (‖A‖ : ℂ) • x j) =
      (‖A‖ : ℂ) • (fun z : κ → ℂ ↦ ∑ j, z j • x j) := by
    ext z
    simp only [Pi.smul_apply, Finset.smul_sum, smul_comm (z _) (‖A‖ : ℂ)]
  rw [hsum, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg A)] at h
  exact h

end Matrix
