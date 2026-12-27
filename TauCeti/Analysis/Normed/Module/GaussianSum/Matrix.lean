/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Normed.Module.GaussianSum.LawNorm

/-!
# Matrices acting on Gaussian sums

A rectangular scalar matrix transforms a finite family of vectors by taking the linear
combinations specified by its rows. Every moment of the resulting Gaussian sum is at most
the Euclidean operator norm of the matrix times the original moment. The scalars may be real,
with real Gaussian coefficients, or complex, with circular Gaussian coefficients. In both
cases the coefficients are normalized to have second absolute moment one.

The estimate applies the covariance comparison
`MeasureTheory.Measure.IsStandardGaussianLaw.mul_lawNorm_le_mul_lawNorm_of_forall_dual`
to the scalar evaluations of the original family. It therefore includes exponents below one,
where a triangle-inequality argument would not apply.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 14–16.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace Matrix

/-- A rectangular matrix acts on the vectors of a Gaussian sum with norm at most its Euclidean
operator norm, for every moment exponent, including exponents below one and the essential
supremum. At exponent zero both sides vanish by convention. Empty index types and incomplete
normed spaces are allowed. -/
theorem lawNorm_sum_smul_le_eNorm_mul_lawNorm {𝕜 ι κ E : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] [Fintype ι] [Fintype κ] [DecidableEq κ] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {g : Measure 𝕜} (A : Matrix ι κ 𝕜) (hg : IsStandardGaussianLaw g)
    (p : ℝ≥0∞) (x : κ → E) :
    lawNorm g p (fun i ↦ ∑ j, A i j • x j) ≤ ‖A‖ₑ * lawNorm g p x := by
  rw [← one_mul (lawNorm g p _), ← ENNReal.coe_one, eNorm_eq_nnNorm]
  refine hg.mul_lawNorm_le_mul_lawNorm_of_forall_dual p _ _ fun f ↦ ?_
  simpa only [NNReal.coe_one, one_mul, _root_.map_sum, map_smul, smul_eq_mul, coe_nnNorm,
    funext (A.mulVec_apply_eq_sum (fun j ↦ f (x j)))] using
    A.l2_opNorm_mulVec (fun j ↦ f (x j))

end Matrix
