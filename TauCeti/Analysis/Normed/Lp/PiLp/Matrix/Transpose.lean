/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.Holder
public import TauCeti.Analysis.Normed.Lp.PiLp.Matrix.CLM

/-!
# The transpose of a matrix as a dual operator

For Hölder conjugate exponents, `PiLp.dualEquiv` identifies a finite scalar `Lᵖ` product with the
continuous dual of the product at the conjugate exponent. Under these identifications the dual
operator of a matrix `A` acting from `PiLp p` to `PiLp q` is the transpose `Aᵀ` acting between the
conjugate exponents, from `PiLp q'` to `PiLp p'` (`PiLp.dualEquiv_comp_matrixCLM`). This turns
statements about dual operators into statements about transposed matrices.
-/

public section

open scoped ENNReal Matrix

namespace PiLp

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] {p q p' q' : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
  [p'.HolderConjugate p] [q'.HolderConjugate q]

/-- The dual operator of a matrix is its transpose: pulling back along `A` the functional
represented by `y` gives the functional represented by `Aᵀ y`. -/
theorem dualEquiv_comp_matrixCLM (y : PiLp q' fun _ : m ↦ 𝕜) (A : Matrix m n 𝕜) :
    dualEquiv 𝕜 m q' q y ∘L TauCeti.matrixCLM p q A =
      dualEquiv 𝕜 n p' p (TauCeti.matrixCLM q' p' Aᵀ y) := by
  ext x
  simpa only [ContinuousLinearMap.comp_apply, dualEquiv_apply, TauCeti.ofLp_matrixCLM,
    Matrix.mulVec_transpose, dotProduct] using Matrix.dotProduct_mulVec y.ofLp A x.ofLp

end PiLp
