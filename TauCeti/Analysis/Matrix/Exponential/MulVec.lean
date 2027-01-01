/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Topology.Algebra.Module.Matrix
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Matrix exponentials acting on coordinate vectors

The exponential of the continuous linear map on a finite product agrees with
the action of the matrix exponential. This lets variation of constants for
bounded operators be used with matrix formulas for the flow.
-/

open NormedSpace

namespace Matrix

/-- Taking the exponential commutes with the action of a matrix on the coordinate space. -/
public theorem mulVecCLM_exp {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) : (exp A).mulVecCLM = exp A.mulVecCLM := by
  apply ContinuousLinearMap.coe_injective
  apply LinearMap.toMatrix'.injective
  simpa only [LinearMap.toMatrix_eq_toMatrix', toLinearMap_mulVecCLM, toMatrix'_mulVecLin]
    using (ContinuousLinearMap.toMatrix_exp (Pi.basisFun 𝕜 n) A.mulVecCLM).symm

end Matrix
