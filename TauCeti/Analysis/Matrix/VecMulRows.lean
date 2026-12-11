/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Rowwise right multiplication by a matrix

A family `Y : n → d → 𝕜` of row vectors, multiplied row by row on the right by a matrix
`M : Matrix d e 𝕜`, gives the family `i ↦ Y i ᵥ* M`. Over a complete nontrivially normed field
this is a continuous linear map `Matrix.vecMulRowsCLM M`, so a function whose rows are multiplied
by `M` can be differentiated by composing with it.

## Main definitions

* `Matrix.vecMulRowsCLM`: the continuous linear map `Y ↦ (i ↦ Y i ᵥ* M)`.
-/

public section

noncomputable section

namespace Matrix

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {n d e : Type*} [Fintype d]

/-- Right multiplication `Y ↦ (i ↦ Y i ᵥ* M)` of every row of a family of row vectors by a
matrix `M`, as a continuous linear map. -/
def vecMulRowsCLM (M : Matrix d e 𝕜) : (n → d → 𝕜) →L[𝕜] (n → e → 𝕜) :=
  ContinuousLinearMap.piMap fun _ ↦ LinearMap.toContinuousLinearMap M.vecMulLinear

/-- `Matrix.vecMulRowsCLM M` sends `Y` to `i ↦ Y i ᵥ* M`. -/
@[simp]
theorem vecMulRowsCLM_apply (M : Matrix d e 𝕜) (Y : n → d → 𝕜) :
    vecMulRowsCLM M Y = fun i ↦ Y i ᵥ* M := by
  funext i
  rw [vecMulRowsCLM, ContinuousLinearMap.coe_piMap', Pi.map_apply,
    LinearMap.coe_toContinuousLinearMap', vecMulLinear_apply]

end Matrix
