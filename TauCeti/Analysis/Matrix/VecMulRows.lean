/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Instances.Matrix

/-!
# Rowwise right multiplication by a matrix

A family `Y : n → d → R` of row vectors, multiplied row by row on the right by a matrix
`M : Matrix d e R`, gives the family `i ↦ Y i ᵥ* M`. Over a topological commutative semiring this
is a continuous linear map `Matrix.vecMulRowsCLM M`, so a function whose rows are multiplied by `M`
can be differentiated by composing with it.

## Main definitions

* `Matrix.vecMulRowsCLM`: the continuous linear map `Y ↦ (i ↦ Y i ᵥ* M)`.
-/

public section

noncomputable section

namespace Matrix

variable {R : Type*} [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R]
  {n d e : Type*} [Fintype d]

/-- Right multiplication `Y ↦ (i ↦ Y i ᵥ* M)` of every row of a family of row vectors by a
matrix `M`, as a continuous linear map. -/
def vecMulRowsCLM (M : Matrix d e R) : (n → d → R) →L[R] (n → e → R) :=
  ContinuousLinearMap.piMap fun _ ↦
    ⟨M.vecMulLinear, continuous_id.matrix_vecMul continuous_const⟩

/-- `Matrix.vecMulRowsCLM M` sends `Y` to `i ↦ Y i ᵥ* M`. -/
@[simp]
theorem vecMulRowsCLM_apply (M : Matrix d e R) (Y : n → d → R) :
    vecMulRowsCLM M Y = fun i ↦ Y i ᵥ* M := by
  funext i
  rw [vecMulRowsCLM, ContinuousLinearMap.coe_piMap', Pi.map_apply]
  exact vecMulLinear_apply M (Y i)

end Matrix
