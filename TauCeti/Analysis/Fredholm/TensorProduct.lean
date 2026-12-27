/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.LinearAlgebra.TensorProduct.FiniteRange

/-!
# Tensoring a Fredholm operator with a finite-dimensional space

For a continuous linear map `T : E →L[𝕜] F` between inner product spaces and a finite-dimensional
inner product space `X`, the operator `1 ⊗ T : X ⊗ E →L[𝕜] X ⊗ F` (Mathlib's
`ContinuousLinearMap.lTensor`) is Fredholm whenever `T` is
(`ContinuousLinearMap.IsFredholm.lTensor`). A continuous quasi-inverse `S` of `T` gives the
continuous quasi-inverse `1 ⊗ S` of `1 ⊗ T`, since tensoring with the finite-dimensional `X` keeps
the errors `S T - 1` and `T S - 1` of finite rank (`LinearMap.IsQuasiInverse.lTensor`). No
completeness of `E` or `F` is needed.

When `X` carries a finite-dimensional representation of a group and `T` is equivariant, `1 ⊗ T`
is the twist of `T` by that representation; its equivariant index is computed in
`TauCeti.RepresentationTheory.Continuous.EquivariantIndex.TensorProduct`.
-/

public section

open scoped TensorProduct

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (X : Type*) [NormedAddCommGroup X]
  [InnerProductSpace 𝕜 X] [FiniteDimensional 𝕜 X]

/-- **Tensoring a Fredholm operator with a finite-dimensional space.** If `T` is Fredholm, so is
`1 ⊗ T : X ⊗ E →L[𝕜] X ⊗ F` for every finite-dimensional inner product space `X`. -/
theorem IsFredholm.lTensor {T : E →L[𝕜] F} (hT : T.IsFredholm) : (T.lTensor X).IsFredholm := by
  obtain ⟨S, hS⟩ := hT.exists_isQuasiInverse
  refine IsFredholm.of_isQuasiInverse (v := S.lTensor X) ?_
  rw [toLinearMap_lTensor, toLinearMap_lTensor]
  exact hS.lTensor X

end ContinuousLinearMap
