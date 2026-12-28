/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Measurability of the inverse square root of a matrix

The inverse `(CFC.sqrt S)⁻¹` of the square root of a real or complex square matrix `S` is a
measurable function of `S` on all matrices. It vanishes when `S` is not positive definite, since the
square root of a matrix that is not positive semidefinite is `0`.

## Main result

* `Matrix.measurable_inv_sqrt`: the inverse square root is measurable.
-/

public section

open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {𝕜 ι : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.L2Operator in
/-- The inverse square root of a matrix is measurable. -/
@[fun_prop]
theorem measurable_inv_sqrt : Measurable fun S : Matrix ι ι 𝕜 ↦ (CFC.sqrt S)⁻¹ :=
  let := Matrix.l2OpNormedAlgebraReal (n := ι) (𝕜 := 𝕜)
  CFC.measurable_sqrt.inv

end Matrix
