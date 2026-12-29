/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.PosDef

/-!
# Measurability of the positive definite cone and of the inverse square root

Over `ℝ` or `ℂ` the positive definite matrices form an open, hence measurable, set in the space of
self-adjoint matrices, and so do the matrices `U` with `0 < U < 1`. The inverse `(CFC.sqrt S)⁻¹` of
the square root is measurable in `S` on all matrices; it is `0` when `S` is not positive definite.

## Main results

* `Matrix.measurableSet_setOf_posDef_selfAdjoint`: the positive definite cone is measurable.
* `Matrix.measurableSet_setOf_posDef_and_one_sub_selfAdjoint`: the set `0 < U < 1` is measurable.
* `Matrix.measurable_inv_sqrt`: the inverse square root is measurable.
-/

public section

open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {𝕜 ι : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Finite ι]

/-- The cone of positive definite matrices is a measurable set of self-adjoint matrices. -/
theorem measurableSet_setOf_posDef_selfAdjoint :
    MeasurableSet {A : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) | (A : Matrix ι ι 𝕜).PosDef} :=
  -- The self-adjoint subgroup and its real submodule have the same carrier and topology.
  (isOpen_setOfPred_posDef_selfAdjoint :
    IsOpen {A : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) | (A : Matrix ι ι 𝕜).PosDef}).measurableSet

/-- The self-adjoint matrices `U` with `0 < U < 1` form a measurable set. -/
theorem measurableSet_setOf_posDef_and_one_sub_selfAdjoint [DecidableEq ι] :
    MeasurableSet {U : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) |
      (U : Matrix ι ι 𝕜).PosDef ∧ (1 - U : Matrix ι ι 𝕜).PosDef} := by
  let e : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) := ⟨1, isHermitian_one⟩
  have hsub : Measurable fun U : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) ↦ e - U :=
    (continuous_const.sub continuous_id).measurable
  have h := measurableSet_setOf_posDef_selfAdjoint.preimage hsub
  simp only [Set.preimage_ofPred_eq, Submodule.coe_sub, e] at h
  exact measurableSet_setOf_posDef_selfAdjoint.inter h

open scoped Matrix.Norms.L2Operator in
/-- The inverse square root of a matrix is measurable. -/
@[fun_prop]
theorem measurable_inv_sqrt {n : Type*} [Fintype n] [DecidableEq n] :
    Measurable fun S : Matrix n n 𝕜 ↦ (CFC.sqrt S)⁻¹ :=
  let := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
  CFC.measurable_sqrt.inv

end Matrix
