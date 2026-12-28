/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Analysis.Matrix.PosDef

/-!
# Measurability of the positive definite cone in the space of self-adjoint matrices

Over `ℝ` or `ℂ` the positive definite matrices form an open, hence measurable, set in the space of
self-adjoint matrices, and so do the matrices `U` with `0 < U < 1`.

## Main results

* `Matrix.measurableSet_setOf_posDef_selfAdjoint`: the positive definite cone is measurable.
* `Matrix.measurableSet_setOf_posDef_and_one_sub_selfAdjoint`: the set `0 < U < 1` is measurable.
-/

public section

open scoped ComplexOrder

namespace Matrix

variable {𝕜 ι : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Finite ι]

/-- The cone of positive definite matrices is a measurable set of self-adjoint matrices. -/
theorem measurableSet_setOf_posDef_selfAdjoint :
    MeasurableSet {A : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) | (A : Matrix ι ι 𝕜).PosDef} :=
  have h : IsOpen {A : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) | (A : Matrix ι ι 𝕜).PosDef} :=
    isOpen_setOfPred_posDef_selfAdjoint
  h.measurableSet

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

end Matrix
