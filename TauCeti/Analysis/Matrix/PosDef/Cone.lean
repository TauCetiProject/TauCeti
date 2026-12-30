/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# The positive definite cone and its open intervals

In the real space of self-adjoint matrices, `posCone` is open and closed under addition.
The interval `coneInterval X` consists of decompositions of `X` into two positive definite
summands, parametrized by the first summand.
-/

public section

open scoped ComplexOrder

namespace TauCeti.SelfAdjointMatrix

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*}
  (X : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜))

/-- The open cone of positive definite self-adjoint matrices. -/
def posCone (𝕜 : Type*) [RCLike 𝕜] (ι : Type*) :
    Set (selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)) :=
  {X | (X : Matrix ι ι 𝕜).PosDef}

/-- Write the cone as a set of matrices satisfying the positive definiteness predicate. -/
theorem posCone_def : posCone 𝕜 ι =
    {X : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) |
      (X : Matrix ι ι 𝕜).PosDef} := (rfl)

/-- Membership in the cone is positive definiteness of the underlying matrix. -/
@[simp] theorem mem_posCone : X ∈ posCone 𝕜 ι ↔ (X : Matrix ι ι 𝕜).PosDef :=
  Iff.rfl

/-- The positive definite cone is open in the self-adjoint subspace. -/
theorem isOpen_posCone [Finite ι] : IsOpen (posCone 𝕜 ι) :=
  Matrix.isOpen_setOfPred_posDef_selfAdjoint_submodule

/-- The positive definite cone is measurable when open sets of scalars are measurable. -/
theorem measurableSet_posCone [Finite ι] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜] :
    MeasurableSet (posCone 𝕜 ι) :=
  isOpen_posCone.measurableSet

/-- The positive definite cone is closed under addition. -/
theorem add_mem_posCone {X Y : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)}
    (hX : X ∈ posCone 𝕜 ι) (hY : Y ∈ posCone 𝕜 ι) : X + Y ∈ posCone 𝕜 ι :=
  (mem_posCone _).mpr (((mem_posCone X).mp hX).add ((mem_posCone Y).mp hY))

/-- The open matrix interval `0 < Y < X`. -/
def coneInterval := {Y | Y ∈ posCone 𝕜 ι ∧ X - Y ∈ posCone 𝕜 ι}

/-- Both summands in a decomposition of `X` through the interval are positive definite. -/
@[simp] theorem mem_coneInterval {Y : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)} :
    Y ∈ coneInterval X ↔ Y ∈ posCone 𝕜 ι ∧ X - Y ∈ posCone 𝕜 ι := Iff.rfl

/-- Express the interval as the domain of integration for convolution of zero extensions. -/
theorem coneInterval_eq_inter :
    coneInterval X = posCone 𝕜 ι ∩ (fun Y ↦ X - Y) ⁻¹' posCone 𝕜 ι := (rfl)

/-- The matrix interval is open as the intersection of two open cones related by reflection. -/
theorem isOpen_coneInterval [Finite ι] : IsOpen (coneInterval X) := by
  rw [coneInterval_eq_inter]
  exact isOpen_posCone.inter (isOpen_posCone.preimage (continuous_const.sub continuous_id))

/-- The matrix interval is measurable when open sets of scalars are measurable. -/
theorem measurableSet_coneInterval [Finite ι] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜] :
    MeasurableSet (coneInterval X) :=
  (isOpen_coneInterval X).measurableSet

/-- Outside the cone there is no decomposition into two positive definite summands. -/
@[simp] theorem coneInterval_eq_empty {X : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)}
    (hX : X ∉ posCone 𝕜 ι) : coneInterval X = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun Y hY ↦ hX ?_
  rw [mem_coneInterval] at hY
  simpa only [sub_add_cancel] using add_mem_posCone hY.2 hY.1

end TauCeti.SelfAdjointMatrix
