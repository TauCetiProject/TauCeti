/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.PosDef.Measurable
import TauCeti.Analysis.Matrix.PosDef

/-!
# The positive definite cone and its open intervals

In the real space of self-adjoint matrices, `posCone` is open and closed under addition.
The interval `coneInterval X` consists of decompositions of `X` into two positive definite
summands, parametrized by the first summand.
-/

public section

open scoped ComplexOrder

namespace TauCeti.SelfAdjointMatrix

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
  (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))

/-- The open cone of positive definite self-adjoint matrices. -/
def posCone (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) :
    Set (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :=
  {X | (X : Matrix (Fin m) (Fin m) 𝕜).PosDef}

/-- Write the cone as a set of matrices satisfying the positive definiteness predicate. -/
theorem posCone_def : posCone 𝕜 m =
    {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) |
      (X : Matrix (Fin m) (Fin m) 𝕜).PosDef} := (rfl)

/-- Membership in the cone is positive definiteness of the underlying matrix. -/
@[simp] theorem mem_posCone : X ∈ posCone 𝕜 m ↔ (X : Matrix (Fin m) (Fin m) 𝕜).PosDef :=
  Iff.rfl

/-- The positive definite cone is open in the self-adjoint subspace. -/
theorem isOpen_posCone : IsOpen (posCone 𝕜 m) :=
  Matrix.isOpen_setOfPred_posDef_selfAdjoint_submodule

/-- The positive definite cone is measurable for the Borel structure. -/
theorem measurableSet_posCone [MeasurableSpace 𝕜] [BorelSpace 𝕜] :
    MeasurableSet (posCone 𝕜 m) :=
  Matrix.measurableSet_setOf_posDef_selfAdjoint

/-- The positive definite cone is closed under addition. -/
theorem add_mem_posCone {X Y : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hX : X ∈ posCone 𝕜 m) (hY : Y ∈ posCone 𝕜 m) : X + Y ∈ posCone 𝕜 m :=
  (mem_posCone _).mpr (((mem_posCone X).mp hX).add ((mem_posCone Y).mp hY))

/-- The open matrix interval `0 < Y < X`. -/
def coneInterval := {Y | Y ∈ posCone 𝕜 m ∧ X - Y ∈ posCone 𝕜 m}

/-- Both summands in a decomposition of `X` through the interval are positive definite. -/
@[simp] theorem mem_coneInterval {Y : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)} :
    Y ∈ coneInterval X ↔ Y ∈ posCone 𝕜 m ∧ X - Y ∈ posCone 𝕜 m := Iff.rfl

/-- Express the interval as the domain of integration for convolution of zero extensions. -/
theorem coneInterval_eq_inter :
    coneInterval X = posCone 𝕜 m ∩ (fun Y ↦ X - Y) ⁻¹' posCone 𝕜 m := (rfl)

/-- The matrix interval is open as the intersection of two open cones related by reflection. -/
theorem isOpen_coneInterval : IsOpen (coneInterval X) := by
  rw [coneInterval_eq_inter]
  exact isOpen_posCone.inter (isOpen_posCone.preimage (continuous_const.sub continuous_id))

/-- The matrix interval is Borel measurable. -/
theorem measurableSet_coneInterval [MeasurableSpace 𝕜] [BorelSpace 𝕜] :
    MeasurableSet (coneInterval X) :=
  (isOpen_coneInterval X).measurableSet

/-- Outside the cone there is no decomposition into two positive definite summands. -/
theorem coneInterval_eq_empty {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hX : X ∉ posCone 𝕜 m) : coneInterval X = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun Y hY ↦ hX ?_
  rw [mem_coneInterval] at hY
  simpa only [sub_add_cancel] using add_mem_posCone hY.2 hY.1

end TauCeti.SelfAdjointMatrix
