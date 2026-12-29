/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Path
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The unit circle as a loop of the plane, and its radial contraction

The unit circle `t ↦ e^{2π i t}` of the complex plane, parametrized with period one
(`TauCeti.unitCircle`), is a smooth loop at `1` (`TauCeti.unitCircleLoop`). The radial homotopy
`(s, t) ↦ s e^{2π i t}` (`TauCeti.unitCircleRadialHomotopy`) is a free homotopy of loops from the
constant loop at the origin to it: the disc it sweeps out is the unit disc, with its centre at
`s = 0`. These are the circle and the homotopy through which the cap of the image of a smooth map
of the plane is computed.

## Main definitions

* `TauCeti.unitCircle`: the unit circle `t ↦ e^{2π i t}`, of period one.
* `TauCeti.unitCircleLoop`: the unit circle as a loop of `ℂ` at `1`.
* `TauCeti.puncturedUnitCircleLoop`: the unit circle as a loop at `1` of the punctured plane
  `ℂ ∖ {0}`.
* `TauCeti.unitCircleRadialHomotopy`: the radial homotopy `(s, t) ↦ s e^{2π i t}`, a free homotopy
  of loops from the constant loop at `0` to the unit circle.
-/

public section

noncomputable section

open Real
open scoped ContDiff

namespace TauCeti

/-- The unit circle `t ↦ e^{2π i t}` of the complex plane, parametrized with period one. -/
def unitCircle (t : ℝ) : ℂ :=
  circleMap 0 1 (2 * π * t)

theorem unitCircle_def (t : ℝ) : unitCircle t = circleMap 0 1 (2 * π * t) :=
  (rfl)

/-- The unit circle is smooth. -/
theorem contDiff_unitCircle {n : WithTop ℕ∞} : ContDiff ℝ n unitCircle :=
  (contDiff_circleMap 0 1).comp (contDiff_const.mul contDiff_id)

/-- The unit circle is continuous. -/
@[continuity, fun_prop]
theorem continuous_unitCircle : Continuous unitCircle :=
  (contDiff_unitCircle (n := 0)).continuous

/-- The unit circle has period one. -/
theorem periodic_unitCircle : Function.Periodic unitCircle 1 := fun t ↦ by
  simp only [unitCircle_def, mul_add, mul_one]
  exact periodic_circleMap 0 1 _

/-- The unit circle starts at `1`. -/
@[simp]
theorem unitCircle_zero : unitCircle 0 = 1 := by
  simp [unitCircle_def, circleMap_zero]

/-- The unit circle has modulus one. -/
@[simp]
theorem norm_unitCircle (t : ℝ) : ‖unitCircle t‖ = 1 := by
  simp [unitCircle_def, norm_circleMap_zero]

/-- The unit circle `t ↦ e^{2π i t}` as a loop of `ℂ` at `1`. -/
def unitCircleLoop : Path (1 : ℂ) 1 where
  toFun t := unitCircle t
  continuous_toFun := continuous_unitCircle.comp continuous_subtypeVal
  source' := unitCircle_zero
  target' := by simpa using periodic_unitCircle 0

/-- The unit circle loop at `t` is the unit circle at `t`. -/
@[simp]
theorem unitCircleLoop_apply (t : unitInterval) : unitCircleLoop t = unitCircle t :=
  (rfl)

/-- The unit circle `t ↦ e^{2π i t}`, the loop `TauCeti.unitCircleLoop` of `ℂ`, as a loop at `1`
in the punctured plane. -/
def puncturedUnitCircleLoop : Path (⟨1, one_ne_zero⟩ : ({0}ᶜ : Set ℂ)) ⟨1, one_ne_zero⟩ where
  toFun t := ⟨unitCircleLoop t, norm_ne_zero_iff.1 (by simp)⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext unitCircleLoop.source
  target' := Subtype.ext unitCircleLoop.target

/-- The loop `TauCeti.puncturedUnitCircleLoop` runs along `TauCeti.unitCircleLoop`. -/
@[simp]
theorem coe_puncturedUnitCircleLoop_apply (t : unitInterval) :
    (puncturedUnitCircleLoop t : ℂ) = unitCircleLoop t :=
  (rfl)

/-- The radial homotopy `(s, t) ↦ s e^{2π i t}` of the plane: a free homotopy of loops from the
constant loop at the origin to the unit circle. -/
def unitCircleRadialHomotopy :
    ContinuousMap.HomotopyWith (Path.refl (0 : ℂ)).toContinuousMap
      unitCircleLoop.toContinuousMap fun g => g 0 = g 1 where
  toFun q := (q.1 : ℝ) • unitCircle q.2
  continuous_toFun := by fun_prop
  map_zero_left t := by simp
  map_one_left t := by simp
  prop' s := by
    simpa using congrArg ((s : ℝ) • ·) (periodic_unitCircle 0).symm

/-- The radial homotopy at `(s, t)` is `s e^{2π i t}`. -/
@[simp]
theorem unitCircleRadialHomotopy_apply (q : unitInterval × unitInterval) :
    unitCircleRadialHomotopy q = (q.1 : ℝ) • unitCircle q.2 :=
  (rfl)

end TauCeti
