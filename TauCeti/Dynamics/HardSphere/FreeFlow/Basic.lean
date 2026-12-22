/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import TauCeti.Dynamics.HardSphere.PositionSpace

/-!
# Hard-sphere free flow

Free transport adds the covered time-scaled velocity to each position and leaves the velocities
fixed. This is the free motion in Gallagher, Saint-Raymond and Texier, *From Newton to Boltzmann*,
Chapter 4, and Bodineau, Gallagher, Saint-Raymond and Simonella, *Statistical dynamics of a hard
sphere gas: fluctuating Boltzmann equation and large deviations*, §1.1.

Since `freeFlow_apply` leaves the velocity field unchanged, `simp only [freeFlow_apply]`
proves conservation of any observable of that field, including `totalMomentum` and `kineticEnergy`
from `TauCeti.Dynamics.HardSphere.Configurations.Velocity`.
-/

public section

open MeasureTheory Function

namespace TauCeti.HardSphere

open FlatPositionSpace

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X]

/-- Free transport on the full labelled phase space. -/
def freeFlow (d : ℕ) (X : Type*) [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X]
    [BorelSpace X] [FlatPositionSpace d X] (N : ℕ) : Flow ℝ (Fin N → X × EuclideanSpace ℝ (Fin d))
    where
  toFun t Z i := ((Z i).1 + cover (t • (Z i).2), (Z i).2)
  cont' := by
    have hcover := (lipschitzWith_cover (d := d) (X := X)).continuous
    apply continuous_pi
    intro i
    exact (by fun_prop :
      Continuous fun p : ℝ × (Fin N → X × EuclideanSpace ℝ (Fin d)) ↦
        ((p.2 i).1 + cover (p.1 • (p.2 i).2), (p.2 i).2))
  map_add' s t Z := by
    funext i
    simp only [add_smul, map_add, add_assoc, add_comm (cover (s • (Z i).2))]
  map_zero' Z := by
    funext i
    simp only [zero_smul, map_zero, add_zero]

/-- Free flow moves each position by its covered displacement and retains its velocity. -/
@[simp]
theorem freeFlow_apply (t : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    freeFlow d X N t Z i = ((Z i).1 + cover (t • (Z i).2), (Z i).2) := (rfl)

/-- The free flow keeps every velocity. -/
theorem freeFlow_snd (t : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    (freeFlow d X N t Z i).2 = (Z i).2 := by
  rw [freeFlow_apply]

/-- Free flow commutes with relabelling. -/
theorem freeFlow_comp (t : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d))
    (e : Equiv.Perm (Fin N)) :
    freeFlow d X N t (Z ∘ e) = freeFlow d X N t Z ∘ e := by
  funext i
  simp only [freeFlow_apply, Function.comp_apply]

/-- Translate the positions of all particles by the same displacement. -/
def translatePositions {Y V : Type*} [Add Y] (a : Y) (Z : Fin N → Y × V) :
    Fin N → Y × V := fun i ↦ ((Z i).1 + a, (Z i).2)

/-- Common translation adds the same displacement at each label. -/
@[simp]
theorem translatePositions_apply {Y V : Type*} [Add Y] (a : Y) (Z : Fin N → Y × V)
    (i : Fin N) : translatePositions a Z i = ((Z i).1 + a, (Z i).2) := (rfl)

/-- Add the same boost to every velocity, keeping positions fixed. -/
def boostVelocities {Y V : Type*} [Add V] (c : V) (Z : Fin N → Y × V) :
    Fin N → Y × V := fun i ↦ ((Z i).1, (Z i).2 + c)

/-- A common boost adds the same velocity at each label. -/
@[simp]
theorem boostVelocities_apply {Y V : Type*} [Add V] (c : V) (Z : Fin N → Y × V)
    (i : Fin N) : boostVelocities c Z i = ((Z i).1, (Z i).2 + c) := (rfl)

/-- A common translation of the positions is continuous. -/
@[fun_prop]
theorem continuous_translatePositions {Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V]
    [Add Y] [ContinuousAdd Y] (a : Y) :
    Continuous (translatePositions a : (Fin N → Y × V) → Fin N → Y × V) :=
  continuous_pi fun i ↦ ((continuous_apply i).fst.add continuous_const).prodMk
    (continuous_apply i).snd

/-- A common boost of the velocities is continuous. -/
@[fun_prop]
theorem continuous_boostVelocities {Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V]
    [Add V] [ContinuousAdd V] (c : V) :
    Continuous (boostVelocities c : (Fin N → Y × V) → Fin N → Y × V) :=
  continuous_pi fun i ↦ (continuous_apply i).fst.prodMk
    ((continuous_apply i).snd.add continuous_const)

/-- Free transport commutes with common position translations. -/
theorem freeFlow_translatePositions (t : ℝ) (a : X) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    freeFlow d X N t (translatePositions a Z) = translatePositions a (freeFlow d X N t Z) := by
  funext i
  simp only [freeFlow_apply, translatePositions]
  rw [add_right_comm]

/-- A Galilean boost adds its covered free displacement to the original free motion. -/
theorem freeFlow_boostVelocities (t : ℝ) (c : EuclideanSpace ℝ (Fin d))
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    freeFlow d X N t (boostVelocities c Z) =
      translatePositions (cover (t • c)) (boostVelocities c (freeFlow d X N t Z)) := by
  funext i
  simp only [freeFlow_apply, translatePositions, boostVelocities, smul_add, map_add, add_assoc]

end TauCeti.HardSphere
