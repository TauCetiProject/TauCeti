/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations
public import TauCeti.Dynamics.HardSphere.FreeFlow.Basic
public import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Euclidean free flow as a flow of a Lipschitz vector field

Grouping positions and velocities into two vectors identifies the Euclidean free motion with
the flow of the vector field `(X, V) ↦ (V, 0)`. The relative position of two spheres moves uniformly
with their relative velocity, which describes the strict separation of two spheres.
-/

public section

namespace TauCeti.HardSphere

open _root_.HardSphere FlatPositionSpace

/-- The vector field advancing positions at their current velocities and fixing velocities. -/
def freeVectorField {W : Type*} [Zero W] (z : W × W) : W × W := (z.2, 0)

/-- The vector field reads the velocity as the position derivative. -/
@[simp]
theorem freeVectorField_apply {W : Type*} [Zero W] (z : W × W) :
    freeVectorField z = (z.2, 0) := (rfl)

/-- The free-motion vector field is 1-Lipschitz for the maximum product metric. -/
theorem lipschitzWith_freeVectorField {W : Type*} [PseudoMetricSpace W] [Zero W] :
    LipschitzWith 1 (freeVectorField : W × W → W × W) := by
  unfold freeVectorField
  simpa only [max_eq_left zero_le_one] using
    (LipschitzWith.prod_snd (X := W) (Y := W)).prodMk
      (LipschitzWith.const (0 : W) : LipschitzWith 0 (fun _ : W × W ↦ (0 : W)))

/-- In Euclidean space each position advances by its time-scaled velocity. -/
@[simp high]
theorem freeFlow_euclidean_apply {d N : ℕ} (t : ℝ)
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    freeFlow d (EuclideanSpace ℝ (Fin d)) N t Z i = ((Z i).1 + t • (Z i).2, (Z i).2) := by
  rw [freeFlow_apply, cover_euclidean]

/-- The relative position of two spheres in the Euclidean free motion is a uniform motion with their
relative velocity. -/
theorem freeFlow_euclidean_fst_sub {d N : ℕ} (t : ℝ)
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    (freeFlow d (EuclideanSpace ℝ (Fin d)) N t Z i).1 -
      (freeFlow d (EuclideanSpace ℝ (Fin d)) N t Z j).1 =
        (Z i).1 - (Z j).1 + t • ((Z i).2 - (Z j).2) := by
  simp only [freeFlow_euclidean_apply]
  module

/-- The Euclidean free motion of two spheres is strictly separated at time `t` if and only if their
relative position is longer than the diameter at this time. -/
theorem freeFlow_mem_openHardCoreSet_two_iff {d : ℕ} {ε : ℝ} (t : ℝ)
    {Z : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} :
    freeFlow d (EuclideanSpace ℝ (Fin d)) 2 t Z ∈ openHardCoreSet ε 2 ↔
      ε < ‖(Z 0).1 - (Z 1).1 + t • ((Z 0).2 - (Z 1).2)‖ := by
  rw [mem_openHardCoreSet_two_iff, freeFlow_euclidean_fst_sub]

/-- On grouped Euclidean phase space, the free flow is the flow of `(X, V) ↦ (V, 0)`. -/
theorem freeFlow_euclidean_eq_flowOfLipschitz {d N : ℕ} (t : ℝ)
    (Z : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) (i : Fin N) :
    freeFlow d (EuclideanSpace ℝ (Fin d)) N t (fun j ↦ (Z.1 j, Z.2 j)) i =
      ((flowOfLipschitz freeVectorField lipschitzWith_freeVectorField t Z).1 i,
        (flowOfLipschitz freeVectorField lipschitzWith_freeVectorField t Z).2 i) := by
  have he := flowOfLipschitz_apply_eq_add_smul lipschitzWith_freeVectorField
    (x := Z) (c := freeVectorField Z) (t := t) (fun s _ ↦ by simp)
  rw [he, freeFlow_euclidean_apply]
  simp

end TauCeti.HardSphere
