/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.FreeFlow.Basic
public import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Euclidean free flow as a flow of a Lipschitz vector field

Grouping positions and velocities into two vectors identifies the Euclidean free motion with
the flow of the vector field `(X, V) ↦ (V, 0)`.
-/

public section

namespace TauCeti.HardSphere

open FlatPositionSpace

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
    (LipschitzWith.prod_snd (α := W) (β := W)).prodMk
      (LipschitzWith.const (0 : W) : LipschitzWith 0 (fun _ : W × W ↦ (0 : W)))

/-- In Euclidean space each position advances by its time-scaled velocity. -/
@[simp high]
theorem freeFlow_euclidean_apply {d N : ℕ} (t : ℝ)
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    freeFlow d (EuclideanSpace ℝ (Fin d)) N t Z i = ((Z i).1 + t • (Z i).2, (Z i).2) := by
  rw [freeFlow_apply, cover_euclidean]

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
