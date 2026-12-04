/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations.Velocity
public import TauCeti.Dynamics.HardSphere.FreeFlow.Basic

/-!
# Collision invariants of free transport

The free flow `S_t(X, V) = (X + π(t V), V)` (`TauCeti.HardSphere.freeFlow`) moves positions and
keeps every velocity, so it preserves the total momentum `P(V) = Σ_i v_i`
(`TauCeti.HardSphere.totalMomentum`) and the kinetic energy `H(V) = ½ Σ_i |v_i|²`
(`TauCeti.HardSphere.kineticEnergy`).
-/

public section

namespace TauCeti.HardSphere

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureTheory.MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X]

/-- The free flow keeps every velocity. -/
theorem freeFlow_snd (t : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    (freeFlow d X N t Z i).2 = (Z i).2 := by
  rw [freeFlow_apply]

/-- **The free flow preserves total momentum.** -/
theorem totalMomentum_freeFlow (t : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    totalMomentum (fun i ↦ (freeFlow d X N t Z i).2) = totalMomentum fun i ↦ (Z i).2 := by
  simp only [freeFlow_snd]

/-- **The free flow preserves kinetic energy.** -/
theorem kineticEnergy_freeFlow (t : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    kineticEnergy (fun i ↦ (freeFlow d X N t Z i).2) = kineticEnergy fun i ↦ (Z i).2 := by
  simp only [freeFlow_snd]

end TauCeti.HardSphere
