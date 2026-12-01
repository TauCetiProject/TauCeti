/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.Monoid
import Mathlib.Analysis.Normed.Group.Continuity

/-!
# Total momentum and kinetic energy of finitely many velocities

The total momentum of a velocity vector is the sum of its velocities, and its kinetic energy is
half the sum of the squared speeds. Both are invariant under relabelling the particles and are
continuous in the product topology; reversing every velocity reverses the momentum and keeps the
energy.

## References

* I. Gallagher, L. Saint-Raymond and B. Texier, *From Newton to Boltzmann: Hard Spheres and
  Short-range Potentials*, §2.1.3.
-/

public section

open scoped BigOperators

namespace TauCeti.HardSphere

variable {α β E : Type*} [Fintype α]

/-- The total momentum is the sum of the velocities of the particles. -/
def totalMomentum [AddCommMonoid E] (v : α → E) : E := ∑ i, v i

/-- Compute total momentum by summing the velocities. -/
theorem totalMomentum_def [AddCommMonoid E] (v : α → E) :
    totalMomentum v = ∑ i, v i := (rfl)

/-- The kinetic energy is half the sum of the squared speeds. -/
noncomputable def kineticEnergy [Norm E] (v : α → E) : ℝ :=
  (1 / 2) * ∑ i, ‖v i‖ ^ 2

/-- Compute kinetic energy from the squared speeds. -/
theorem kineticEnergy_def [Norm E] (v : α → E) :
    kineticEnergy v = (1 / 2) * ∑ i, ‖v i‖ ^ 2 := (rfl)

/-- Reversing every velocity reverses total momentum. -/
@[simp]
theorem totalMomentum_neg [AddCommGroup E] (v : α → E) :
    totalMomentum (-v) = -totalMomentum v := by
  simp [totalMomentum_def, Finset.sum_neg_distrib]

/-- Reversing every velocity preserves kinetic energy. -/
@[simp]
theorem kineticEnergy_neg [SeminormedAddGroup E] (v : α → E) :
    kineticEnergy (-v) = kineticEnergy v := by
  simp [kineticEnergy_def]

/-- Relabelling the particles preserves total momentum. -/
@[simp]
theorem totalMomentum_comp_equiv [Fintype β] [AddCommMonoid E] (e : α ≃ β) (v : β → E) :
    totalMomentum (v ∘ e) = totalMomentum v := by
  rw [totalMomentum_def, totalMomentum_def]
  exact Equiv.sum_comp e v

/-- Relabelling the particles preserves kinetic energy. -/
@[simp]
theorem kineticEnergy_comp_equiv [Fintype β] [Norm E] (e : α ≃ β) (v : β → E) :
    kineticEnergy (v ∘ e) = kineticEnergy v := by
  rw [kineticEnergy_def, kineticEnergy_def]
  exact congrArg ((1 / 2 : ℝ) * ·) (Equiv.sum_comp e (fun i ↦ ‖v i‖ ^ 2))

/-- Total momentum is continuous in the product topology. -/
theorem continuous_totalMomentum [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] :
    Continuous (totalMomentum : (α → E) → E) :=
  (continuous_finsetSum _ fun i _ ↦ continuous_apply i).congr fun v ↦ (totalMomentum_def v).symm

/-- Kinetic energy is continuous in the product topology. -/
theorem continuous_kineticEnergy [SeminormedAddGroup E] :
    Continuous (kineticEnergy : (α → E) → ℝ) :=
  (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
    (continuous_norm.comp (continuous_apply i)).pow 2)).congr fun v ↦ (kineticEnergy_def v).symm

end TauCeti.HardSphere
