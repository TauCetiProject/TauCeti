/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations.Velocity
public import TauCeti.Dynamics.HardSphere.FreeFlow.Basic
public import TauCeti.Dynamics.HardSphere.Scattering.Matching
import TauCeti.Dynamics.HardSphere.Scattering.Reflection

/-!
# Momentum and kinetic energy of hard-sphere configurations

The free transport `freeFlow` leaves velocities unchanged, so `totalMomentum_freeFlow` and
`kineticEnergy_freeFlow` show that it preserves both velocity invariants.

A collision matching is given by an involutive partner function `e` on the particle labels,
whose fixed points are the unpaired particles, together with normals such that the two members of
every nonfixed pair give the same scattering map, for instance opposite normals. The two members
of a pair then receive the two components of one pair collision `scatter`.

Every pair collision preserves the sum of its two velocities, so the matching preserves total
momentum. If every paired normal is zero or a unit vector, every pair collision also preserves the
sum of its two squared speeds, so the matching preserves the sum of all squared speeds. Hence it
preserves kinetic energy and every velocity cutoff `∑ i, ‖v i‖ ^ 2 ≤ R ^ 2`. Both laws are
instances of `sum_comp_matchingVelocityScatter`: the matching preserves `∑ i, φ (v i)` whenever
every pair collision preserves the pair sum of `φ`, because the difference between the scattered
and the original summands cancels along each pair and vanishes at fixed points.

## References

* I. Gallagher, L. Saint-Raymond and B. Texier, *From Newton to Boltzmann: Hard Spheres and
  Short-range Potentials*, §2.1.3.
-/

public section

open Function

namespace TauCeti.HardSphere

section FreeFlow

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
  [MeasureTheory.MeasureSpace X] [BorelSpace X] [FlatPositionSpace d X]

/-- At every time `t`, `freeFlow` preserves the total momentum of the configuration `Z`. -/
theorem totalMomentum_freeFlow (t : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    totalMomentum (fun i ↦ (freeFlow d X N t Z i).2) = totalMomentum (fun i ↦ (Z i).2) := by
  simp only [freeFlow_apply]

/-- At every time `t`, `freeFlow` preserves the kinetic energy of the configuration `Z`. -/
theorem kineticEnergy_freeFlow (t : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    kineticEnergy (fun i ↦ (freeFlow d X N t Z i).2) = kineticEnergy (fun i ↦ (Z i).2) := by
  simp only [freeFlow_apply]

end FreeFlow

variable {α E : Type*} [Fintype α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Let `e` be an involutive partner function whose nonfixed pairs carry normals with a common
scattering map. If a quantity `φ` of a single velocity has its pair sum preserved by the collision
of every nonfixed pair, then the collision matching preserves the sum of `φ` over all labels. -/
theorem sum_comp_matchingVelocityScatter {M : Type*} [AddCommGroup M] (φ : E → M) (e : α → α)
    (he : Involutive e) (ν v : α → E) (hν : ∀ i, e i ≠ i → scatter (ν (e i)) = scatter (ν i))
    (hφ : ∀ i, e i ≠ i → φ (scatter (ν i) (v i, v (e i))).1 + φ (scatter (ν i) (v i, v (e i))).2 =
      φ (v i) + φ (v (e i))) :
    ∑ i, φ (matchingVelocityScatter e ν v i) = ∑ i, φ (v i) := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_ninvolution e (fun i ↦ ?_) (fun i h hi ↦ h ?_) (fun _ ↦ Finset.mem_univ _) he
  · by_cases hfix : e i = i
    · rw [hfix, matchingVelocityScatter_apply_of_fixed e ν v hfix, sub_self, add_zero]
    rw [sub_add_sub_comm, sub_eq_zero, ← hφ i hfix,
      ← matchingVelocityScatter_pair e ν v (he i) (hν i)]
  · rw [matchingVelocityScatter_apply_of_fixed e ν v hi, sub_self]

/-- A collision matching, given by an involutive partner function whose nonfixed pairs carry
normals with a common scattering map, preserves total momentum. -/
theorem totalMomentum_matchingVelocityScatter (e : α → α) (he : Involutive e) (ν v : α → E)
    (hν : ∀ i, e i ≠ i → scatter (ν (e i)) = scatter (ν i)) :
    totalMomentum (matchingVelocityScatter e ν v) = totalMomentum v := by
  rw [totalMomentum_def, totalMomentum_def]
  exact sum_comp_matchingVelocityScatter (fun x ↦ x) e he ν v hν fun i _ ↦ scatter_add _ _

/-- A collision matching, given by an involutive partner function whose nonfixed pairs carry
normals with a common scattering map, each zero or a unit vector, preserves the sum of the
squared speeds. -/
theorem sum_norm_sq_matchingVelocityScatter (e : α → α) (he : Involutive e) (ν v : α → E)
    (hν : ∀ i, e i ≠ i → scatter (ν (e i)) = scatter (ν i))
    (hunit : ∀ i, e i ≠ i → ν i = 0 ∨ ‖ν i‖ = 1) :
    ∑ i, ‖matchingVelocityScatter e ν v i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  refine sum_comp_matchingVelocityScatter (‖·‖ ^ 2) e he ν v hν fun i hi ↦ ?_
  rcases hunit i hi with h | h
  · rw [h, scatter_zero, LinearMap.id_apply]
  · exact scatter_norm_sq_add (ν i) h _

/-- A collision matching, given by an involutive partner function whose nonfixed pairs carry
normals with a common scattering map, each zero or a unit vector, preserves kinetic energy. -/
theorem kineticEnergy_matchingVelocityScatter (e : α → α) (he : Involutive e) (ν v : α → E)
    (hν : ∀ i, e i ≠ i → scatter (ν (e i)) = scatter (ν i))
    (hunit : ∀ i, e i ≠ i → ν i = 0 ∨ ‖ν i‖ = 1) :
    kineticEnergy (matchingVelocityScatter e ν v) = kineticEnergy v := by
  rw [kineticEnergy_def, kineticEnergy_def, sum_norm_sq_matchingVelocityScatter e he ν v hν hunit]

end TauCeti.HardSphere
