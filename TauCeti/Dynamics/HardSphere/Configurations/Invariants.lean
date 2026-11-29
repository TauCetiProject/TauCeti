/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations.Velocity
public import TauCeti.Dynamics.HardSphere.Scattering.Matching
import TauCeti.Dynamics.HardSphere.Scattering.Reflection

/-!
# Momentum and kinetic energy of a finite collision matching

A collision matching is given by an involutive partner function `e` on the particle labels,
whose fixed points are the unpaired particles, together with normals such that the two members of
every nonfixed pair give the same scattering map, for instance opposite normals. The two members
of a pair then receive the two components of one pair collision `scatter`.

Every pair collision preserves the sum of its two velocities, so the matching preserves total
momentum. If every paired normal is zero or a unit vector, every pair collision also preserves the
sum of its two squared speeds, so the matching preserves the sum of all squared speeds. Hence it
preserves kinetic energy and every velocity cutoff `∑ i, ‖v i‖ ^ 2 ≤ R ^ 2`. In both proofs the
difference between the scattered and the original summands cancels along each pair and vanishes
at fixed points.

## References

* I. Gallagher, L. Saint-Raymond and B. Texier, *From Newton to Boltzmann: Hard Spheres and
  Short-range Potentials*, §2.1.3.
-/

public section

open Function

namespace TauCeti.HardSphere

variable {α E : Type*} [Fintype α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A collision matching, given by an involutive partner function whose nonfixed pairs carry
normals with a common scattering map, preserves total momentum. -/
theorem totalMomentum_matchingVelocityScatter (e : α → α) (he : Involutive e) (ν v : α → E)
    (hν : ∀ i, e i ≠ i → scatter (ν (e i)) = scatter (ν i)) :
    totalMomentum (matchingVelocityScatter e ν v) = totalMomentum v := by
  rw [totalMomentum_def, totalMomentum_def, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_ninvolution e (fun i ↦ ?_) (fun i h hi ↦ h ?_) (fun _ ↦ Finset.mem_univ _) he
  · rw [sub_add_sub_comm, sub_eq_zero]
    exact (congrArg (fun p : E × E ↦ p.1 + p.2)
      (matchingVelocityScatter_pair e ν v (he i) (hν i))).trans (scatter_add _ _)
  · rw [matchingVelocityScatter_apply_of_fixed e ν v hi, sub_self]

/-- A collision matching, given by an involutive partner function whose nonfixed pairs carry
normals with a common scattering map, each zero or a unit vector, preserves the sum of the
squared speeds. -/
theorem sum_norm_sq_matchingVelocityScatter (e : α → α) (he : Involutive e) (ν v : α → E)
    (hν : ∀ i, e i ≠ i → scatter (ν (e i)) = scatter (ν i))
    (hunit : ∀ i, e i ≠ i → ν i = 0 ∨ ‖ν i‖ = 1) :
    ∑ i, ‖matchingVelocityScatter e ν v i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_ninvolution e (fun i ↦ ?_) (fun i h hi ↦ h ?_) (fun _ ↦ Finset.mem_univ _) he
  · by_cases hfix : e i = i
    · rw [hfix, matchingVelocityScatter_apply_of_fixed e ν v hfix]
      ring
    rw [sub_add_sub_comm, sub_eq_zero]
    refine (congrArg (fun p : E × E ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)
      (matchingVelocityScatter_pair e ν v (he i) (hν i))).trans ?_
    rcases hunit i hfix with h | h
    · rw [scatter_eq_self_of_inner_sub_eq_zero (ν i) _ (by simp [h])]
    · exact scatter_norm_sq_add (ν i) h _
  · rw [matchingVelocityScatter_apply_of_fixed e ν v hi, sub_self]

/-- A collision matching, given by an involutive partner function whose nonfixed pairs carry
normals with a common scattering map, each zero or a unit vector, preserves kinetic energy. -/
theorem kineticEnergy_matchingVelocityScatter (e : α → α) (he : Involutive e) (ν v : α → E)
    (hν : ∀ i, e i ≠ i → scatter (ν (e i)) = scatter (ν i))
    (hunit : ∀ i, e i ≠ i → ν i = 0 ∨ ‖ν i‖ = 1) :
    kineticEnergy (matchingVelocityScatter e ν v) = kineticEnergy v := by
  rw [kineticEnergy_def, kineticEnergy_def, sum_norm_sq_matchingVelocityScatter e he ν v hν hunit]

end TauCeti.HardSphere
