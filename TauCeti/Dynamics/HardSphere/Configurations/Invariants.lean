/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Scattering.Reflection
import Mathlib.Algebra.Module.Torsion.Free

/-!
# Momentum and kinetic energy of a finite collision matching

Pair collisions preserve total momentum, and they preserve kinetic energy when the collision
normal is zero or a unit vector. For a finite matching, every nonfixed orbit of the partner
permutation consists of two particles, and fixed points represent unpaired particles, whose
normals play no role. Counting every pair twice compares the global invariants without choosing
an orientation of the pairs.

## References

* I. Gallagher, L. Saint-Raymond and B. Texier, *From Newton to Boltzmann: Hard Spheres and
  Short-range Potentials*, §2.1.3.
-/

public section

open Function
open scoped BigOperators

namespace TauCeti.HardSphere

variable {α E : Type*}

section Sums

variable [Fintype α]

/-- The total momentum is the sum of the velocities of the particles. -/
def totalMomentum [AddCommMonoid E] (v : α → E) : E := ∑ i, v i

/-- Compute total momentum by summing the velocities. -/
theorem totalMomentum_def [AddCommMonoid E] (v : α → E) :
    totalMomentum v = ∑ i, v i := (rfl)

/-- The kinetic energy is half the sum of the squared speeds. -/
noncomputable def kineticEnergy [SeminormedAddCommGroup E] (v : α → E) : ℝ :=
  (1 / 2) * ∑ i, ‖v i‖ ^ 2

/-- Compute kinetic energy from the squared speeds. -/
theorem kineticEnergy_def [SeminormedAddCommGroup E] (v : α → E) :
    kineticEnergy v = (1 / 2) * ∑ i, ‖v i‖ ^ 2 := (rfl)

/-- Reversing every velocity reverses total momentum. -/
@[simp]
theorem totalMomentum_neg [AddCommGroup E] (v : α → E) :
    totalMomentum (-v) = -totalMomentum v := by
  simp [totalMomentum, Finset.sum_neg_distrib]

/-- Reversing every velocity preserves kinetic energy. -/
@[simp]
theorem kineticEnergy_neg [SeminormedAddCommGroup E] (v : α → E) :
    kineticEnergy (-v) = kineticEnergy v := by
  simp [kineticEnergy]

/-- A permutation of particle labels preserves total momentum. -/
theorem totalMomentum_comp_perm [AddCommMonoid E] (e : Equiv.Perm α) (v : α → E) :
    totalMomentum (v ∘ e) = totalMomentum v :=
  Equiv.sum_comp e v

/-- A permutation of particle labels preserves kinetic energy. -/
theorem kineticEnergy_comp_perm [SeminormedAddCommGroup E] (e : Equiv.Perm α) (v : α → E) :
    kineticEnergy (v ∘ e) = kineticEnergy v := by
  unfold kineticEnergy
  exact congrArg ((1 / 2 : ℝ) * ·) (Equiv.sum_comp e (fun i ↦ ‖v i‖ ^ 2))

private theorem sum_eq_of_pair_add_eq {A : Type*} [AddCommMonoid A] [HasUniqueDiv A]
    (e : Equiv.Perm α) {v w : α → A}
    (h : ∀ i, w i + w (e i) = v i + v (e i)) : ∑ i, w i = ∑ i, v i := by
  have heq : ∑ i, (w i + w (e i)) = ∑ i, (v i + v (e i)) :=
    Finset.sum_congr rfl fun i _ ↦ h i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp e w, Equiv.sum_comp e v] at heq
  exact nsmul_right_injective (n := 2) (by decide)
    (by simpa only [two_nsmul] using heq)

end Sums

section Scatter

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Apply each equal-mass pair collision using the partner permutation and the local normals. -/
noncomputable def matchingVelocityScatter (e : Equiv.Perm α) (ν : α → E) (v : α → E) : α → E :=
  fun i ↦ (scatter (ν i) (v i, v (e i))).1

/-- The locally scattered velocity is the first component of the corresponding pair collision. -/
theorem matchingVelocityScatter_apply (e : Equiv.Perm α) (ν v : α → E) (i : α) :
    matchingVelocityScatter e ν v i = (scatter (ν i) (v i, v (e i))).1 := (rfl)

/-- A fixed point of the partner permutation keeps its velocity. -/
theorem matchingVelocityScatter_apply_of_fixed (e : Equiv.Perm α) (ν v : α → E) {i : α}
    (hi : e i = i) : matchingVelocityScatter e ν v i = v i := by
  rw [matchingVelocityScatter_apply, hi, scatter_diag]

/-- The two members of an involutive pair give the two components of the pair scattering map
`scatter`; at a fixed point both components are the unchanged velocity. -/
theorem matchingVelocityScatter_pair (e : Equiv.Perm α) (he : Involutive e)
    (ν v : α → E) (hν : ∀ i, e i ≠ i → ν (e i) = -ν i) (i : α) :
    (matchingVelocityScatter e ν v i, matchingVelocityScatter e ν v (e i)) =
      scatter (ν i) (v i, v (e i)) := by
  by_cases hi : e i = i
  · rw [hi, matchingVelocityScatter_apply_of_fixed e ν v hi, scatter_diag]
  simp only [matchingVelocityScatter_apply, hν i hi, scatter_neg, he i]
  have hs := congrArg Prod.fst (scatter_swap (ν i) (v i, v (e i)))
  simp only [Prod.swap_prod_mk, Prod.fst_swap] at hs
  rw [hs]

variable [Fintype α]

/-- A collision matching preserves total momentum. -/
theorem totalMomentum_matchingVelocityScatter (e : Equiv.Perm α) (he : Involutive e)
    (ν v : α → E) (hν : ∀ i, e i ≠ i → ν (e i) = -ν i) :
    totalMomentum (matchingVelocityScatter e ν v) = totalMomentum v := by
  let : HasUniqueDiv E := HasUniqueDiv.of_isTorsionFree ℝ E
  apply sum_eq_of_pair_add_eq e
  intro i
  exact (congrArg (fun p : E × E ↦ p.1 + p.2) (matchingVelocityScatter_pair e he ν v hν i)).trans
    (scatter_add (ν i) (v i, v (e i)))

/-- A collision matching preserves kinetic energy if every paired normal is zero or a unit
vector. -/
theorem kineticEnergy_matchingVelocityScatter (e : Equiv.Perm α) (he : Involutive e)
    (ν v : α → E) (hν : ∀ i, e i ≠ i → ν (e i) = -ν i)
    (hunit : ∀ i, e i ≠ i → ν i = 0 ∨ ‖ν i‖ = 1) :
    kineticEnergy (matchingVelocityScatter e ν v) = kineticEnergy v := by
  unfold kineticEnergy
  congr 1
  apply sum_eq_of_pair_add_eq e
  intro i
  have h :
      ‖(scatter (ν i) (v i, v (e i))).1‖ ^ 2 + ‖(scatter (ν i) (v i, v (e i))).2‖ ^ 2 =
        ‖v i‖ ^ 2 + ‖v (e i)‖ ^ 2 := by
    by_cases hfix : e i = i
    · rw [hfix, scatter_diag]
    rcases hunit i hfix with hi | hi
    · simp [hi, scatter_apply]
    · exact scatter_norm_sq_add (ν i) hi _
  exact (congrArg (fun p : E × E ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)
    (matchingVelocityScatter_pair e he ν v hν i)).trans h

/-- Scattering followed by velocity reversal negates total momentum. -/
theorem totalMomentum_neg_matchingVelocityScatter (e : Equiv.Perm α) (he : Involutive e)
    (ν v : α → E) (hν : ∀ i, e i ≠ i → ν (e i) = -ν i) :
    totalMomentum (-matchingVelocityScatter e ν v) = -totalMomentum v := by
  rw [totalMomentum_neg, totalMomentum_matchingVelocityScatter e he ν v hν]

/-- Scattering followed by velocity reversal preserves kinetic energy if every paired normal is
zero or a unit vector. -/
theorem kineticEnergy_neg_matchingVelocityScatter (e : Equiv.Perm α) (he : Involutive e)
    (ν v : α → E) (hν : ∀ i, e i ≠ i → ν (e i) = -ν i)
    (hunit : ∀ i, e i ≠ i → ν i = 0 ∨ ‖ν i‖ = 1) :
    kineticEnergy (-matchingVelocityScatter e ν v) = kineticEnergy v := by
  rw [kineticEnergy_neg, kineticEnergy_matchingVelocityScatter e he ν v hν hunit]

/-- The velocity truncation by the sum of squared speeds is invariant under a collision matching
whose paired normals are zero or unit vectors. -/
theorem matchingVelocityScatter_mem_velocityBall_iff (e : Equiv.Perm α) (he : Involutive e)
    (ν v : α → E) (hν : ∀ i, e i ≠ i → ν (e i) = -ν i)
    (hunit : ∀ i, e i ≠ i → ν i = 0 ∨ ‖ν i‖ = 1) (R : ℝ) :
    (∑ i, ‖matchingVelocityScatter e ν v i‖ ^ 2) ≤ R ^ 2 ↔ (∑ i, ‖v i‖ ^ 2) ≤ R ^ 2 := by
  have h := kineticEnergy_matchingVelocityScatter e he ν v hν hunit
  unfold kineticEnergy at h
  have hs := mul_left_cancel₀ (by norm_num : (1 / 2 : ℝ) ≠ 0) h
  rw [hs]

end Scatter

end TauCeti.HardSphere
