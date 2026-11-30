/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Scattering

/-!
# Scattering along a partner function

Given a partner function `e` on the particle labels and a normal `ν i` at every label, the
velocity of particle `i` is replaced by the first component of `scatter (ν i)` applied to the
velocities of `i` and of its partner `e i`. A fixed point `e i = i` keeps its velocity, whatever
its normal.

These local updates assemble into disjoint pair collisions when `e` is involutive and the two
normals of every nonfixed pair give the same scattering map, for instance when they are opposite
as contact normals are: the two members of such a pair then receive the two components of one
application of `scatter`. If moreover every paired normal is zero or a unit vector, the update is
an involution of the velocity vector.
-/

public section

open Function

namespace TauCeti.HardSphere

variable {α β E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Replace the velocity at each label `i` by the first component of `scatter (ν i)` applied to
the velocities of `i` and its partner `e i`. -/
noncomputable def matchingVelocityScatter (e : α → α) (ν : α → E) (v : α → E) : α → E :=
  fun i ↦ (scatter (ν i) (v i, v (e i))).1

/-- The updated velocity at `i` is the first component of `scatter (ν i)` applied to the
velocities of `i` and `e i`. -/
theorem matchingVelocityScatter_apply (e : α → α) (ν v : α → E) (i : α) :
    matchingVelocityScatter e ν v i = (scatter (ν i) (v i, v (e i))).1 := (rfl)

/-- A fixed point of the partner function keeps its velocity. -/
@[simp]
theorem matchingVelocityScatter_apply_of_fixed (e : α → α) (ν v : α → E) {i : α}
    (hi : e i = i) : matchingVelocityScatter e ν v i = v i := by
  rw [matchingVelocityScatter_apply, hi, scatter_diag]

/-- If `e (e i) = i` and, when `i` is not fixed, the normals at `i` and `e i` give the same
scattering map (for instance, when they are opposite), then the updated velocities of `i` and
`e i` are the two components of `scatter (ν i)` applied to their velocities. At a fixed point
both components are the unchanged velocity. -/
theorem matchingVelocityScatter_pair (e : α → α) (ν v : α → E) {i : α} (he : e (e i) = i)
    (hν : e i ≠ i → scatter (ν (e i)) = scatter (ν i)) :
    (matchingVelocityScatter e ν v i, matchingVelocityScatter e ν v (e i)) =
      scatter (ν i) (v i, v (e i)) := by
  by_cases hi : e i = i
  · rw [hi, matchingVelocityScatter_apply_of_fixed e ν v hi, scatter_diag]
  rw [matchingVelocityScatter_apply, matchingVelocityScatter_apply, hν hi, he]
  have hs := congrArg Prod.fst (scatter_swap (ν i) (v i, v (e i)))
  simp only [Prod.swap_prod_mk, Prod.fst_swap] at hs
  rw [hs]

/-- Reversing every velocity commutes with the update. -/
theorem matchingVelocityScatter_neg (e : α → α) (ν v : α → E) :
    matchingVelocityScatter e ν (-v) = -matchingVelocityScatter e ν v := by
  funext i
  simp [matchingVelocityScatter_apply, ← Prod.neg_mk]

/-- Adding a common boost to every velocity commutes with the update. -/
theorem matchingVelocityScatter_add_const (e : α → α) (ν v : α → E) (c : E) :
    matchingVelocityScatter e ν (fun i ↦ v i + c) =
      fun i ↦ matchingVelocityScatter e ν v i + c := by
  funext i
  simpa only [matchingVelocityScatter_apply, Prod.mk_add_mk, Prod.fst_add] using
    congrArg Prod.fst (scatter_add_diag (ν i) (v i, v (e i)) c)

/-- Relabelling the particles by `σ` conjugates the partner function and transports the
normals and velocities. -/
theorem matchingVelocityScatter_comp_equiv (e : α → α) (ν v : α → E) (σ : β ≃ α) :
    matchingVelocityScatter (σ.symm ∘ e ∘ σ) (ν ∘ σ) (v ∘ σ) =
      matchingVelocityScatter e ν v ∘ σ := by
  funext i
  simp [matchingVelocityScatter_apply]

/-- For an involutive partner function whose nonfixed pairs carry normals with a common
scattering map, each zero or a unit vector, the update is an involution of the velocity
vector. -/
theorem matchingVelocityScatter_involutive (e : α → α) (he : Involutive e) (ν : α → E)
    (hν : ∀ i, e i ≠ i → scatter (ν (e i)) = scatter (ν i))
    (hunit : ∀ i, e i ≠ i → ν i = 0 ∨ ‖ν i‖ = 1) :
    Involutive (matchingVelocityScatter e ν) := by
  intro v
  funext i
  by_cases hi : e i = i
  · rw [matchingVelocityScatter_apply_of_fixed e ν _ hi, matchingVelocityScatter_apply_of_fixed]
    exact hi
  rw [matchingVelocityScatter_apply, matchingVelocityScatter_pair e ν v (he i) (hν i)]
  rcases hunit i hi with h | h
  · rw [h, scatter_zero, LinearMap.id_apply, LinearMap.id_apply]
  · rw [scatter_scatter (ν i) h]

end TauCeti.HardSphere
