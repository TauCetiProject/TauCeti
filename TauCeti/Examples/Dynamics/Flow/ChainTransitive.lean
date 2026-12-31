/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Analysis.Complex.ClosedAnnulus
public import TauCeti.Dynamics.Flow.ChainTransitive
public import TauCeti.Dynamics.Flow.ConstantVelocity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Dynamics.Flow.OmegaLimit

/-!
# Checks: internally chain transitive sets

Two examples delimit the notion of an internally chain transitive set.

* For `rotation`, the flow `z ↦ eⁱᵗ z` on `ℂ`, the closed annulus `1 ≤ ‖z‖ ≤ 2`
  (`Complex.closedAnnulus 1 2`) is internally chain transitive but is not a single orbit: chains
  drift from one circle to another in small radial jumps. So chain transitivity alone does not
  characterize periodic orbits, although every periodic orbit has it.
* For the translation flow `x ↦ x + t` on `ℝ`, the whole line is connected and invariant but is not
  internally chain transitive: chains whose errors are smaller than their times only move to the
  right.
-/

public section

open Set
open scoped omegaLimit

namespace TauCeti.Examples.FlowChainTransitive

/-! ### The annulus under rotation -/

/-- The rotation flow `z ↦ eⁱᵗ z` on `ℂ`. -/
noncomputable def rotation : Flow ℝ ℂ where
  toFun t z := Circle.exp t * z
  cont' := by fun_prop
  map_add' s t z := by simp [Circle.exp_add, mul_assoc]
  map_zero' z := by simp

@[simp]
theorem rotation_apply (t : ℝ) (z : ℂ) : rotation t z = Circle.exp t * z :=
  (rfl)

/-- The closed annulus `1 ≤ ‖z‖ ≤ 2` is internally chain transitive for the rotation flow. -/
theorem isInternallyChainTransitive_closedAnnulus :
    IsInternallyChainTransitive rotation (Complex.closedAnnulus 1 2) := by
  have h : IsPreconnected (Complex.closedAnnulus 1 2) := by
    convert isPreconnected_setOf_le_norm_sub_le
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (0 : ℂ) 1 2 using 1
    ext z
    simp
  exact h.isInternallyChainTransitive fun _ _ ↦
    Flow.mem_omegaLimit_self_of_apply_eq_self Real.two_pi_pos (by simp)

/-- The closed annulus `1 ≤ ‖z‖ ≤ 2` is not a single orbit of the rotation flow. -/
theorem closedAnnulus_ne_orbit (z : ℂ) :
    Complex.closedAnnulus 1 2 ≠ Flow.orbit rotation z := by
  intro h
  have key {w : ℂ} (hw : w ∈ Complex.closedAnnulus 1 2) : ‖w‖ = ‖z‖ := by
    obtain ⟨t, rfl⟩ := rotation.mem_orbit_iff.1 (h ▸ hw)
    simp
  have h₁ := key (w := 1) (by simp)
  have h₂ := key (w := 2) (by simp)
  norm_num [← h₁] at h₂

/-! ### The line under translation -/

/-- The whole line is not internally chain transitive for the translation flow `x ↦ x + t`. -/
theorem not_isInternallyChainTransitive_translation :
    ¬IsInternallyChainTransitive (constantVelocityFlow (1 : ℝ)) (univ : Set ℝ) := by
  rw [isInternallyChainTransitive_iff]
  intro H
  -- A chain from `0` with errors less than `1` and times at least `1` stays in `[0, ∞)`, so it does
  -- not reach `-1`.
  have key : (0 : ℝ) ≤ -1 := by
    refine (H 0 trivial (-1) trivial _ (Metric.dist_mem_uniformity one_pos) 1).of_forall_step
      (p := (0 ≤ ·)) le_rfl fun c _ d _ t ht h hc ↦ ?_
    rw [constantVelocityFlow_apply, smul_eq_mul, mul_one, mem_ofPred_eq, Real.dist_eq, abs_lt] at h
    linarith
  norm_num at key

end TauCeti.Examples.FlowChainTransitive
