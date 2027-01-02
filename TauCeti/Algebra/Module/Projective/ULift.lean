/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Ring.ULift

/-!
# Lifting a projective module and its ring

The canonical semilinear equivalence moves a module and its ring to a common universe.
-/

public section

universe u v

variable (A : Type u) [Ring A] (M : Type v) [AddCommGroup M] [Module A M]

/-- The semilinear equivalence lifting both the ring and the module. -/
def LinearEquiv.uliftRing :
    let σ : A ≃+* ULift.{v} A := ULift.ringEquiv.symm
    letI := RingHomInvPair.of_ringEquiv σ
    letI := RingHomInvPair.of_ringEquiv_symm σ
    M ≃ₛₗ[(σ : A →+* ULift.{v} A)] ULift.{u} M :=
  let σ : A ≃+* ULift.{v} A := ULift.ringEquiv.symm
  letI := RingHomInvPair.of_ringEquiv σ
  letI := RingHomInvPair.of_ringEquiv_symm σ
  { Equiv.ulift.symm with
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

/-- Projectivity is preserved when lifting both universes. -/
theorem Module.Projective.uliftRing [Module.Projective A M] :
    Module.Projective (ULift.{v} A) (ULift.{u} M) := by
  let σ : A ≃+* ULift.{v} A := ULift.ringEquiv.symm
  have := RingHomInvPair.of_ringEquiv σ
  have := RingHomInvPair.of_ringEquiv_symm σ
  exact .of_equiv (LinearEquiv.uliftRing A M)
