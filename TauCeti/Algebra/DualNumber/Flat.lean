/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.DualNumber.Basic
import Mathlib.RingTheory.Ideal.Pure

/-!
# Flatness of the dual-number augmentation

Over a nonzero commutative ring, `DualNumber.not_flat_augmentation` shows that the
augmentation module is not flat: `Ideal.isIdempotentElem_of_pure` would make the nonzero
square-zero kernel idempotent. See the Stacks Project, Tag `04PS`.
-/

public section

open TrivSqZeroExt
open scoped DualNumber

namespace DualNumber

attribute [local instance] TrivSqZeroExt.algebraBase in
/-- Over a nonzero commutative ring, the base ring is not flat as a module over the dual numbers
via the augmentation. -/
theorem not_flat_augmentation (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ Module.Flat R[ε] R := fun _ ↦ by
  have hmap : algebraMap R[ε] R = (fstHom R R R : R[ε] →+* R) :=
    RingHom.algebraMap_toAlgebra _
  have hsurj : Function.Surjective (Algebra.linearMap R[ε] R) := by
    intro r
    obtain ⟨x, hx⟩ := fst_surjective (R := R) (M := R) r
    exact ⟨x, by simpa only [Algebra.linearMap_apply, hmap, AlgHom.coe_toRingHom,
      fstHom_apply] using hx⟩
  have hker : LinearMap.ker (Algebra.linearMap R[ε] R) = kerIdeal R R := by
    ext x
    simp only [LinearMap.mem_ker, Algebra.linearMap_apply, hmap, kerIdeal, RingHom.mem_ker,
      AlgHom.coe_toRingHom]
  have e : (R[ε] ⧸ kerIdeal R R) ≃ₗ[R[ε]] R := by
    rw [← hker]
    exact (Algebra.linearMap R[ε] R).quotKerEquivOfSurjective hsurj
  have : (kerIdeal R R).Pure := Module.Flat.of_linearEquiv e
  have hsq : kerIdeal R R ^ 2 = kerIdeal R R := by
    rw [pow_two]
    exact (kerIdeal R R).isIdempotentElem_of_pure.eq
  rw [kerIdeal_sq] at hsq
  have hε : (ε : R[ε]) ∈ kerIdeal R R := by
    simp only [kerIdeal, RingHom.mem_ker, fstHom_apply, fst_eps]
  rw [← hsq] at hε
  exact eps_ne_zero (Ideal.mem_bot.mp hε)

end DualNumber
