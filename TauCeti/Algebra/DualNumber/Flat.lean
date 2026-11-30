/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.DualNumber.Basic
import Mathlib.RingTheory.Ideal.Pure

/-!
# Flatness of the dual-number augmentation

`DualNumber.kerIdeal_eq_span_eps` identifies the augmentation kernel with the principal ideal
`(ε)`. Over a nonzero commutative ring, `DualNumber.not_flat_augmentation` shows that the
augmentation module is not flat: `Ideal.isIdempotentElem_of_pure` would make the nonzero
square-zero kernel idempotent. See the Stacks Project, Tag `04PS`.
-/

public section

open TrivSqZeroExt
open scoped DualNumber

namespace DualNumber

/-- The square-zero augmentation kernel `kerIdeal R R` is the principal ideal `(ε)`. -/
theorem kerIdeal_eq_span_eps (R : Type*) [CommSemiring R] :
    kerIdeal R R = Ideal.span ({ε} : Set R[ε]) := by
  have hε : (ε : R[ε]) ∈ kerIdeal R R := RingHom.mem_ker.mpr fst_eps
  apply le_antisymm _ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hε))
  intro x hx
  have hxε : x = x.snd • (ε : R[ε]) := by
    rw [← inr_eq_smul_eps]
    exact (mem_kerIdeal_iff_inr R R x).mp hx
  rw [hxε, ← inl_mul_eq_smul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))

attribute [local instance] TrivSqZeroExt.algebraBase in
/-- Over a nonzero commutative ring, the base ring is not flat as a module over the dual numbers
via the augmentation. -/
theorem not_flat_augmentation (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ Module.Flat R[ε] R := fun _ ↦ by
  -- The algebra map of `TrivSqZeroExt.algebraBase` is the first-coordinate projection.
  have hsurj : Function.Surjective (Algebra.linearMap R[ε] R) := fst_surjective
  have e : (R[ε] ⧸ kerIdeal R R) ≃ₗ[R[ε]] R :=
    (Algebra.linearMap R[ε] R).quotKerEquivOfSurjective hsurj
  have : (kerIdeal R R).Pure := Module.Flat.of_linearEquiv e
  have hsq : kerIdeal R R ^ 2 = kerIdeal R R := by
    rw [pow_two]
    exact (kerIdeal R R).isIdempotentElem_of_pure.eq
  rw [kerIdeal_sq] at hsq
  have hε : (ε : R[ε]) ∈ kerIdeal R R := RingHom.mem_ker.mpr fst_eps
  rw [← hsq] at hε
  exact eps_ne_zero (Ideal.mem_bot.mp hε)

end DualNumber
