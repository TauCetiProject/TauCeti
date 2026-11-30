/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.Algebra.DualNumber.Basic
import TauCeti.RingTheory.Ideal.Pure

/-!
# Flatness of the dual-number augmentation

`DualNumber.not_flat_augmentation` applies
`RingHom.flat_iff_forall_exists_eq_mul_of_surjective` to the augmentation. Its kernel has
square zero by `TrivSqZeroExt.kerIdeal_sq`, but contains `ε ≠ 0`. See the Stacks Project,
Tag `04PS`.
-/

public section

open TrivSqZeroExt
open scoped DualNumber

namespace DualNumber

/-- Over a nonzero commutative ring, the dual-number augmentation is not flat. -/
theorem not_flat_augmentation (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ (fstHom R R R).toRingHom.Flat := by
  intro hflat
  have hsurj : Function.Surjective (fstHom R R R).toRingHom := fun r ↦
    ⟨inl r, by simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, fstHom_apply, fst_inl]⟩
  have heps : (ε : R[ε]) ∈ kerIdeal R R := by
    rw [kerIdeal_eq_span_eps]
    exact Ideal.subset_span (Set.mem_singleton ε)
  have heps_zero : (fstHom R R R).toRingHom ε = 0 := by
    simpa only [kerIdeal, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using heps
  obtain ⟨y, hy, heq⟩ :=
    (RingHom.flat_iff_forall_exists_eq_mul_of_surjective _ hsurj).mp hflat ε heps_zero
  have hy_mem : y ∈ kerIdeal R R := by
    simpa only [kerIdeal, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hy
  have hprod : ε * y ∈ kerIdeal R R ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul heps hy_mem
  rw [kerIdeal_sq, Ideal.mem_bot] at hprod
  exact eps_ne_zero (heq.trans hprod)
end DualNumber
