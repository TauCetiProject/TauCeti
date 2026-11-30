/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.DualNumber.Basic
import TauCeti.RingTheory.Ideal.Pure

/-!
# Flatness of the dual-number augmentation

Over a nonzero commutative ring, `DualNumber.not_flat_augmentation` applies
`AlgHom.flat_iff_forall_exists_eq_mul_of_surjective`: flatness would force `ε` to equal its
product with another kernel element, which vanishes by `TrivSqZeroExt.kerIdeal_sq`.
See the Stacks Project, Tag `04PS`.
-/

public section

open TrivSqZeroExt
open scoped DualNumber

namespace DualNumber

attribute [local instance] TrivSqZeroExt.algebraBase in
/-- Over a nonzero commutative ring, the base ring is not flat as a module over the dual numbers
via the augmentation. -/
theorem not_flat_augmentation (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ Module.Flat R[ε] R := fun hflat ↦ by
  rw [← RingHom.flat_algebraMap_iff, algebraMap_eq_fstHom] at hflat
  have hε : fstHom R R R ε = 0 := by rw [fstHom_apply, fst_eps]
  obtain ⟨y, hy, heq⟩ :=
    (AlgHom.flat_iff_forall_exists_eq_mul_of_surjective (fstHom R R R) fst_surjective).mp
      hflat ε hε
  have hεmem : (ε : R[ε]) ∈ kerIdeal R R := by
    simpa only [kerIdeal, RingHom.mem_ker, AlgHom.coe_toRingHom] using hε
  have hymem : y ∈ kerIdeal R R := by
    simpa only [kerIdeal, RingHom.mem_ker, AlgHom.coe_toRingHom] using hy
  have hmul : ε * y ∈ kerIdeal R R ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hεmem hymem
  rw [kerIdeal_sq] at hmul
  exact eps_ne_zero (heq.trans (Ideal.mem_bot.mp hmul))

end DualNumber
