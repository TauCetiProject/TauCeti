/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.AugmentationPoint.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.RingTheory.Ideal.Pure

/-!
# A nonflat dual-number test point

The augmentation section given by `AlgHom.specSplitEpi` for `TrivSqZeroExt.fstHom` on the
dual numbers is a first-order thickening by
`TauCeti.AlgebraicGeometry.IsFirstOrderThickening.SpecMap_fstHom`.
Over a nonzero commutative ring it is not flat (`DualNumber.not_flat_specSplitEpi_section_fstHom`),
by the flatness criterion for surjective algebra maps
`AlgHom.flat_iff_forall_exists_eq_mul_of_surjective`.
-/

public section

open AlgebraicGeometry

namespace DualNumber

/-- Over a nonzero commutative ring `R`, the dual-number augmentation section of
`AlgHom.specSplitEpi` is not flat: the nonzero element `ε` is annihilated by every
element of the augmentation kernel. -/
theorem not_flat_specSplitEpi_section_fstHom (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ Flat (TrivSqZeroExt.fstHom R R R).specSplitEpi.section_ := by
  rw [AlgHom.specSplitEpi_section, Flat.SpecMap_iff]
  intro h
  have hε : (ε : DualNumber R) ∈ TrivSqZeroExt.kerIdeal R R := DualNumber.fst_eps
  obtain ⟨y, hy, heq⟩ : ∃ y ∈ TrivSqZeroExt.kerIdeal R R, (ε : DualNumber R) = ε * y :=
    (AlgHom.flat_iff_forall_exists_eq_mul_of_surjective _ TrivSqZeroExt.fst_surjective).mp h ε hε
  have hmul : (ε : DualNumber R) * y ∈ TrivSqZeroExt.kerIdeal R R ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hε hy
  rw [TrivSqZeroExt.kerIdeal_sq, Ideal.mem_bot] at hmul
  exact DualNumber.eps_ne_zero (heq.trans hmul)

end DualNumber
