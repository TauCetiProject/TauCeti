/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.AugmentationPoint.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.RingTheory.Ideal.Pure

/-!
# Nonflat affine thickenings and the dual-number augmentation

`TauCeti.AlgebraicGeometry.not_flat_specMap_of_surjective_of_ker_sq_eq_bot`
rules out flatness of a nontrivial affine first-order thickening, using
`RingHom.not_flat_of_surjective_of_ker_sq_eq_bot`.
The dual-number augmentation section given by `AlgHom.specSplitEpi` is such a
thickening over a nonzero ring and is nonflat by
`TauCeti.AlgebraicGeometry.not_flat_dualNumber_augmentation_section`.

In Hilbert and graph constructions, a family can be flat over its parameter even
when the parameter map to the base is not flat. For example, the graph of the
dual-number augmentation section projects isomorphically to its parameter.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.AlgebraicGeometry

/-- The spectrum map of a surjective ring map with nonzero square-zero kernel is not flat. -/
theorem not_flat_specMap_of_surjective_of_ker_sq_eq_bot {R S : CommRingCat} (φ : R ⟶ S)
    (hsurj : Function.Surjective φ) (hsq : RingHom.ker φ.hom ^ 2 = ⊥)
    (hne : RingHom.ker φ.hom ≠ ⊥) : ¬ Flat (Spec.map φ) := by
  rw [Flat.SpecMap_iff]
  exact φ.hom.not_flat_of_surjective_of_ker_sq_eq_bot hsurj hsq hne

end TauCeti.AlgebraicGeometry

namespace TrivSqZeroExt

open DualNumber

/-- The first projection from the dual numbers over a nonzero commutative ring is not flat. -/
@[simp]
theorem not_flat_fstHom_dualNumber (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ (fstHom R R R : TrivSqZeroExt R R →+* R).Flat := by
  have hsurj : Function.Surjective (fstHom R R R : TrivSqZeroExt R R →+* R) := by
    intro x
    obtain ⟨y, hy⟩ := (fst_surjective : Function.Surjective (fst : DualNumber R → R)) x
    exact ⟨y, by simpa only [AlgHom.coe_toRingHom, fstHom_apply] using hy⟩
  have hε : (ε : DualNumber R) ∈ kerIdeal R R := by
    simpa only [kerIdeal, RingHom.mem_ker, AlgHom.coe_toRingHom, fstHom_apply] using
      (DualNumber.fst_eps : fst (ε : DualNumber R) = 0)
  have hne : kerIdeal R R ≠ ⊥ := by
    intro heq
    rw [heq] at hε
    exact DualNumber.eps_ne_zero (Ideal.mem_bot.mp hε)
  exact RingHom.not_flat_of_surjective_of_ker_sq_eq_bot _ hsurj
    (by simpa only [kerIdeal, AlgHom.ker_coe] using kerIdeal_sq R R)
    (by simpa only [kerIdeal, AlgHom.ker_coe] using hne)

end TrivSqZeroExt

namespace TauCeti.AlgebraicGeometry

/-- Over a nonzero commutative ring, the dual-number augmentation section of
`AlgHom.specSplitEpi` is not flat. -/
theorem not_flat_dualNumber_augmentation_section {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ Flat (TrivSqZeroExt.fstHom R R R).specSplitEpi.section_ := by
  simpa only [AlgHom.specSplitEpi_section, Flat.SpecMap_iff, CommRingCat.hom_ofHom] using
    TrivSqZeroExt.not_flat_fstHom_dualNumber R

end TauCeti.AlgebraicGeometry
