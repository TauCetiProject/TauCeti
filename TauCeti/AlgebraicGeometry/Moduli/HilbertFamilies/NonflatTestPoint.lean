/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.RingTheory.Ideal.Pure

/-!
# A nonflat dual-number test point

The augmentation `DualNumber.specAugmentation` is a first-order thickening by
`TauCeti.AlgebraicGeometry.IsFirstOrderThickening.SpecMap_fstHom`.
Over a nonzero commutative ring it is not flat (`DualNumber.not_flat_specAugmentation`),
by the flatness criterion for surjective ring maps
`RingHom.flat_iff_forall_exists_eq_mul_of_surjective`.
-/

public section

open AlgebraicGeometry

namespace DualNumber

/-- The map `Spec R ⟶ Spec (DualNumber R)` induced by the augmentation `ε ↦ 0`. -/
noncomputable abbrev specAugmentation (R : Type*) [CommRing R] :
    Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (DualNumber R)) :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R : DualNumber R →+* R))

/-- Over a nonzero commutative ring `R`, the closed immersion `specAugmentation R` is not flat:
the nonzero element `ε` is annihilated by every element of the augmentation kernel. -/
theorem not_flat_specAugmentation (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ Flat (specAugmentation R) := by
  let f : DualNumber R →+* R := TrivSqZeroExt.fstHom R R R
  have hsurj : Function.Surjective f := TrivSqZeroExt.fst_surjective
  intro h
  have hf : f.Flat := Flat.SpecMap_iff.mp h
  have hε : f (ε : DualNumber R) = 0 := DualNumber.fst_eps
  obtain ⟨y, hy, heq⟩ :=
    (RingHom.flat_iff_forall_exists_eq_mul_of_surjective f hsurj).mp hf ε hε
  have hyfst : y.fst = 0 := hy
  have hsnd : (ε : DualNumber R).snd = ((ε : DualNumber R) * y).snd :=
    congrArg TrivSqZeroExt.snd heq
  exact one_ne_zero (by
    simpa only [DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps, hyfst,
      zero_mul, mul_zero, add_zero] using hsnd)

end DualNumber
