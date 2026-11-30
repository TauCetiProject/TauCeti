/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.DualNumber
public import TauCeti.AlgebraicGeometry.AugmentationPoint.Basic
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# The dual-number nonflat test point

The section induced by the dual-number augmentation is a first-order thickening by
`TauCeti.AlgebraicGeometry.IsFirstOrderThickening.SpecMap_fstHom`. The theorem
`DualNumber.not_flat_specSplitEpi_section_fstHom` shows that it is not flat over a nontrivial
commutative ring: otherwise the augmentation would be faithfully flat and hence injective.
-/

public section

open AlgebraicGeometry

namespace DualNumber

open scoped DualNumber

/-- Over a nontrivial commutative ring `k`, the section `Spec k ⟶ Spec k[ε]` induced by the
constant-term projection is not flat. Over the zero ring, the section is an isomorphism. -/
theorem not_flat_specSplitEpi_section_fstHom (k : Type*) [CommRing k] [Nontrivial k] :
    ¬ Flat (TrivSqZeroExt.fstHom k k k).specSplitEpi.section_ := by
  rw [AlgHom.specSplitEpi_section]
  intro h
  have hfaithful : (TrivSqZeroExt.fstHom k k k).toRingHom.FaithfullyFlat :=
    (flat_and_surjective_SpecMap_iff _).mp ⟨h, inferInstance⟩
  exact eps_ne_zero (hfaithful.injective (by simp))

end DualNumber
