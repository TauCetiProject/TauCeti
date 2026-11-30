/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import TauCeti.AlgebraicGeometry.AugmentationPoint.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# Flatness of augmentation sections

The section induced by the projection of a trivial square-zero extension is a first-order
thickening by `TauCeti.AlgebraicGeometry.IsFirstOrderThickening.SpecMap_fstHom`.
`TauCeti.AlgebraicGeometry.not_flat_specSplitEpi_section_fstHom` shows that this section is not
flat when the square-zero summand is nontrivial. Taking `M = R` gives the dual-number example.
-/

public section

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

/-- The augmentation section `Spec R ⟶ Spec (TrivSqZeroExt R M)` induced by the projection
is not flat when the square-zero summand `M` is nontrivial. If `M` is zero, the section is an
isomorphism. -/
theorem not_flat_specSplitEpi_section_fstHom {R M : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [Nontrivial M] :
    ¬ Flat (TrivSqZeroExt.fstHom R R M).specSplitEpi.section_ := by
  rw [AlgHom.specSplitEpi_section]
  intro h
  have hfaithful : (TrivSqZeroExt.fstHom R R M).toRingHom.FaithfullyFlat :=
    (flat_and_surjective_SpecMap_iff _).mp ⟨h, inferInstance⟩
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  exact hm (TrivSqZeroExt.inr_injective (hfaithful.injective (by simp)))

end TauCeti.AlgebraicGeometry
