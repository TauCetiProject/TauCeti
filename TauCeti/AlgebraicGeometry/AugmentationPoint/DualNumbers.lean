/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.AugmentationPoint.Basic
import TauCeti.Algebra.DualNumber.Flat

/-!
# The dual-number augmentation point

The augmentation `TrivSqZeroExt.fstHom` induces `DualNumber.specAugmentation`, a closed
immersion. Over a nonzero ring, `DualNumber.not_flat_augmentation` and `Flat.SpecMap_iff` give
`DualNumber.not_flat_specAugmentation`. Over a field this is the inclusion of the reduced
point into its first-order thickening.

See the Stacks Project, Tags `00H9`, `01U2`, and `01QN` for flat modules, flat morphisms,
and closed immersions, respectively.
-/

public section

open AlgebraicGeometry CategoryTheory TrivSqZeroExt
open scoped DualNumber

namespace DualNumber

variable (R : Type*) [CommRing R]

/-- The point `Spec R ⟶ Spec R[ε]` induced by the dual-number augmentation. -/
noncomputable def specAugmentation : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of R[ε]) :=
  (fstHom R R R).specSplitEpi.section_

/-- The augmentation section is `Spec.map` of the first-coordinate projection. -/
theorem specAugmentation_eq_specMap :
    specAugmentation R = Spec.map (CommRingCat.ofHom (fstHom R R R).toRingHom) :=
  AlgHom.specSplitEpi_section _

/-- The augmentation point is a section of the dual-number structure morphism. -/
@[simp, reassoc (attr := simp)]
theorem specAugmentation_comp :
    specAugmentation R ≫ Spec.map (CommRingCat.ofHom (algebraMap R R[ε])) = 𝟙 _ :=
  (fstHom R R R).specSplitEpi.id

/-- The dual-number augmentation induces a closed immersion on spectra. -/
instance isClosedImmersion_specAugmentation : IsClosedImmersion (specAugmentation R) := by
  rw [specAugmentation_eq_specMap]
  apply IsClosedImmersion.spec_of_surjective
  intro r
  exact ⟨inl r, fst_inl R r⟩

attribute [local instance] TrivSqZeroExt.algebraBase in
/-- Over a nonzero ring, the dual-number augmentation is not a flat morphism on spectra. -/
theorem not_flat_specAugmentation [Nontrivial R] : ¬ Flat (specAugmentation R) := by
  rw [specAugmentation_eq_specMap, Flat.SpecMap_iff]
  exact fun h ↦ not_flat_augmentation R (RingHom.flat_algebraMap_iff.mp h)

end DualNumber
