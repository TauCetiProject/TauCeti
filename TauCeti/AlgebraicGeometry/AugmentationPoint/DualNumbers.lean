/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.Algebra.DualNumber.Flat

/-!
# The dual-number augmentation point

The augmentation `TrivSqZeroExt.fstHom` induces a closed immersion on spectra by
`IsFirstOrderThickening.SpecMap_fstHom`. Over a nonzero commutative ring,
`DualNumber.not_flat_augmentation` and `Flat.SpecMap_iff` give
`DualNumber.not_flat_specMap_fstHom`. Over a field this is the inclusion of the reduced
point into its first-order thickening.

See the Stacks Project, Tags `00H9`, `01U2`, and `01QN` for flat modules, flat morphisms,
and closed immersions, respectively.
-/

public section

open AlgebraicGeometry TrivSqZeroExt

namespace DualNumber

variable (R : Type*) [CommRing R]

/-- Over a nonzero commutative ring, the dual-number augmentation is not flat on spectra. -/
theorem not_flat_specMap_fstHom [Nontrivial R] :
    ¬ Flat (Spec.map (CommRingCat.ofHom (fstHom R R R).toRingHom)) := by
  rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, ← algebraMap_eq_fstHom R]
  rw [@RingHom.flat_algebraMap_iff (DualNumber R) R _ _ (algebraBase R R)]
  exact not_flat_augmentation R

end DualNumber
