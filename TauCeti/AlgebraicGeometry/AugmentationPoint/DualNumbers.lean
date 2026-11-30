/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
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
open scoped DualNumber

namespace DualNumber

variable (R : Type*) [CommRing R]

attribute [local instance] TrivSqZeroExt.algebraBase in
/-- Over a nonzero commutative ring, the dual-number augmentation is not flat on spectra. -/
theorem not_flat_specMap_fstHom [Nontrivial R] :
    ¬ Flat (Spec.map (CommRingCat.ofHom (fstHom R R R).toRingHom)) := by
  have hmap : algebraMap R[ε] R = (fstHom R R R).toRingHom :=
    RingHom.algebraMap_toAlgebra _
  rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, ← hmap, RingHom.flat_algebraMap_iff]
  exact not_flat_augmentation R

end DualNumber
