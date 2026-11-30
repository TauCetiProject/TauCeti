/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
public import TauCeti.Algebra.DualNumber.Flat

/-!
# The dual-number augmentation point

`TrivSqZeroExt.not_flat_specMap_fstHom` shows that the map
`Spec R ⟶ Spec (TrivSqZeroExt R M)` is not flat when `M` is nontrivial.
In particular, `DualNumber.not_flat_specMap_fstHom` shows that
`Spec R ⟶ Spec R[ε]` is not flat over a nonzero commutative ring.
These maps are closed immersions by `IsFirstOrderThickening.SpecMap_fstHom`.
Over a field the dual-number map includes the reduced point into its first-order thickening.

See the Stacks Project, Tags `00H9`, `01U2`, and `01QN` for flat modules, flat morphisms,
and closed immersions, respectively.
-/

public section

open AlgebraicGeometry TrivSqZeroExt

namespace TrivSqZeroExt

universe u

/-- The projection of a trivial square-zero extension with nontrivial square-zero summand
induces a nonflat map on spectra. -/
theorem not_flat_specMap_fstHom (R M : Type u) [CommRing R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [Nontrivial M] :
    ¬ Flat (Spec.map (CommRingCat.ofHom (fstHom R R M).toRingHom)) := by
  rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom]
  exact not_flat_fstHom R M

end TrivSqZeroExt

namespace DualNumber

variable (R : Type*) [CommRing R]

/-- Over a nonzero commutative ring, the dual-number augmentation is not flat on spectra. -/
theorem not_flat_specMap_fstHom [Nontrivial R] :
    ¬ Flat (Spec.map (CommRingCat.ofHom (fstHom R R R).toRingHom)) :=
  TrivSqZeroExt.not_flat_specMap_fstHom R R

end DualNumber
