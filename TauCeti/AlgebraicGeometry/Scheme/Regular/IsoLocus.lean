/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# Regularity and the isomorphism locus

The target of a morphism from a regular scheme is regular on the isomorphism locus.
This lets one check regularity of a locally Noetherian target only at the centre,
for example at the image point of a contracted curve.

## References

* Adapted from `Morphisms/IsoLocus.lean` in
  [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
-/

public section

open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- At a point of the isomorphism locus, a morphism from a regular scheme has a regular
target local ring. -/
theorem isRegularLocalRing_stalk_of_mem_isoLocus [IsRegular X] {y : Y} (hy : y ∈ f.isoLocus) :
    IsRegularLocalRing (Y.presheaf.stalk y) := by
  obtain ⟨x, rfl, _⟩ := f.existsUnique_apply_eq_of_isIso_morphismRestrict f.isoLocus hy
  exact (isRegularLocalRing_stalk_iff_of_isIso_morphismRestrict f f.isoLocus hy).mp inferInstance

/-- A locally Noetherian target of a morphism from a regular scheme is regular when its
local rings at the centre are regular. -/
theorem isRegular_of_isRegularLocalRing_of_mem_centre [IsRegular X] [IsLocallyNoetherian Y]
    (h : ∀ y ∈ f.centre, IsRegularLocalRing (Y.presheaf.stalk y)) : IsRegular Y := by
  refine ⟨fun y ↦ ?_⟩
  by_cases hy : y ∈ f.isoLocus
  · exact f.isRegularLocalRing_stalk_of_mem_isoLocus hy
  · exact h y (by simpa only [centre_def, Set.mem_compl_iff, SetLike.mem_coe] using hy)

end AlgebraicGeometry.Scheme.Hom
