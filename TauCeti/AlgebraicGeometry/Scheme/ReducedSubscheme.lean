/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.AlgebraicGeometry.Morphisms.Immersion
import TauCeti.Topology.LocallyClosed

/-!
# The reduced subscheme on a locally closed subset

A locally closed subset `Z` of a scheme `X` underlies a reduced subscheme: there is an immersion
from a reduced scheme to `X` with image `Z`
(`AlgebraicGeometry.Scheme.exists_isReduced_isImmersion_range_eq`). It is the reduction of every
subscheme with underlying set `Z`. That is, an immersion from a reduced scheme factors through every
immersion with the same image, by a thickening
(`AlgebraicGeometry.Scheme.Hom.exists_isThickening_comp_eq_of_range_eq`). In particular the reduced
subscheme on `Z` is unique up to isomorphism over `X`
(`AlgebraicGeometry.Scheme.Hom.exists_iso_comp_eq_of_range_eq`).

For a closed subset, the reduced subscheme is the one defined by Mathlib's
`AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Example II.3.2.6: the reduced induced
  subscheme structure.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y Z : Scheme.{u}}

/-- Every locally closed subset of a scheme underlies a reduced subscheme. -/
theorem exists_isReduced_isImmersion_range_eq {Z : Set X} (hZ : IsLocallyClosed Z) :
    ∃ (Y : Scheme.{u}) (j : Y ⟶ X), IsReduced Y ∧ IsImmersion j ∧ Set.range j = Z := by
  obtain ⟨U, V, hU, hV, rfl⟩ := TauCeti.isLocallyClosed_iff_exists_sdiff.mp hZ
  exact ⟨_, (Opens.ι ⟨U, hU⟩).sdiffι ⟨V, hV⟩, IdealSheafData.isReduced_subscheme_vanishingIdeal _,
    inferInstance, (Hom.range_sdiffι _ _).trans (congrArg (· \ V) (Opens.range_ι _))⟩

namespace Hom

variable [IsReduced Y] (j : Y ⟶ X) (i : Z ⟶ X) [IsImmersion j] [IsImmersion i]

/-- **The reduced subscheme on a locally closed subset is the reduction of every subscheme on it**:
an immersion `j` from a reduced scheme factors through every immersion with the same image, by a
thickening. -/
theorem exists_isThickening_comp_eq_of_range_eq (h : Set.range j = Set.range i) :
    ∃ c : Y ⟶ Z, IsThickening c ∧ c ≫ i = j := by
  obtain ⟨c, hc⟩ := j.exists_comp_eq_of_isPreimmersion_of_range_subset i h.le
  have hs : Surjective c := ⟨fun z ↦ by
    obtain ⟨y, hy⟩ := h.ge ⟨z, rfl⟩
    exact ⟨y, i.isEmbedding.injective (by rw [← comp_apply, hc, hy])⟩⟩
  have : IsImmersion (c ≫ i) := hc ▸ ‹IsImmersion j›
  have : IsImmersion c := .of_comp c i
  have : IsClosedImmersion c := .of_isPreimmersion c (c.surjective.range_eq ▸ isClosed_univ)
  exact ⟨c, { }, hc⟩

/-- **The reduced subscheme on a locally closed subset is unique** up to isomorphism: two immersions
from reduced schemes with the same image differ by an isomorphism of their sources. -/
theorem exists_iso_comp_eq_of_range_eq [IsReduced Z] (h : Set.range j = Set.range i) :
    ∃ e : Y ≅ Z, e.hom ≫ i = j := by
  obtain ⟨c, _, hc⟩ := j.exists_isThickening_comp_eq_of_range_eq i h
  have := isIso_of_isClosedImmersion_of_surjective c
  exact ⟨asIso c, hc⟩

end Hom

end AlgebraicGeometry.Scheme
