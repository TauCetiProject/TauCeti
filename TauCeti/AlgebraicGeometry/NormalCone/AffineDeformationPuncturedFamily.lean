/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ReesAlgebra.Extended.Localization
public import TauCeti.RingTheory.ReesAlgebra.Extended.Map
public import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Punctured affine deformation families

After inverting the deformation parameter, the extended Rees algebra becomes a Laurent
polynomial ring. Coefficient homomorphisms therefore induce maps of these punctured families,
and the maps commute with their inclusions into the affine deformation spaces.

This adapts the generic-fibre comparison in
`GromovWitten/AlgebraicGeometry/Cones/DeformationSpecialization.lean` at commit
`f27f369076556f42df6f09bb02cdd802fc0bfa2f` (Apache-2.0).
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped LaurentPolynomial

namespace Ideal.extendedReesAlgebra

universe u

variable {R S : Type u} [CommRing R] [CommRing S] {I : Ideal R} {J : Ideal S}

/-- The map between the trivial Laurent families induced by a coefficient homomorphism. -/
noncomputable def puncturedFamilyMap (f : R →+* S) :
    Spec (.of S[T;T⁻¹]) ⟶ Spec (.of R[T;T⁻¹]) :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom ℤ f))

/-- The punctured-family map is induced by the Laurent-polynomial coefficient map. -/
theorem puncturedFamilyMap_def (f : R →+* S) :
    puncturedFamilyMap f =
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom ℤ f)) := (rfl)

/-- The map from a punctured affine deformation family into its total space. -/
noncomputable def puncturedFamilyι (I : Ideal R) :
    Spec (.of R[T;T⁻¹]) ⟶ Spec (.of I.extendedReesAlgebra) :=
  Spec.map (CommRingCat.ofHom I.extendedReesAlgebra.val.toRingHom)

/-- The punctured-family inclusion is induced by the extended Rees algebra inclusion. -/
theorem puncturedFamilyι_def (I : Ideal R) :
    puncturedFamilyι I =
      Spec.map (CommRingCat.ofHom I.extendedReesAlgebra.val.toRingHom) := (rfl)

/-- The identity coefficient homomorphism induces the identity on the punctured family. -/
@[simp]
theorem puncturedFamilyMap_id : puncturedFamilyMap (RingHom.id R) = 𝟙 _ := by
  simp [puncturedFamilyMap]

/-- Punctured-family maps compose contravariantly with coefficient homomorphisms. -/
@[reassoc (attr := simp)]
theorem puncturedFamilyMap_comp (f : R →+* S) {T : Type u} [CommRing T]
    (g : S →+* T) :
    puncturedFamilyMap g ≫ puncturedFamilyMap f = puncturedFamilyMap (g.comp f) := by
  simp [puncturedFamilyMap]

/-- The punctured-family inclusion is an open immersion. -/
instance isOpenImmersion_puncturedFamilyι (I : Ideal R) :
    IsOpenImmersion (puncturedFamilyι I) := by
  unfold puncturedFamilyι
  exact IsOpenImmersion.of_isLocalization (tInv I)

/-- The punctured-family inclusion has image the locus where the deformation parameter is
invertible. -/
@[simp]
theorem opensRange_puncturedFamilyι (I : Ideal R) :
    (puncturedFamilyι I).opensRange = PrimeSpectrum.basicOpen (tInv I) := by
  unfold puncturedFamilyι
  apply TopologicalSpace.Opens.ext
  exact PrimeSpectrum.localization_away_comap_range R[T;T⁻¹] (tInv I)

/-- The punctured-family maps commute with the coefficient comparison of affine deformations. -/
@[reassoc]
theorem puncturedFamilyMap_comp_puncturedFamilyι (f : R →+* S) (h : I ≤ J.comap f) :
    puncturedFamilyMap f ≫ puncturedFamilyι I = puncturedFamilyι J ≫
      Spec.map (CommRingCat.ofHom (map f h)) := by
  unfold puncturedFamilyMap puncturedFamilyι
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp]
  congr 1
  exact congrArg CommRingCat.ofHom (RingHom.ext fun x ↦ (coe_map f h x).symm)

end Ideal.extendedReesAlgebra
