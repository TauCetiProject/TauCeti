/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import Mathlib.RingTheory.Flat.Localization

/-!
# Local rings of a flat scheme over a ring are flat over it

For a scheme `X` over `Spec R`, each local ring `𝒪_{X,x}` is an `R`-algebra through the canonical
map `R → 𝒪_{X,x}` (`AlgebraicGeometry.Scheme.stalkBaseAlgebra`). When `X ⟶ Spec R` is flat, this
`R`-algebra is flat: the map factors as the localization `R → R_p` at the image `p` of `x`, which
is flat, the identification `R_p ≅ 𝒪_{Spec R, p}`, and the stalk map
`𝒪_{Spec R, p} → 𝒪_{X,x}`, which is flat by definition of a flat morphism.

This is the flatness hypothesis on stalks in the local constancy of fibrewise Euler
characteristics (`TauCeti.AlgebraicGeometry.isLocallyConstant_eulerCharBelow_fiber`), for
coefficients that are locally free over `𝒪_X`.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- The germ map from the base ring of an affine scheme to a local ring is flat. -/
theorem _root_.PrimeSpectrum.flat_ΓSpecIso_inv_comp_germ {R : Type u} [CommRing R]
    (z : PrimeSpectrum R) :
    (((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).presheaf.germ ⊤ z trivial).hom).Flat := by
  let := StructureSheaf.stalkAlgebra R z
  let := StructureSheaf.IsLocalization.to_stalk R z
  have hgerm : (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).presheaf.germ ⊤ z trivial =
      StructureSheaf.toStalk R z := by
    rw [Scheme.ΓSpecIso_inv, StructureSheaf.toStalk]
    -- `Spec` uses `structurePresheafInCommRingCat R`, so these germ maps agree definitionally.
    rfl
  rw [hgerm]
  exact RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat ((Spec.structureSheaf R).presheaf.stalk z) z.asIdeal.primeCompl)

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- The local rings of a scheme flat over `Spec R` are flat `R`-algebras. -/
instance flat_stalk [Flat (X ↘ Spec (.of R))] (x : X) : Module.Flat R (X.presheaf.stalk x) := by
  rw [← RingHom.flat_algebraMap_iff, algebraMap_stalk_eq_baseRingToStalk,
    baseRingToStalk_eq_stalkMap_comp_germ]
  exact ((X ↘ Spec (.of R)) x).flat_ΓSpecIso_inv_comp_germ.comp (Flat.stalkMap _ x)

end AlgebraicGeometry.Scheme
