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

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- The local rings of a scheme flat over `Spec R` are flat `R`-algebras. -/
instance flat_stalk [Flat (X ↘ Spec (.of R))] (x : X) : Module.Flat R (X.presheaf.stalk x) := by
  let p : PrimeSpectrum R := (X ↘ Spec (.of R)) x
  -- The canonical map `R → 𝒪_{X,x}` is `R → R_p ≅ 𝒪_{Spec R, p} → 𝒪_{X,x}`.
  have h : X.baseRingToStalk R x = (Hom.stalkMap (X ↘ Spec (.of R)) x).hom.comp
      ((Spec.stalkIso (.of R) p).inv.hom.comp (algebraMap R (Localization.AtPrime p.asIdeal))) := by
    ext r
    have h₀ := ConcreteCategory.congr_hom (Spec.algebraMap_stalkIso_inv (R := .of R) p) r
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h₀
    rw [RingHom.comp_apply, RingHom.comp_apply, h₀, baseRingToStalk_apply,
      Modules.baseRingToGlobalSections_apply]
    exact ((X ↘ Spec (.of R)).germ_stalkMap_apply ⊤ x trivial _).symm
  rw [← RingHom.flat_algebraMap_iff, algebraMap_stalk_eq_baseRingToStalk, h]
  refine RingHom.Flat.comp (RingHom.Flat.comp ?_ ?_) (Flat.stalkMap _ x)
  · rw [RingHom.flat_algebraMap_iff]
    exact IsLocalization.flat _ p.asIdeal.primeCompl
  · exact RingHom.Flat.of_bijective
      (ConcreteCategory.bijective_of_isIso (Spec.stalkIso (.of R) p).inv)

end AlgebraicGeometry.Scheme
