/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Localization.Defs
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-!
# The spectrum of a localization of the global functions

Let `X` be an affine scheme and `Q` the localization of `Γ(X, ⊤)` at a submonoid `S`. The morphism
`Spec Q ⟶ Spec Γ(X, ⊤) ≅ X` is, on global functions, again the localization of `Γ(X, ⊤)` at `S`.
For instance `Q` may be the total ring of fractions of `Γ(X, ⊤)`.

## Main results

* `AlgebraicGeometry.Scheme.isLocalization_appTop_SpecMap_isoSpec_inv`: the ring of global functions
  of `Spec Q` is the localization of `Γ(X, ⊤)` at `S`, along the morphism above.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme

universe u

/-- The morphism from the spectrum of a localization `Q` of `Γ(X, ⊤)` to an affine scheme `X` is, on
global functions, the localization. -/
theorem isLocalization_appTop_SpecMap_isoSpec_inv {X : Scheme.{u}} [IsAffine X]
    (S : Submonoid Γ(X, ⊤)) (Q : Type u) [CommRing Q] [Algebra Γ(X, ⊤) Q] [IsLocalization S Q] :
    letI := (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) Q)) ≫
      X.isoSpec.inv).appTop.hom.toAlgebra
    IsLocalization S Γ(Spec (.of Q), ⊤) := by
  let i : Γ(X, ⊤) ⟶ .of Q := CommRingCat.ofHom (algebraMap Γ(X, ⊤) Q)
  let := (Spec.map i ≫ X.isoSpec.inv).appTop.hom.toAlgebra
  have h : i ≫ (ΓSpecIso (.of Q)).inv = (Spec.map i ≫ X.isoSpec.inv).appTop := by
    rw [ΓSpecIso_inv_naturality, Scheme.Hom.comp_appTop, isoSpec_inv_appTop]
  exact IsLocalization.isLocalization_of_algEquiv S
    (AlgEquiv.ofCommutes (ΓSpecIso (.of Q)).symm.commRingCatIsoToRingEquiv fun a ↦ congr($h a))

end AlgebraicGeometry.Scheme
