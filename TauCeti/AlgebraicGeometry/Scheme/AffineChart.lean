/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.OpenImmersion

import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Pulling back functions along morphisms compatible with affine charts

Let `f : X ⟶ Y` be a morphism of schemes, and let `ιX : Spec A ⟶ X` and `ιY : Spec B ⟶ Y` be open
immersions with `ιX ≫ f = Spec φ ≫ ιY` for a ring map `φ : B ⟶ A`. A function on the image of
`ιY` is an element `b` of `B`, and its pullback along `f`, restricted to the image of `ιX`, is the
element `φ b` of `A` (`AlgebraicGeometry.Scheme.Hom.ΓSpecIso_appIso_hom_appLE_of_comp_eq`). This
is the naturality of the global sections of an affine chart
(`AlgebraicGeometry.Scheme.Hom.appLE_ΓSpecIso_hom_naturality`), read through the identifications
`Γ(X, ιX ''ᵁ ⊤) ≅ A` and `Γ(Y, ιY ''ᵁ ⊤) ≅ B` given by the open immersions.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {A B : CommRingCat.{u}}
  (ιX : Spec A ⟶ X) [IsOpenImmersion ιX] (ιY : Spec B ⟶ Y) [IsOpenImmersion ιY] (φ : B ⟶ A)

/-- **Pulling back a function along a morphism compatible with affine charts.** If
`ιX ≫ f = Spec φ ≫ ιY` for open immersions `ιX : Spec A ⟶ X` and `ιY : Spec B ⟶ Y`, then a function
on the image of `ιY`, read as an element `b` of `B`, pulls back along `f` to the function on the
image of `ιX` read as `φ b`. -/
theorem ΓSpecIso_appIso_hom_appLE_of_comp_eq (h : ιX ≫ f = Spec.map φ ≫ ιY)
    (e : ιX ''ᵁ ⊤ ≤ f ⁻¹ᵁ (ιY ''ᵁ ⊤)) (b : Γ(Y, ιY ''ᵁ ⊤)) :
    (Scheme.ΓSpecIso A).hom ((ιX.appIso ⊤).hom (f.appLE (ιY ''ᵁ ⊤) (ιX ''ᵁ ⊤) e b)) =
      φ ((Scheme.ΓSpecIso B).hom ((ιY.appIso ⊤).hom b)) := by
  suffices h' : f.appLE (ιY ''ᵁ ⊤) (ιX ''ᵁ ⊤) e ≫ (ιX.appIso ⊤).hom ≫ (Scheme.ΓSpecIso A).hom =
      (ιY.appIso ⊤).hom ≫ (Scheme.ΓSpecIso B).hom ≫ φ from congr($h' b)
  rw [Scheme.Hom.appIso_hom', reassoc_of% Scheme.Hom.appLE_comp_appLE ιX f _ _ ⊤ e
      (Scheme.Hom.preimage_image_eq _ _).ge, Scheme.Hom.appIso_hom',
    Scheme.Hom.appLE_ΓSpecIso_hom_naturality ιY φ h (Scheme.Hom.preimage_image_eq _ _).ge,
    Category.assoc]

end AlgebraicGeometry.Scheme.Hom
