/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Dominant

import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Pullback of rational functions computed on affine charts

Let `f : X ⟶ Y` be a morphism of schemes, and let `ιX : Spec A ⟶ X` and
`ιY : Spec B ⟶ Y` be open immersions with `ιX ≫ f = Spec φ ≫ ιY` for a ring map `φ : B ⟶ A`. A
function on the image of `ιY` is an element `b` of `B`, and its pullback along `f`, restricted to
the image of `ιX`, is the element `φ b` of `A`
(`AlgebraicGeometry.Scheme.Hom.ΓSpecIso_appIso_hom_appLE_of_comp_eq`). When `X` and `Y` are
irreducible and `f` is dominant, taking germs at the generic points, the pullback of rational
functions `f^* : K(Y) → K(X)` sends the rational function represented by `b` to the one
represented by `φ b`
(`AlgebraicGeometry.Scheme.Hom.functionFieldMap_germToFunctionField_of_comp_eq`). Since the
function field of an integral scheme is the fraction field of the ring of any nonempty affine open,
this computes `f^*` from a single pair of compatible affine charts.

This is the form in which `f^*` is computed for morphisms of projective spectra: for the morphism
`Proj ℬ ⟶ Proj 𝒜` induced by a graded ring map `Φ : 𝒜 → ℬ`, the charts are the standard opens
`D₊(Φ s)` and `D₊(s)`, and `φ = Away.map Φ s : A₍s₎ → B₍Φ s₎` is the induced map of homogeneous
localizations.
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
    (Scheme.Hom.preimage_image_eq _ _).ge, Scheme.Hom.appIso_hom']
  have e' : ⊤ ≤ (Spec.map φ ≫ ιY) ⁻¹ᵁ (ιY ''ᵁ ⊤) := by
    rw [Scheme.Hom.comp_preimage, Scheme.Hom.preimage_image_eq]
    exact le_top
  rw [Scheme.Hom.congr_appLE _ h (ιY ''ᵁ ⊤) ⊤ _ e', ← Scheme.Hom.appLE_comp_appLE (Spec.map φ) ιY
    (ιY ''ᵁ ⊤) ⊤ ⊤ (Scheme.Hom.preimage_image_eq ιY ⊤).ge le_top, Category.assoc]
  congr 1
  -- `Spec.map φ ⁻¹ᵁ ⊤ = ⊤` holds by `rfl`, so this `appLE` is `appTop`.
  rw [show Scheme.Hom.appLE (Spec.map φ) ⊤ ⊤ le_top = (Spec.map φ).appTop from
    Scheme.Hom.appLE_eq_app _, Scheme.ΓSpecIso_naturality]

variable [IrreducibleSpace X] [IrreducibleSpace Y] [IsDominant f] [Nonempty (ιX ''ᵁ ⊤)]
  [Nonempty (ιY ''ᵁ ⊤)]

/-- **The pullback of rational functions computed on affine charts.** Let `f : X ⟶ Y` be a dominant
morphism of irreducible schemes with `ιX ≫ f = Spec φ ≫ ιY` for open immersions `ιX : Spec A ⟶ X`
and `ιY : Spec B ⟶ Y`. Then `f^*` sends the germ of the function `b ∈ B` on the image of `ιY` to
the germ of the function `φ b ∈ A` on the image of `ιX`. -/
theorem functionFieldMap_germToFunctionField_of_comp_eq (h : ιX ≫ f = Spec.map φ ≫ ιY)
    (b : B) :
    f.functionFieldMap (Y.germToFunctionField (ιY ''ᵁ ⊤)
        ((ιY.appIso ⊤).inv ((Scheme.ΓSpecIso B).inv b))) =
      X.germToFunctionField (ιX ''ᵁ ⊤) ((ιX.appIso ⊤).inv ((Scheme.ΓSpecIso A).inv (φ b))) := by
  have e : ιX ''ᵁ ⊤ ≤ f ⁻¹ᵁ (ιY ''ᵁ ⊤) := by
    rintro _ ⟨x, -, rfl⟩
    exact ⟨Spec.map φ x, trivial, by simpa using congr(($h).base x).symm⟩
  rw [← ConcreteCategory.comp_apply, ← f.appLE_germToFunctionField _ _ e,
    ConcreteCategory.comp_apply]
  congr 1
  refine (Iso.hom_inv_id_apply (ιX.appIso ⊤) _).symm.trans (congrArg _ ?_)
  refine (Iso.hom_inv_id_apply (Scheme.ΓSpecIso A) _).symm.trans (congrArg _ ?_)
  rw [ΓSpecIso_appIso_hom_appLE_of_comp_eq f ιX ιY φ h e, Iso.inv_hom_id_apply,
    Iso.inv_hom_id_apply]

end AlgebraicGeometry.Scheme.Hom
