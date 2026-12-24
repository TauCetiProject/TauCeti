/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.CategoryTheory.Monoidal.Functor.Unitality

/-!
# Pullback of modules and the isomorphism `𝒪 ≅ 𝒪 ⊗ 𝒪`

For a morphism of schemes `f : X ⟶ Y`, the unit comparison `f^* 𝒪_Y ≅ 𝒪_X`
(`AlgebraicGeometry.Scheme.Modules.pullbackObjUnitIso`) and the tensor comparison
`f^* (M ⊗ N) ⟶ f^* M ⊗ f^* N` identify the pullback of `𝒪_Y ≅ 𝒪_Y ⊗ 𝒪_Y` with `𝒪_X ≅ 𝒪_X ⊗ 𝒪_X`.
Hence the pullbacks of these isomorphisms along two morphisms with the same source agree. These are
instances of the unitality of the oplax monoidal functor `f^*`
(`CategoryTheory.Functor.OplaxMonoidal.map_leftUnitor_inv_comp_δ_comp_η_tensorHom`).

## Main declarations

* `pullback_map_leftUnitor_inv_comp_δ_comp_tensorHom_pullbackObjUnitIso_hom`, in the namespace
  `AlgebraicGeometry.Scheme.Modules`: the pullback of `𝒪_Y ≅ 𝒪_Y ⊗ 𝒪_Y` is `𝒪_X ≅ 𝒪_X ⊗ 𝒪_X`.
* `pullback_map_leftUnitor_inv_comp_δ_comp_tensorHom_pullbackObjUnitIso_hom_comp_inv`,
  in the same namespace: the comparison of the pullbacks along two morphisms with source `X`.
-/

public section

open CategoryTheory MonoidalCategory
open Functor.OplaxMonoidal

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X Y Z : Scheme.{u}}

/-- Under `f^* 𝒪_Y ≅ 𝒪_X`, the pullback of `𝒪_Y ≅ 𝒪_Y ⊗ 𝒪_Y` is `𝒪_X ≅ 𝒪_X ⊗ 𝒪_X`. -/
@[reassoc]
lemma pullback_map_leftUnitor_inv_comp_δ_comp_tensorHom_pullbackObjUnitIso_hom (f : X ⟶ Y) :
    (pullback f).map (λ_ (𝟙_ Y.Modules)).inv ≫ δ (pullback f) _ _ ≫
        ((pullbackObjUnitIso f).hom ⊗ₘ (pullbackObjUnitIso f).hom) =
      (pullbackObjUnitIso f).hom ≫ (λ_ (𝟙_ X.Modules)).inv := by
  rw [← pullback_η, map_leftUnitor_inv_comp_δ_comp_η_tensorHom]

/-- For `f : X ⟶ Y` and `g : X ⟶ Z`, the comparison `g^* 𝒪_Z ≅ 𝒪_X ≅ f^* 𝒪_Y` identifies the
pullbacks of `𝒪_Z ≅ 𝒪_Z ⊗ 𝒪_Z` and of `𝒪_Y ≅ 𝒪_Y ⊗ 𝒪_Y`. -/
@[reassoc]
lemma pullback_map_leftUnitor_inv_comp_δ_comp_tensorHom_pullbackObjUnitIso_hom_comp_inv
    (f : X ⟶ Y) (g : X ⟶ Z) :
    (pullback g).map (λ_ (𝟙_ Z.Modules)).inv ≫ δ (pullback g) _ _ ≫
        (((pullbackObjUnitIso g).hom ≫ (pullbackObjUnitIso f).inv) ⊗ₘ
          ((pullbackObjUnitIso g).hom ≫ (pullbackObjUnitIso f).inv)) =
      ((pullbackObjUnitIso g).hom ≫ (pullbackObjUnitIso f).inv) ≫
        (pullback f).map (λ_ (𝟙_ Y.Modules)).inv ≫ δ (pullback f) _ _ := by
  rw [← tensorHom_comp_tensorHom,
    pullback_map_leftUnitor_inv_comp_δ_comp_tensorHom_pullbackObjUnitIso_hom_assoc, Category.assoc,
    Iso.cancel_iso_hom_left, Iso.eq_inv_comp,
    ← pullback_map_leftUnitor_inv_comp_δ_comp_tensorHom_pullbackObjUnitIso_hom_assoc]
  simp [-pullbackObjUnitIso_hom]

end AlgebraicGeometry.Scheme.Modules
