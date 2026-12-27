/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Image
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Pullback

/-!
# Pullback of image ideal sheaves

The image ideal of a map from a quasicoherent module to the structure sheaf commutes with
arbitrary pullback. This is base change for the zeroth Fitting ideal of its cokernel. Pulling back
such a map in two steps is pulling it back along the composite
(`AlgebraicGeometry.Scheme.Modules.pullback_map_comp_pullbackObjUnitIso`).

## References

* Adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IdealSheaf/Image/Pullback.lean)
  (Apache-2.0).
* The Stacks Project, Section 31.9 (Tag 0C3C), and Tag 07ZA (base change of Fitting ideals).
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The pullback along `f` of the pullback along `g` of a morphism `φ : M ⟶ 𝒪_Z`, each read as a
morphism to the structure sheaf, is the pullback of `φ` along `h = f ≫ g`, through the comparison of
iterated pullback along `f`, `g` with pullback along `h`. -/
@[reassoc]
theorem pullback_map_comp_pullbackObjUnitIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {h : X ⟶ Z} (w : f ≫ g = h) {M : Z.Modules} (φ : M ⟶ 𝟙_ Z.Modules) :
    (pullback f).map ((pullback g).map φ ≫ (pullbackObjUnitIso g).hom) ≫
        (pullbackObjUnitIso f).hom =
      (pullbackComp f g ≪≫ pullbackCongr w).hom.app M ≫ (pullback h).map φ ≫
        (pullbackObjUnitIso h).hom := by
  subst w
  rw [Functor.map_comp, Category.assoc, ← pullbackObjUnitIso_comp, pullbackCongr_refl,
    Iso.trans_refl, ← NatTrans.naturality_assoc, Functor.comp_map, Iso.hom_inv_id_app_assoc]

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules.Hom

/-- The image ideal of the pullback of a functional on a quasicoherent sheaf is the extension
of the original image ideal. -/
theorem imageIdealSheaf_pullback {X Y : Scheme.{u}} {M : Y.Modules} [M.IsQuasicoherent]
    (φ : M ⟶ 𝟙_ Y.Modules) (f : X ⟶ Y) :
    ((Scheme.Modules.pullback f).map φ ≫
      (Scheme.Modules.pullbackObjUnitIso f).hom).imageIdealSheaf = φ.imageIdealSheaf.comap f := by
  let P := Scheme.Modules.pullback f
  let u := Scheme.Modules.pullbackObjUnitIso f
  let e : P.obj (cokernel φ) ≅ cokernel (P.map φ ≫ u.hom) :=
    PreservesCokernel.iso P φ ≪≫ (cokernelCompIsIso u.hom (P.map φ)).symm
  rw [imageIdealSheaf_eq_fittingIdeal_cokernel, imageIdealSheaf_eq_fittingIdeal_cokernel,
    ← Scheme.Modules.fittingIdeal_pullback]
  exact (Scheme.Modules.fittingIdeal_congr
    (fun U ↦ Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property) e 0).symm

end AlgebraicGeometry.Scheme.Modules.Hom
