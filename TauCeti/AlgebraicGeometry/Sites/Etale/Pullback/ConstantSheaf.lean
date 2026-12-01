/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
public import TauCeti.CategoryTheory.Sites.Pullback.ConstantSheaf

/-!
# Inverse image of constant sheaves along a composite on small étale sites

For morphisms of schemes `f : X ⟶ Y` and `g : Y ⟶ Z`, the identifications
`smallEtalePullbackConstantSheafIso` of the inverse image of a constant sheaf with the constant
sheaf are compatible with the composition isomorphism `smallEtalePullbackComp f g`: the
identification for `f ≫ g` is `(f ≫ g)⁻¹ M ≅ f⁻¹ g⁻¹ M ≅ f⁻¹ M ≅ M`. This is the small étale
case of `CategoryTheory.Functor.sheafPullbackComp'_hom_app_constantSheaf`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.smallEtalePullbackComp_hom_app_constantSheaf`: the
  compatibility, on morphisms.
* `AlgebraicGeometry.Scheme.Hom.smallEtalePullbackConstantSheafIso_comp`: the compatibility, as
  isomorphisms.
-/

public section

universe u

open CategoryTheory Functor

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}} (A : Type*) [Category* A]
  [HasWeakSheafify (smallEtaleTopology X) A] [HasWeakSheafify (smallEtaleTopology Y) A]
  [HasWeakSheafify (smallEtaleTopology Z) A] (f : X ⟶ Y) (g : Y ⟶ Z)
  [(f.smallEtalePushforward A).IsRightAdjoint] [(g.smallEtalePushforward A).IsRightAdjoint]
  [((f ≫ g).smallEtalePushforward A).IsRightAdjoint]

/-- **Inverse image of a constant sheaf along a composite.** The identification
`(f ≫ g)⁻¹ M ≅ M` is the composition isomorphism `(f ≫ g)⁻¹ M ≅ f⁻¹ g⁻¹ M`, followed by `f⁻¹` of
the identification `g⁻¹ M ≅ M` and the identification `f⁻¹ M ≅ M`. -/
@[reassoc]
theorem smallEtalePullbackComp_hom_app_constantSheaf (M : A) :
    (f.smallEtalePullbackComp g A).hom.app ((constantSheaf (smallEtaleTopology Z) A).obj M) ≫
        (f.smallEtalePullback A).map (g.smallEtalePullbackConstantSheafIso A M).hom ≫
        (f.smallEtalePullbackConstantSheafIso A M).hom =
      ((f ≫ g).smallEtalePullbackConstantSheafIso A M).hom := by
  have h := sheafPullbackComp'_hom_app_constantSheaf (smallEtaleBaseChangeComp f g).symm A
    (smallEtaleTopology Z) (smallEtaleTopology Y) (smallEtaleTopology X) M
  simp only [smallEtalePullbackComp, smallEtalePullbackConstantSheafIso, Iso.symm_hom,
    sheafPullbackConstantSheafIso_hom]
  rw [← h]
  exact Iso.inv_hom_id_app_assoc _ _ _

/-- The identification `(f ≫ g)⁻¹ M ≅ M` of `smallEtalePullbackConstantSheafIso`, as the composite
`(f ≫ g)⁻¹ M ≅ f⁻¹ g⁻¹ M ≅ f⁻¹ M ≅ M`. -/
theorem smallEtalePullbackConstantSheafIso_comp (M : A) :
    (f ≫ g).smallEtalePullbackConstantSheafIso A M =
      (f.smallEtalePullbackComp g A).app ((constantSheaf (smallEtaleTopology Z) A).obj M) ≪≫
        (f.smallEtalePullback A).mapIso (g.smallEtalePullbackConstantSheafIso A M) ≪≫
          f.smallEtalePullbackConstantSheafIso A M :=
  Iso.ext (smallEtalePullbackComp_hom_app_constantSheaf A f g M).symm

end AlgebraicGeometry.Scheme.Hom
