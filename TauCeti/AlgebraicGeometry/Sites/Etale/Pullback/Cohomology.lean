/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback

/-!
# Pullback of étale cohomology along a composite

For a morphism of schemes `f : X ⟶ Y` and an abelian sheaf `G` on the small étale site of `Y`,
`CategoryTheory.Sheaf.H.pullback` for the exact functor `f⁻¹` and the identification `f⁻¹ ℤ ≅ ℤ`
(`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackConstantSheafIso`) is the pullback
`Hᵠ(Y, G) → Hᵠ(X, f⁻¹ G)`. This file proves that it is compatible with composition of morphisms of
schemes, under the identification `(f ≫ g)⁻¹ ≅ f⁻¹ g⁻¹`
(`AlgebraicGeometry.Scheme.Hom.map_smallEtalePullbackComp_hom_app_pullback`). This is the case
`smallEtaleBaseChangeComp` of the statement for arbitrary sites,
`CategoryTheory.Sheaf.H.map_sheafPullbackComp'_inv_app_pullback`; the corresponding statement for
the identity morphism is the case `smallEtaleBaseChangeId` of
`CategoryTheory.Sheaf.H.map_sheafPullbackId'_hom_app_pullback`.

## References

* [Stacks Project, Remark 21.14.4 (08J6)](https://stacks.math.columbia.edu/tag/08J6), for the
  identification `RΓ(X_ét, F) = RΓ(Y_ét, Rf_* F)`, through which the pullback of cohomology can also
  be described (`CategoryTheory.Sheaf.H.pullback_eq_unit_comp`).
-/

public section

open CategoryTheory Sheaf

namespace AlgebraicGeometry.Scheme.Hom

universe u w₁ w₂ w₃

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
  [HasExt.{w₁} (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})]
  [HasExt.{w₂} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})]
  [HasExt.{w₃} (Sheaf (smallEtaleTopology Z) AddCommGrpCat.{u})]

/-- **Pullback of étale cohomology along a composite.** For an abelian sheaf `G` on the small étale
site of `Z`, the pullback `Hᵠ(Z, G) → Hᵠ(X, (f ≫ g)⁻¹ G)` followed by the identification
`(f ≫ g)⁻¹ G ≅ f⁻¹ g⁻¹ G` is the composite of the pullbacks `Hᵠ(Z, G) → Hᵠ(Y, g⁻¹ G)` and
`Hᵠ(Y, g⁻¹ G) → Hᵠ(X, f⁻¹ g⁻¹ G)`. -/
theorem map_smallEtalePullbackComp_hom_app_pullback (G : Sheaf (smallEtaleTopology Z)
    AddCommGrpCat.{u}) (q : ℕ) (x : G.H q) :
    H.map ((f.smallEtalePullbackComp g AddCommGrpCat.{u}).hom.app G) q
        (H.pullback ((f ≫ g).smallEtalePullback AddCommGrpCat.{u})
          ((f ≫ g).smallEtalePullbackConstantSheafIso AddCommGrpCat.{u}
            (AddCommGrpCat.of (ULift ℤ))).inv G q x) =
      H.pullback (f.smallEtalePullback AddCommGrpCat.{u})
        (f.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} (AddCommGrpCat.of (ULift ℤ))).inv
        _ q (H.pullback (g.smallEtalePullback AddCommGrpCat.{u})
          (g.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u}
            (AddCommGrpCat.of (ULift ℤ))).inv G q x) :=
  H.map_sheafPullbackComp'_inv_app_pullback (smallEtaleBaseChangeComp f g).symm G q x

end AlgebraicGeometry.Scheme.Hom
