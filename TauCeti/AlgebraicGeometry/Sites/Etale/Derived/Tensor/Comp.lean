/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Comp
public import TauCeti.AlgebraicGeometry.Sites.Etale.Derived.Exchange
public import TauCeti.AlgebraicGeometry.Sites.Etale.Derived.Tensor

/-!
# Derived tensor products and inverse images along a composite

For morphisms of schemes `f : X ⟶ Y` and `g : Y ⟶ Z` and a commutative ring `Λ`, the isomorphisms
`f⁻¹ M ⊗ᴸ f⁻¹ N ≅ f⁻¹ (M ⊗ᴸ N)` of `AlgebraicGeometry.Scheme.Hom.derivedPullbackTensorIso` for
`f`, `g` and `f ≫ g` are compatible through the identification `(f ≫ g)⁻¹ ≅ f⁻¹ g⁻¹` of
`AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedPullbackComp`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.derivedPullbackTensorIso_comp`: this compatibility.
-/

public section

universe w₁ w₂ w₃ u

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (Λ : Type u) [CommRing Λ]
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))] (f : X ⟶ Y)

/-- **The comparison of derived tensor products for a composite.** Through the isomorphism
`(f ≫ g)⁻¹ ≅ f⁻¹ g⁻¹`, the isomorphism `(f ≫ g)⁻¹ M ⊗ᴸ (f ≫ g)⁻¹ N ≅ (f ≫ g)⁻¹ (M ⊗ᴸ N)` is the
composite of `f⁻¹ g⁻¹ M ⊗ᴸ f⁻¹ g⁻¹ N ≅ f⁻¹ (g⁻¹ M ⊗ᴸ g⁻¹ N) ≅ f⁻¹ g⁻¹ (M ⊗ᴸ N)`. -/
theorem derivedPullbackTensorIso_comp {Z : Scheme.{u}}
    [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ))] (g : Y ⟶ Z)
    (M N : DerivedCategory (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ))) :
    ((f.derivedPullbackTensorIso Λ).hom.app ((g.smallEtaleDerivedPullback Λ).obj M)).app
          ((g.smallEtaleDerivedPullback Λ).obj N) ≫
        (f.smallEtaleDerivedPullback Λ).map (((g.derivedPullbackTensorIso Λ).hom.app M).app N) ≫
          (f.smallEtaleDerivedPullbackComp g).inv.app (((derivedTensor _).obj M).obj N) =
      ((derivedTensor _).map ((f.smallEtaleDerivedPullbackComp g).inv.app M)).app _ ≫
        ((derivedTensor _).obj _).map ((f.smallEtaleDerivedPullbackComp g).inv.app N) ≫
          (((f ≫ g).derivedPullbackTensorIso Λ).hom.app M).app N := by
  simp only [derivedPullbackTensorIso_hom, smallEtaleDerivedPullbackComp_inv]
  have : NatTrans.IsMonoidal (f.smallEtalePullbackComp g (ModuleCat.{u} Λ)).symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (f.smallEtalePullbackComp g (ModuleCat.{u} Λ)).inv)
  exact Functor.mapDerivedTensorComparison_comp _ _
    (f.smallEtalePullbackComp g (ModuleCat.{u} Λ)).symm M N

end AlgebraicGeometry.Scheme.Hom
