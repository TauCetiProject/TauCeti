/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Action
public import TauCeti.AlgebraicGeometry.Sites.Etale.Monoidal.Pullback

/-!
# Endomorphisms of a cover and tensor products of étale sheaves

Let `p : Y ⟶ X` be a morphism of schemes, `a` an endomorphism of `Y` over `X` and `Λ` a commutative
ring. The identification `p⁻¹ ⋙ a⁻¹ ≅ p⁻¹` of inverse images of étale sheaves of `Λ`-modules
(`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackOverIso`) is compatible with tensor products and
their units.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.isMonoidal_smallEtalePullbackOverIso_hom`: this identification is
  monoidal.
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (Λ : Type u) [CommRing Λ] (p : Y ⟶ X)

/-- The identification `p⁻¹ ⋙ a⁻¹ ≅ p⁻¹` of inverse images of étale sheaves of `Λ`-modules, for an
endomorphism `a` of `Y` over `X`, is monoidal. -/
instance isMonoidal_smallEtalePullbackOverIso_hom (a : Y ⟶ Y) (ha : a ≫ p = p) :
    NatTrans.IsMonoidal (p.smallEtalePullbackOverIso a ha (ModuleCat.{u} Λ)).hom := by
  have : NatTrans.IsMonoidal (p.smallEtalePullbackOverIso a ha (ModuleCat.{u} Λ)).symm.hom := by
    rw [smallEtalePullbackOverIso_eq_sheafPullbackComp']
    exact .of_oplax _ (Functor.sheafPullbackComp'_inv_app_tensorUnit_comp_η _ _ _ _ _)
      (Functor.sheafPullbackComp'_inv_app_tensor_comp_δ _ _ _ _ _)
  exact inferInstanceAs (NatTrans.IsMonoidal
    (p.smallEtalePullbackOverIso a ha (ModuleCat.{u} Λ)).symm.inv)

end AlgebraicGeometry.Scheme.Hom
