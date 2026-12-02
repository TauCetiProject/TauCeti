/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback.Unit

/-!
# Associativity for inverse image on the small étale site

The composition comparisons of inverse images on small étale sites along arbitrary factorizations,
`Functor.sheafPullbackComp' (smallEtaleBaseChangeComp f g fg hfg).symm`, satisfy the associativity
law of a pseudofunctor: for `W --f--> X --g--> Y --k--> Z` and factorizations `fg = f ≫ g`,
`gk = g ≫ k`, `fgk = fg ≫ k = f ≫ gk`, the two identifications `k⁻¹ ⋙ g⁻¹ ⋙ f⁻¹ ≅ fgk⁻¹` agree.
It is `Functor.sheafPullbackComp'_assoc` applied to the associativity
`smallEtaleBaseChangeComp_associativity` of small étale base change. The square comparison
`smallEtalePullbackSquareIso` of a commutative square is the composite of two such comparisons
along the common diagonal.

## Main results

* `AlgebraicGeometry.Scheme.Hom.sheafPullbackComp'_smallEtaleBaseChangeComp_assoc_app`: the
  associativity law, on components.
* `AlgebraicGeometry.Scheme.Hom.smallEtalePullbackSquareIso_eq_sheafPullbackComp'`: the square
  comparison through the diagonal of the square.
-/

public section

universe u

open CategoryTheory Functor

namespace AlgebraicGeometry.Scheme.Hom

variable (A : Type*) [Category* A]

/-- **Associativity of inverse image**, on components. For `W --f--> X --g--> Y --k--> Z` and
factorizations `fg = f ≫ g`, `gk = g ≫ k` and `fgk = fg ≫ k = f ≫ gk`, the identifications
`f⁻¹ g⁻¹ k⁻¹ F ≅ fg⁻¹ k⁻¹ F ≅ fgk⁻¹ F` and `f⁻¹ g⁻¹ k⁻¹ F ≅ f⁻¹ gk⁻¹ F ≅ fgk⁻¹ F` agree. -/
@[reassoc]
theorem sheafPullbackComp'_smallEtaleBaseChangeComp_assoc_app {W X Y Z : Scheme.{u}}
    (f : W ⟶ X) (g : X ⟶ Y) (k : Y ⟶ Z) (fg : W ⟶ Y) (gk : X ⟶ Z) (fgk : W ⟶ Z)
    (hfg : fg = f ≫ g) (hgk : gk = g ≫ k) (hfgk : fgk = fg ≫ k) (hfgk' : fgk = f ≫ gk)
    [(f.smallEtalePushforward A).IsRightAdjoint] [(g.smallEtalePushforward A).IsRightAdjoint]
    [(k.smallEtalePushforward A).IsRightAdjoint] [(fg.smallEtalePushforward A).IsRightAdjoint]
    [(gk.smallEtalePushforward A).IsRightAdjoint] [(fgk.smallEtalePushforward A).IsRightAdjoint]
    (F : Sheaf (smallEtaleTopology Z) A) :
    (sheafPullbackComp' (smallEtaleBaseChangeComp f g fg hfg).symm A _ _ _).hom.app
        ((k.smallEtalePullback A).obj F) ≫
        (sheafPullbackComp' (smallEtaleBaseChangeComp fg k fgk hfgk).symm A _ _ _).hom.app F =
      (f.smallEtalePullback A).map
          ((sheafPullbackComp' (smallEtaleBaseChangeComp g k gk hgk).symm A _ _ _).hom.app F) ≫
        (sheafPullbackComp' (smallEtaleBaseChangeComp f gk fgk hfgk').symm A _ _ _).hom.app F := by
  have hc := sheafPullbackComp'_assoc (smallEtaleBaseChangeComp g k gk hgk).symm
    (smallEtaleBaseChangeComp f g fg hfg).symm (smallEtaleBaseChangeComp f gk fgk hfgk').symm
    (smallEtaleBaseChangeComp fg k fgk hfgk).symm A (smallEtaleTopology Z)
    (smallEtaleTopology Y) (smallEtaleTopology X) (smallEtaleTopology W)
    (smallEtaleBaseChangeComp_associativity f g k fg gk fgk hfg hgk hfgk hfgk')
  have := congrArg (fun e ↦ e.hom.app F) hc
  simpa using this

/-- The square comparison `g⁻¹ ⋙ f'⁻¹ ≅ f⁻¹ ⋙ g'⁻¹` of a commutative square `f' ≫ g = g' ≫ f`
is the composite of the composition comparisons along `f' ≫ g` and along `g' ≫ f`, both onto the
inverse image along the diagonal `f' ≫ g`. -/
theorem smallEtalePullbackSquareIso_eq_sheafPullbackComp' {X Y X' Y' : Scheme.{u}}
    (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    [(f.smallEtalePushforward A).IsRightAdjoint] [(f'.smallEtalePushforward A).IsRightAdjoint]
    [(g.smallEtalePushforward A).IsRightAdjoint] [(g'.smallEtalePushforward A).IsRightAdjoint]
    (h : f' ≫ g = g' ≫ f) :
    have := f'.isRightAdjoint_smallEtalePushforward_comp g A
    f.smallEtalePullbackSquareIso g f' g' A h =
      sheafPullbackComp' (smallEtaleBaseChangeComp f' g).symm A _ _ _ ≪≫
        (sheafPullbackComp' (smallEtaleBaseChangeComp g' f (f' ≫ g) h).symm A _ _ _).symm := by
  intro _
  have := g'.isRightAdjoint_smallEtalePushforward_comp f A
  rw [smallEtalePullbackSquareIso_def, sheafPullbackComp'_smallEtaleBaseChangeComp,
    sheafPullbackComp'_smallEtaleBaseChangeComp]
  ext1
  simp

end AlgebraicGeometry.Scheme.Hom
