/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Action
public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Map
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback.Assoc

/-!
# Morphisms of covers intertwine the actions on étale cohomology

Let `h ≫ p = p' ≫ g` be a commutative square of schemes, with `p : Y ⟶ X` and `p' : Y' ⟶ X'`,
and let `a : Y ⟶ Y` and `a' : Y' ⟶ Y'` be endomorphisms over `X` and over `X'` with
`a' ≫ h = h ≫ a`, that is `h ∘ a' = a ∘ h`. Then the map of covers
`h^♯ : Hⁿ(Y, p⁻¹ F) →+ Hⁿ(Y', p'⁻¹ g⁻¹ F)` intertwines the actions:
`a'^♮ ∘ h^♯ = h^♯ ∘ a^♮` (`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverAction_smallEtaleCoverMap`).

This is the general `CategoryTheory.Sheaf.H.coverAction_coverMap`, with the square comparison
`φ : a⁻¹ ⋙ h⁻¹ ≅ h⁻¹ ⋙ a'⁻¹` of `a' ≫ h = h ≫ a`. Its compatibility with the coefficient
isomorphisms of `a^♮`, `a'^♮` and `h^♯`
(`AlgebraicGeometry.Scheme.Hom.map_smallEtalePullbackOverIso_comp_smallEtalePullbackSquareIso`)
reduces, after writing every comparison through the diagonal `h ≫ p`, to three instances of the
associativity of inverse image (`sheafPullbackComp'_smallEtaleBaseChangeComp_assoc_app`).

## References

* A. J. de Jong and M. van der Put, *Étale cohomology of rigid analytic spaces*, Documenta Math.
  1 (1996), §3.6.
-/

public section

universe w u

open CategoryTheory Functor

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y X' Y' : Scheme.{u}} (p : Y ⟶ X) (p' : Y' ⟶ X') (g : X' ⟶ X) (h : Y' ⟶ Y)
  (w : h ≫ p = p' ≫ g) (a : Y ⟶ Y) (ha : a ≫ p = p) (a' : Y' ⟶ Y') (ha' : a' ≫ p' = p')
  (hh : a' ≫ h = h ≫ a)

/-- The coefficient isomorphisms of `a^♮`, `a'^♮` and `h^♯` are compatible with the square
comparison `φ : a⁻¹ ⋙ h⁻¹ ≅ h⁻¹ ⋙ a'⁻¹` of `a' ≫ h = h ≫ a`: the two identifications
`h⁻¹ a⁻¹ p⁻¹ F ≅ p'⁻¹ g⁻¹ F`, through `a⁻¹ p⁻¹ ≅ p⁻¹` and through `a'⁻¹ p'⁻¹ ≅ p'⁻¹`, agree. -/
@[reassoc]
theorem map_smallEtalePullbackOverIso_comp_smallEtalePullbackSquareIso (A : Type*) [Category* A]
    [(p.smallEtalePushforward A).IsRightAdjoint] [(p'.smallEtalePushforward A).IsRightAdjoint]
    [(g.smallEtalePushforward A).IsRightAdjoint] [(h.smallEtalePushforward A).IsRightAdjoint]
    [(a.smallEtalePushforward A).IsRightAdjoint] [(a'.smallEtalePushforward A).IsRightAdjoint]
    (F : Sheaf (smallEtaleTopology X) A) :
    (h.smallEtalePullback A).map ((p.smallEtalePullbackOverIso a ha A).hom.app F) ≫
        (g.smallEtalePullbackSquareIso p h p' A w).hom.app F =
      (h.smallEtalePullbackSquareIso a h a' A hh.symm).hom.app ((p.smallEtalePullback A).obj F) ≫
        (a'.smallEtalePullback A).map ((g.smallEtalePullbackSquareIso p h p' A w).hom.app F) ≫
          (p'.smallEtalePullbackOverIso a' ha' A).hom.app ((g.smallEtalePullback A).obj F) := by
  have := h.isRightAdjoint_smallEtalePushforward_comp a A
  have := h.isRightAdjoint_smallEtalePushforward_comp p A
  -- Write every comparison through the composition comparisons onto the diagonal `h ≫ p`.
  rw [smallEtalePullbackSquareIso_eq_sheafPullbackComp',
    smallEtalePullbackSquareIso_eq_sheafPullbackComp',
    smallEtalePullbackOverIso_eq_sheafPullbackComp',
    smallEtalePullbackOverIso_eq_sheafPullbackComp']
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.map_comp, Category.assoc]
  -- The rest is three instances of associativity. Left side, for `h, a, p`: it turns the
  -- comparisons along `a, p` and `h, p` into those along `h, a` and `h ≫ a, p`, and the
  -- common first factor cancels.
  rw [← sheafPullbackComp'_smallEtaleBaseChangeComp_assoc_app_assoc A h a p (h ≫ a) p (h ≫ p) rfl
    ha.symm (by rw [Category.assoc, ha]) rfl F]
  congr 1
  -- Square comparison of `hh`, for `a', h, p`: precompose with the comparison along `a', h`, and
  -- the next common factor cancels.
  rw [← cancel_epi ((sheafPullbackComp' (smallEtaleBaseChangeComp a' h (h ≫ a) hh.symm).symm A
    (smallEtaleTopology Y) (smallEtaleTopology Y') (smallEtaleTopology Y')).hom.app _),
    Iso.hom_inv_id_app_assoc,
    sheafPullbackComp'_smallEtaleBaseChangeComp_assoc_app_assoc A a' h p (h ≫ a) (h ≫ p) (h ≫ p)
      hh.symm rfl (by rw [Category.assoc, ha]) (by rw [w, ← Category.assoc, ha', ← w]) F]
  congr 1
  -- Right side, for `a', p', g`: postcompose with the comparison along `p', g`.
  rw [← cancel_mono ((sheafPullbackComp' (smallEtaleBaseChangeComp p' g (h ≫ p) w).symm A
    (smallEtaleTopology X) (smallEtaleTopology X') (smallEtaleTopology Y')).hom.app F)]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [sheafPullbackComp'_smallEtaleBaseChangeComp_assoc_app A a' p' g p' (h ≫ p) (h ≫ p) ha'.symm
      w w (by rw [w, ← Category.assoc, ha']) F,
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

noncomputable section

include hh in
/-- **Morphisms of covers intertwine the actions**: for a square `h ≫ p = p' ≫ g` and
endomorphisms `a` of `Y` over `X` and `a'` of `Y'` over `X'` with `h ∘ a' = a ∘ h`,
`a'^♮ ∘ h^♯ = h^♯ ∘ a^♮` on `Hⁿ(Y, p⁻¹ F) →+ Hⁿ(Y', p'⁻¹ g⁻¹ F)` (de Jong–van der Put, §3.6). -/
theorem smallEtaleCoverAction_smallEtaleCoverMap
    [HasExt.{w} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})]
    [HasExt.{w} (Sheaf (smallEtaleTopology Y') AddCommGrpCat.{u})]
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    p'.smallEtaleCoverAction a' ha' ((g.smallEtalePullback AddCommGrpCat.{u}).obj F) n
        (smallEtaleCoverMap p p' g h w F n x) =
      smallEtaleCoverMap p p' g h w F n (p.smallEtaleCoverAction a ha F n x) := by
  rw [smallEtaleCoverAction_eq_coverAction, smallEtaleCoverAction_eq_coverAction,
    smallEtaleCoverMap_eq_coverMap]
  exact Sheaf.H.coverAction_coverMap
    (φ := h.smallEtalePullbackSquareIso a h a' AddCommGrpCat.{u} hh.symm)
    (hφ := map_smallEtalePullbackOverIso_comp_smallEtalePullbackSquareIso p p' g h w a ha a' ha' hh
      AddCommGrpCat.{u}) ..

end

end AlgebraicGeometry.Scheme.Hom
