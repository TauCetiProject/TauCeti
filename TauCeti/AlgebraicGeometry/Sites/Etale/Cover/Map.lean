/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Action
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback.Unit
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cover.Map

/-!
# Morphisms of covers act on étale cohomology

Let `p : Y ⟶ X` and `p' : Y' ⟶ X'` be morphisms of schemes and `g : X' ⟶ X`, `h : Y' ⟶ Y`
morphisms with `h ≫ p = p' ≫ g`. For an abelian sheaf `F` on the small étale site of `X`, the
square induces a map on étale cohomology

`h^♯ : Hⁿ(Y, p⁻¹ F) →+ Hⁿ(Y', p'⁻¹ g⁻¹ F)`,

the cohomology pullback along `h⁻¹` followed by the coefficient identification
`e_h : h⁻¹ p⁻¹ ≅ (h ≫ p)⁻¹ = (p' ≫ g)⁻¹ ≅ p'⁻¹ g⁻¹` (de Jong–van der Put, §3.6). This is
`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMap`, the instance on small étale sites of the
general construction `CategoryTheory.Sheaf.H.coverMap`, with `e_h` the square comparison
`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackSquareIso` of inverse images and the constant
sheaves identified through `smallEtalePullbackConstantSheafIso`. No fibre product is assumed.

The map is natural in `F` (`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMap_naturality`) and
commutes with the connecting homomorphisms of short exact sequences of sheaves on `X`
(`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMap_δ`). Equal top morphisms give the same map
(`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMap_congr`), and equal bottom morphisms the same map
up to the identification of their inverse images on coefficients
(`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMap_congr_base`). The identity square acts by the
identification `(𝟙 X)⁻¹ F ≅ F` on coefficients
(`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMap_id`), so `id^♯ = id` once `(𝟙 X)⁻¹` is
identified with the identity functor. More generally, over the identity of `X` the map of an
endomorphism `a : Y ⟶ Y` over `X`, the square `a ≫ p = p ≫ 𝟙 X`, is the action
`a^♮ = AlgebraicGeometry.Scheme.Hom.smallEtaleCoverAction` followed by the same identification
(`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMap_eq_map_smallEtaleCoverAction`): the
coefficient comparison of the square, composed with `(𝟙 X)⁻¹ ≅ 𝟭`, is `smallEtalePullbackOverIso`
(`smallEtalePullbackSquareIso_trans_isoWhiskerRight_smallEtalePullbackId`).

## References

* A. J. de Jong and M. van der Put, *Étale cohomology of rigid analytic spaces*, Documenta Math.
  1 (1996), §3.6.
-/

public section

universe w u

open CategoryTheory Limits Abelian

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y X' Y' : Scheme.{u}} (p : Y ⟶ X) (p' : Y' ⟶ X') (g : X' ⟶ X) (h : Y' ⟶ Y)
  (w : h ≫ p = p' ≫ g)
  [HasExt.{w} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf (smallEtaleTopology Y') AddCommGrpCat.{u})]

noncomputable section

omit [HasExt.{w} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf (smallEtaleTopology Y') AddCommGrpCat.{u})] in
/-- Over the identity of `X`, the coefficient comparison of the square `a ≫ p = p ≫ 𝟙 X`,
followed by the identification `(𝟙 X)⁻¹ ≅ 𝟭` of `smallEtalePullbackId`, is the comparison
`smallEtalePullbackOverIso p a ha : p⁻¹ ⋙ a⁻¹ ≅ p⁻¹` of `a^♮`. -/
theorem smallEtalePullbackSquareIso_trans_isoWhiskerRight_smallEtalePullbackId (a : Y ⟶ Y)
    (ha : a ≫ p = p) (A : Type*) [Category* A]
    [(p.smallEtalePushforward A).IsRightAdjoint] [(a.smallEtalePushforward A).IsRightAdjoint] :
    smallEtalePullbackSquareIso (𝟙 X) p a p A (ha.trans (Category.comp_id p).symm) ≪≫
        Functor.isoWhiskerRight (smallEtalePullbackId X A) (p.smallEtalePullback A) =
      p.smallEtalePullbackOverIso a ha A ≪≫
        (Functor.leftUnitor (p.smallEtalePullback A)).symm := by
  have := p.isRightAdjoint_smallEtalePushforward_comp (𝟙 X) A
  have := a.isRightAdjoint_smallEtalePushforward_comp p A
  have h₂ := congrArg Iso.symm (smallEtalePullbackComp_id_right A p)
  rw [Iso.symm_symm_eq] at h₂
  rw [smallEtalePullbackSquareIso_def, h₂, smallEtalePullbackOverIso_eq_sheafPullbackComp',
    sheafPullbackComp'_smallEtaleBaseChangeComp]
  refine Iso.ext ?_
  have hc : (smallEtalePullbackCongr (ha.trans (Category.comp_id p).symm) A).hom ≫
      (smallEtalePullbackCongr (Category.comp_id p).symm A).inv =
        (smallEtalePullbackCongr ha A).hom := by
    simp
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, reassoc_of% hc]

/-- **Morphisms of covers act on étale cohomology.** For a commutative square
`h ≫ p = p' ≫ g` of schemes and an abelian sheaf `F` on the small étale site of `X`, the map
`h^♯ : Hⁿ(Y, p⁻¹ F) →+ Hⁿ(Y', p'⁻¹ g⁻¹ F)`: the cohomology pullback along `h`, followed by the
identification `h⁻¹ p⁻¹ F ≅ p'⁻¹ g⁻¹ F` of `smallEtalePullbackSquareIso` (de Jong–van der Put,
§3.6). The constant sheaves `ℤ` are identified through `smallEtalePullbackConstantSheafIso`. -/
def smallEtaleCoverMap (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) (n : ℕ) :
    Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n →+
      Sheaf.H ((p'.smallEtalePullback AddCommGrpCat.{u}).obj
        ((g.smallEtalePullback AddCommGrpCat.{u}).obj F)) n :=
  Sheaf.H.coverMap (p.smallEtalePullback AddCommGrpCat.{u})
    (p.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} (AddCommGrpCat.of (ULift ℤ))).symm
    (p'.smallEtalePullback AddCommGrpCat.{u})
    (p'.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} (AddCommGrpCat.of (ULift ℤ))).symm
    (g.smallEtalePullback AddCommGrpCat.{u})
    (g.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} (AddCommGrpCat.of (ULift ℤ))).symm
    (h.smallEtalePullback AddCommGrpCat.{u})
    (g.smallEtalePullbackSquareIso p h p' AddCommGrpCat.{u} w) F n

/-- `h^♯` is the general map `CategoryTheory.Sheaf.H.coverMap` of the square of inverse images
with comparison `smallEtalePullbackSquareIso`. -/
lemma smallEtaleCoverMap_eq_coverMap (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})
    (n : ℕ) :
    smallEtaleCoverMap p p' g h w F n =
      Sheaf.H.coverMap (p.smallEtalePullback AddCommGrpCat.{u})
        (p.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} (AddCommGrpCat.of (ULift ℤ))).symm
        (p'.smallEtalePullback AddCommGrpCat.{u})
        (p'.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u}
          (AddCommGrpCat.of (ULift ℤ))).symm
        (g.smallEtalePullback AddCommGrpCat.{u})
        (g.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} (AddCommGrpCat.of (ULift ℤ))).symm
        (h.smallEtalePullback AddCommGrpCat.{u})
        (g.smallEtalePullbackSquareIso p h p' AddCommGrpCat.{u} w) F n :=
  (rfl)

/-- `h^♯` is natural in the coefficient sheaf on `X`. -/
theorem smallEtaleCoverMap_naturality {F₁ F₂ : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}}
    (f : F₁ ⟶ F₂) {n : ℕ} (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F₁) n) :
    smallEtaleCoverMap p p' g h w F₂ n
        (Sheaf.H.map ((p.smallEtalePullback AddCommGrpCat.{u}).map f) n x) =
      Sheaf.H.map ((p'.smallEtalePullback AddCommGrpCat.{u}).map
          ((g.smallEtalePullback AddCommGrpCat.{u}).map f)) n
        (smallEtaleCoverMap p p' g h w F₁ n x) :=
  Sheaf.H.coverMap_naturality _ _ _ _ _ _ _ _ f x

/-- Equal top morphisms `h₁ = h₂` of two squares with the same other sides have the same map of
covers. -/
theorem smallEtaleCoverMap_congr {g : X' ⟶ X} {h₁ h₂ : Y' ⟶ Y} (hh : h₁ = h₂)
    (w₁ : h₁ ≫ p = p' ≫ g) (w₂ : h₂ ≫ p = p' ≫ g)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) (n : ℕ) :
    smallEtaleCoverMap p p' g h₁ w₁ F n = smallEtaleCoverMap p p' g h₂ w₂ F n := by
  subst hh
  rfl

/-- Replacing the bottom morphism `g₁` of a square by an equal morphism `g₂` changes the map of
covers by the identification `g₁⁻¹ F ≅ g₂⁻¹ F` on coefficients. -/
theorem smallEtaleCoverMap_congr_base {g₁ g₂ : X' ⟶ X} (h : Y' ⟶ Y) (hg : g₁ = g₂)
    (w₁ : h ≫ p = p' ≫ g₁) (w₂ : h ≫ p = p' ≫ g₂)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleCoverMap p p' g₂ h w₂ F n x =
      Sheaf.H.map ((p'.smallEtalePullback AddCommGrpCat.{u}).map
        ((smallEtalePullbackCongr hg AddCommGrpCat.{u}).hom.app F)) n
        (smallEtaleCoverMap p p' g₁ h w₁ F n x) := by
  subst hg
  simp

/-- `h^♯` commutes with the connecting homomorphisms of a short exact sequence of abelian sheaves
on `X`, pulled back to `Y` and to `Y'`. -/
theorem smallEtaleCoverMap_δ
    {S : ShortComplex (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})} (hS : S.ShortExact)
    (n₀ n₁ : ℕ) (hn : n₀ + 1 = n₁)
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj S.X₃) n₀) :
    smallEtaleCoverMap p p' g h w S.X₁ n₁
        (Sheaf.H.δ (hS.map_of_exact (p.smallEtalePullback AddCommGrpCat.{u})) n₀ n₁ hn x) =
      Sheaf.H.δ (hS.map_of_exact (g.smallEtalePullback AddCommGrpCat.{u} ⋙
          p'.smallEtalePullback AddCommGrpCat.{u})) n₀ n₁ hn
        (smallEtaleCoverMap p p' g h w S.X₃ n₀ x) :=
  Sheaf.H.coverMap_δ _ _ _ _ _ _ _ _ _ _ n₀ n₁ hn x

/-- **For `g = 𝟙 X`, the map of a cover endomorphism is `a^♮`.** For `a : Y ⟶ Y` over `X`, the
map `a^♯ : Hⁿ(Y, p⁻¹ F) →+ Hⁿ(Y, p⁻¹ (𝟙 X)⁻¹ F)` of the square `a ≫ p = p ≫ 𝟙 X` is
`a^♮ : Hⁿ(Y, p⁻¹ F) →+ Hⁿ(Y, p⁻¹ F)` followed by the identification `F ≅ (𝟙 X)⁻¹ F` of
`smallEtalePullbackId` on coefficients. -/
theorem smallEtaleCoverMap_eq_map_smallEtaleCoverAction (a : Y ⟶ Y) (ha : a ≫ p = p)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleCoverMap p p (𝟙 X) a (ha.trans (Category.comp_id p).symm) F n x =
      Sheaf.H.map ((p.smallEtalePullback AddCommGrpCat.{u}).map
        ((smallEtalePullbackId X AddCommGrpCat.{u}).inv.app F)) n
        (p.smallEtaleCoverAction a ha F n x) := by
  let P := p.smallEtalePullback AddCommGrpCat.{u}
  let ψ := smallEtalePullbackId X AddCommGrpCat.{u}
  let M := AddCommGrpCat.of (ULift.{u} ℤ)
  have hεG : (smallEtalePullbackConstantSheafIso (𝟙 X) AddCommGrpCat.{u} M).symm ≪≫
      ψ.app ((constantSheaf (smallEtaleTopology X) AddCommGrpCat.{u}).obj M) = Iso.refl _ := by
    rw [smallEtalePullbackConstantSheafIso_id, Iso.symm_self_id]
  have key := Sheaf.H.coverMap_congr_base P
    (p.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} M).symm P
    (p.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} M).symm
    (smallEtalePullback (𝟙 X) AddCommGrpCat.{u})
    (smallEtalePullbackConstantSheafIso (𝟙 X) AddCommGrpCat.{u} M).symm
    (a.smallEtalePullback AddCommGrpCat.{u})
    (smallEtalePullbackSquareIso (𝟙 X) p a p AddCommGrpCat.{u}
      (ha.trans (Category.comp_id p).symm)) ψ F x
  rw [hεG, smallEtalePullbackSquareIso_trans_isoWhiskerRight_smallEtalePullbackId p a ha _,
    ← Sheaf.H.coverAction_eq_coverMap, ← smallEtaleCoverAction_eq_coverAction] at key
  rw [key, smallEtaleCoverMap_eq_coverMap, ← Sheaf.H.map_comp_apply, ← Functor.map_comp,
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Sheaf.H.map_id_apply]

/-- **The identity square acts by the identity**, up to the identification `(𝟙 X)⁻¹ F ≅ F` of
`smallEtalePullbackId`: for `g = 𝟙 X`, `h = 𝟙 Y` and `p' = p`, the map
`Hⁿ(Y, p⁻¹ F) →+ Hⁿ(Y, p⁻¹ (𝟙 X)⁻¹ F)` is induced by `F ≅ (𝟙 X)⁻¹ F` on coefficients. -/
theorem smallEtaleCoverMap_id (w : 𝟙 Y ≫ p = p ≫ 𝟙 X)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleCoverMap p p (𝟙 X) (𝟙 Y) w F n x =
      Sheaf.H.map ((p.smallEtalePullback AddCommGrpCat.{u}).map
        ((smallEtalePullbackId X AddCommGrpCat.{u}).inv.app F)) n x := by
  rw [smallEtaleCoverMap_eq_map_smallEtaleCoverAction p (𝟙 Y) (Category.id_comp p),
    smallEtaleCoverAction_id, AddMonoidHom.id_apply]

end

end AlgebraicGeometry.Scheme.Hom
