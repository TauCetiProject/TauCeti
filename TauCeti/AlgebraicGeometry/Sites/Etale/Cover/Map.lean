/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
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
(`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMap_δ`).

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

end

end AlgebraicGeometry.Scheme.Hom
