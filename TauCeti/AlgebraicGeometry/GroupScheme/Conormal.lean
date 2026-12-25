/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Separated
public import TauCeti.AlgebraicGeometry.NormalCone.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Section

/-!
# The conormal sheaf at the identity of a group scheme

For a group scheme over `S`, `isPullback_diagonal_one` identifies its relative diagonal with the
inverse image of the identity section under `(x, y) ↦ y⁻¹x`.

If the group scheme is flat, the conormal sheaf of the diagonal is thus the
pullback of the conormal sheaf of the identity section. This is the left-translation trivialization
of relative differentials in the conormal presentation.

Over an affine base `Spec R`, the conormal sheaf of the identity section `e` is the cotangent space
`e^* Ω_{G/R}` at the identity (`AlgebraicGeometry.Scheme.Hom.isIso_conormalMap`). For a flat group
scheme whose identity section is a closed immersion, for instance a separated one, the conormal
sheaf of the diagonal is therefore `π^* e^* Ω_{G/R}`, where `π : G ⟶ Spec R` is the structure
morphism (`TauCeti.GroupScheme.conormalDiagonalIsoPullbackPullbackRelativeDifferentials`).

## References

* [The Stacks Project, Tag 04R9](https://stacks.math.columbia.edu/tag/04R9).
* [The Stacks Project, Tag 047I](https://stacks.math.columbia.edu/tag/047I).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj

namespace TauCeti.GroupScheme

universe u

/-- The difference map `(x, y) ↦ y⁻¹x` of a flat group scheme is flat. -/
instance flat_leftTranslationProd_inv_fst {S : Scheme.{u}} (G : Over S) [GrpObj G]
    [Flat G.hom] : Flat ((leftTranslationProd (𝟙 G)).inv ≫ fst G G).left := by
  rw [Over.comp_left, Over.fst_left]
  have : IsIso (leftTranslationProd (𝟙 G)).inv.left := by
    rw [← Over.forget_map]
    infer_instance
  infer_instance

/-- For a flat group scheme over `S`, the conormal sheaf of its relative diagonal is
the pullback of the conormal sheaf of its identity section along the structure morphism. -/
def conormalDiagonalIsoPullbackOne {S : Scheme.{u}} (G : Over S) [GrpObj G]
    [Flat G.hom] :
    (pullback.diagonal G.hom).conormal.obj ≅
      (Scheme.Modules.pullback G.hom).obj η[G].left.conormal.obj :=
  (asIso (η[G].left.conormalPullbackHom (isPullback_diagonal_one G))).symm

/-- The inverse is the flat base-change comparison for the identity section along the
difference map. -/
@[simp]
theorem conormalDiagonalIsoPullbackOne_inv {S : Scheme.{u}} (G : Over S) [GrpObj G]
    [Flat G.hom] :
    (conormalDiagonalIsoPullbackOne G).inv =
      η[G].left.conormalPullbackHom (isPullback_diagonal_one G) :=
  (rfl)

/-- **The conormal sheaf of the diagonal of a group scheme over `Spec R`.** For a flat group
scheme `X` over `Spec R` whose identity section `e` is a closed immersion, for instance a separated
one, the conormal sheaf of the relative diagonal is `π^* e^* Ω_{X/R}`, the pullback along the
structure morphism `π : X ⟶ Spec R` of the cotangent space at the identity. -/
def conormalDiagonalIsoPullbackPullbackRelativeDifferentials (R : Type u) [CommRing R]
    (X : Scheme.{u}) [X.Over (Spec (.of R))] [GrpObj (X.asOver (Spec (.of R)))]
    [Flat (X ↘ Spec (.of R))] [IsClosedImmersion η[X.asOver (Spec (.of R))].left] :
    (pullback.diagonal (X ↘ Spec (.of R))).conormal.obj ≅
      (Scheme.Modules.pullback (X ↘ Spec (.of R))).obj
        ((Scheme.Modules.pullback η[X.asOver (Spec (.of R))].left).obj
          (X.relativeDifferentials R)) :=
  -- `(X.asOver S).hom` is `X ↘ S` only up to unfolding the category instance of `Over S`, so
  -- `OverClass.asOver_hom` does not rewrite it and instance search does not see through it.
  have : Flat (X.asOver (Spec (.of R))).hom := inferInstanceAs (Flat (X ↘ Spec (.of R)))
  -- The identity section is a section: its composite with the structure morphism is the
  -- structure morphism of the terminal object `𝟙_ (Over (Spec R))`, the identity.
  have : IsIso (η[X.asOver (Spec (.of R))].left ≫ X ↘ Spec (.of R)) := by
    rw [← OverClass.asOver_hom, Over.w, Over.tensorUnit_hom]
    -- This `𝟙` carries the category instance of the base of `Over`, as for `Flat` above, so
    -- instance search does not find `IsIso`; `IsIso.id` unifies up to that unfolding.
    exact IsIso.id _
  -- `isIso_conormalMap` reads the structure morphism of the source of `η.left` as that of
  -- `(X.asOver _).left`, which instance search does not unfold to `X ↘ Spec R`.
  have : Etale (η[X.asOver (Spec (.of R))].left ≫ (X.asOver (Spec (.of R))).left ↘ Spec (.of R)) :=
    inferInstanceAs (Etale (η[X.asOver (Spec (.of R))].left ≫ X ↘ Spec (.of R)))
  have : IsIso (η[X.asOver (Spec (.of R))].left.conormalMap R) :=
    η[X.asOver (Spec (.of R))].left.isIso_conormalMap R
  -- `(asIso _ :)` is elaborated, like the instance above, in the category of sheaves of modules
  -- containing the source of `conormalMap`, rather than in the `Scheme.Modules` expected here.
  conormalDiagonalIsoPullbackOne (X.asOver (Spec (.of R))) ≪≫
    (Scheme.Modules.pullback (X ↘ Spec (.of R))).mapIso
      (asIso (η[X.asOver (Spec (.of R))].left.conormalMap R) :)

/-- The isomorphism `C_Δ ≅ π^* e^* Ω_{X/R}` is the conormal comparison of the diagonal with the
identity section, followed by the pullback of the conormal map of the identity section. -/
theorem conormalDiagonalIsoPullbackPullbackRelativeDifferentials_hom (R : Type u) [CommRing R]
    (X : Scheme.{u}) [X.Over (Spec (.of R))] [GrpObj (X.asOver (Spec (.of R)))]
    [Flat (X ↘ Spec (.of R))] [IsClosedImmersion η[X.asOver (Spec (.of R))].left] :
    (conormalDiagonalIsoPullbackPullbackRelativeDifferentials R X).hom =
      -- Flatness of `X ↘ Spec R` is transported to `(X.asOver (Spec R)).hom` as in the definition.
      haveI : Flat (X.asOver (Spec (.of R))).hom := inferInstanceAs (Flat (X ↘ Spec (.of R)))
      (conormalDiagonalIsoPullbackOne (X.asOver (Spec (.of R)))).hom ≫
        (Scheme.Modules.pullback (X ↘ Spec (.of R))).map
          (η[X.asOver (Spec (.of R))].left.conormalMap R) :=
  (rfl)

end TauCeti.GroupScheme
