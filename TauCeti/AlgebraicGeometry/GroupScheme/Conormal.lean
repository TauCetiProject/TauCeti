/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Separated
public import TauCeti.AlgebraicGeometry.NormalCone.Pullback

/-!
# The conormal sheaf at the identity of a group scheme

For a group scheme over `S`, `isPullback_diagonal_one` identifies its relative diagonal with the
inverse image of the identity section under `(x, y) ↦ y⁻¹x`.

If the group scheme is flat, the conormal sheaf of the diagonal is thus the
pullback of the conormal sheaf of the identity section. This is the left-translation trivialization
of relative differentials in the conormal presentation.

## References

* [The Stacks Project, Tag 04R9](https://stacks.math.columbia.edu/tag/04R9).
* [The Stacks Project, Tag 047I](https://stacks.math.columbia.edu/tag/047I).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj

namespace TauCeti.GroupScheme

universe u

/-- The identity section of a group scheme is an immersion, as is every section. -/
instance isImmersion_one {S : Scheme.{u}} (G : Over S) [GrpObj G] : IsImmersion η[G].left :=
  have : IsImmersion (η[G].left ≫ G.hom) := by
    rw [show η[G].left ≫ G.hom = 𝟙 _ from Over.w η[G]]
    infer_instance
  .of_comp _ G.hom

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

end TauCeti.GroupScheme
