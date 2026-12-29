/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Adjunctions and the group-valued Yoneda functor

For an adjunction `L ⊣ R` of Cartesian monoidal categories with `R` monoidal,
`CategoryTheory.Adjunction.compYonedaGrpIso` identifies the points of the image of a group
object under `R` with its points after precomposition by `L.op`. This is natural in both
the group object and the test object. For the adjunction between postcomposition and
pullback in slice categories, this identifies points after base change with the
restriction of the original presheaf of groups.

The construction follows `CategoryTheory.Adjunction.compYonedaIso` in Mathlib by
Reid Barton, Johan Commelin and Bhavik Mehta, using the Tau Ceti contributors'
`CategoryTheory.Adjunction.homMulEquivOfMonObj` for the components. It generalizes their
comparison `CategoryTheory.Over.baseChangePointsIso` for an iterated slice.
-/

public section

namespace CategoryTheory.Adjunction

open CategoryTheory.Functor MonObj
open scoped CategoryTheory.MonObj Obj

universe v u w

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {D : Type w} [Category.{v} D] [CartesianMonoidalCategory D]
  {L : C ⥤ D} {R : D ⥤ C} [R.Monoidal]

/-- The presheaf of points of a group object mapped by a monoidal right adjoint is
isomorphic to the original presheaf precomposed with the opposite of the left adjoint. -/
def compYonedaGrpIso (adj : L ⊣ R) :
    R.mapGrp ⋙ yonedaGrp ≅ yonedaGrp ⋙ (whiskeringLeft _ _ _).obj L.op :=
  NatIso.ofComponents (fun G ↦
    NatIso.ofComponents
      (fun T ↦ MulEquiv.toGrpIso (adj.homMulEquivOfMonObj T.unop G.X).symm)
      (fun f ↦ by
        ext p
        exact (adj.homMulEquivOfMonObj_symm_apply (f.unop ≫ p)).trans <|
          (adj.homEquiv_naturality_left_symm f.unop p).trans <|
            congrArg (L.map f.unop ≫ ·) (adj.homMulEquivOfMonObj_symm_apply (P := G.X) p).symm))
    fun {G H} f ↦ by
      ext T p
      exact (adj.homMulEquivOfMonObj_symm_apply (P := H.X) (p ≫ R.map f.hom.hom)).trans <|
        (adj.homEquiv_naturality_right_symm p f.hom.hom).trans <|
          congrArg (· ≫ f.hom.hom) (adj.homMulEquivOfMonObj_symm_apply (P := G.X) p).symm

variable (adj : L ⊣ R)

/-- The forward map on points is inverse transposition. -/
@[simp↓]
theorem compYonedaGrpIso_hom_app_app_apply (G : Grp D) (T : Cᵒᵖ)
    (p : T.unop ⟶ (R.mapGrp.obj G).X) :
    (adj.compYonedaGrpIso.hom.app G).app T p = (adj.homEquiv T.unop G.X).symm p :=
  adj.homMulEquivOfMonObj_symm_apply p

/-- The inverse map on points is transposition. -/
@[simp↓]
theorem compYonedaGrpIso_inv_app_app_apply (G : Grp D) (T : Cᵒᵖ)
    (p : L.obj T.unop ⟶ G.X) :
    (adj.compYonedaGrpIso.inv.app G).app T p = adj.homEquiv T.unop G.X p :=
  adj.homMulEquivOfMonObj_apply p

end CategoryTheory.Adjunction
