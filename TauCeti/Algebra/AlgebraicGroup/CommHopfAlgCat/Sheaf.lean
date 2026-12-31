/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Sites.Canonical
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda

/-!
# Subcanonical descent for lifted groups of points

The points of a commutative Hopf algebra, lifted to any universe at least as large, form a sheaf
for every subcanonical topology on the affine site.
-/

public section

open CategoryTheory

universe u v w

open TauCeti

namespace CategoryTheory.GrothendieckTopology

variable {R : Type u} [CommRing R]

/-- For any subcanonical topology on the affine site over a commutative ring, a presheaf
isomorphic to the group of points of a commutative Hopf algebra with values lifted to
any universe at least as large is a sheaf. -/
theorem isSheaf_of_pointsFunctorIso (J : GrothendieckTopology (CommAlgCat.{v} R)ᵒᵖ)
    [J.Subcanonical]
    {F : CommAlgCat.{v} R ⥤ GrpCat.{max v w}}
    {B : CommHopfAlgCat.{v} R}
    (e : HopfAlgebra.pointsFunctor (R := R) (H := B) ⋙ GrpCat.uliftFunctor.{w, v} ≅ F) :
    Presheaf.IsSheaf J (unopUnop (CommAlgCat.{v} R) ⋙ F) := by
  apply (Presheaf.isSheaf_of_iso_iff (Functor.isoWhiskerLeft _ e)).mp
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget GrpCat.{max v w})
  -- Reassociate the lifts of the group-valued points before forgetting.
  change Presheaf.IsSheaf J (HopfAlgebra.pointsGroupPresheaf B ⋙
    GrpCat.uliftFunctor.{w, v} ⋙ forget GrpCat.{max v w})
  rw [_root_.CommHopfAlgCat.pointsGroupPresheaf_ulift_forget_eq_pointsPresheaf_ulift,
    isSheaf_iff_isSheaf_of_type, Presieve.isSheaf_comp_uliftFunctor_iff]
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (HopfAlgebra.pointsPresheaf B)

end CategoryTheory.GrothendieckTopology
