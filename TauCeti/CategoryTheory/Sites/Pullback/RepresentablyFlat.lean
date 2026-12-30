/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
import Mathlib.CategoryTheory.Sites.Limits
import TauCeti.CategoryTheory.Functor.KanExtension.Flat

/-!
# Left exactness of sheaf pullback along representably flat functors

The inverse image of sheaves along a continuous representably flat functor preserves finite
limits when the colimits computing the left Kan extension exist and are exact and sheafification
on the target site is left exact
(`CategoryTheory.Functor.preservesFiniteLimits_sheafPullback_of_representablyFlat`). Unlike
Mathlib's `CategoryTheory.Functor.sheafPullbackConstruction.preservesFiniteLimits`, this needs
neither sheafification on the source site nor left exactness of the left Kan extension as a
hypothesis: the latter follows from
`CategoryTheory.Functor.lanOp_preservesFiniteLimits_of_representablyFlat`.
-/

public section

open CategoryTheory CategoryTheory.Limits
universe u v u' v' w w'
namespace CategoryTheory.Functor
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
variable {A : Type w} [Category.{w'} A]

/-- The inverse image of sheaves along a continuous representably flat functor `F` preserves
finite limits, when the colimits computing the left Kan extension along `F` exist and are exact
and sheafification on the target site is left exact. -/
theorem preservesFiniteLimits_sheafPullback_of_representablyFlat (F : C ⥤ D) [RepresentablyFlat F]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) [F.IsContinuous J K]
    [∀ X : Dᵒᵖ, HasColimitsOfShape (CostructuredArrow F.op X) A] [HasFiniteLimits A]
    [∀ (X : Dᵒᵖ) [IsFiltered (CostructuredArrow F.op X)],
      HasExactColimitsOfShape (CostructuredArrow F.op X) A]
    [HasSheafify K A] :
    PreservesFiniteLimits (F.sheafPullback A J K) := by
  -- The inverse image is sheafification of the left Kan extension of the underlying presheaf.
  have := lanOp_preservesFiniteLimits_of_representablyFlat (A := A) F
  have : PreservesFiniteLimits (sheafPullbackConstruction.sheafPullback F A J K) :=
    comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_natIso (sheafPullbackConstruction.sheafPullbackIso F A J K).symm

end CategoryTheory.Functor
