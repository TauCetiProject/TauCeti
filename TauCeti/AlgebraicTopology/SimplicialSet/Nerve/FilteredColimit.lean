/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Coskeletal
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.EssImage
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# The nerve commutes with filtered colimits of categories

The nerve functor `nerveFunctor : Cat ⥤ SSet` creates filtered colimits
(`CategoryTheory.nerveFunctor.createsColimitsOfShape`), and hence preserves them
(`CategoryTheory.nerveFunctor.preservesFilteredColimitsOfSize`). So for a small filtered diagram
`F` of small categories (Mathlib provides colimits in `Cat`), Mathlib's
`preservesColimitIso nerveFunctor F : nerveFunctor.obj (colimit F) ≅ colimit (F ⋙ nerveFunctor)`
identifies the nerve of the colimit with the colimit of the nerves, compatibly with every stage
inclusion. Since colimits of simplicial sets are computed degreewise, in each degree `n` the
strings of `n` composable arrows of the colimit category are the filtered colimit of the strings
of `n` composable arrows of the stages.

The proof does not describe filtered colimits of categories directly. A colimit of the nerves
in `SSet` is strict Segal, since a finite string of arrows and the equations it satisfies occur at
a common stage of the filtered diagram (`SSet.IsStrictSegal.of_isColimit`). A strict Segal
simplicial set is the nerve of a category (`SSet.mem_essImage_nerveFunctor_iff`), and since the
nerve is fully faithful it then creates the colimit.

## Main results

* `CategoryTheory.nerveFunctor.createsColimitsOfShape`: the nerve creates colimits of filtered
  diagrams of categories, of any size. In particular it preserves the colimit of a filtered
  diagram `F` whenever `F ⋙ nerveFunctor` has a colimit.
* `CategoryTheory.nerveFunctor.preservesFilteredColimitsOfSize`: the nerve preserves filtered
  colimits indexed by categories whose objects live in a universe at most that of the categories.
* `CategoryTheory.Nerve.nerveFunctor₂.preservesFilteredColimitsOfSize`: the same for the
  2-truncated nerve.
* `CategoryTheory.Cat.nonempty_isColimit_of_arrow`: a cocone over a filtered diagram of small
  categories is a colimit cocone if it is one on arrows.

## References

* D. Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in Math.
  341, Springer, 1973, §1, p. 92.
-/

public section

open CategoryTheory Limits

universe w w' u

namespace CategoryTheory.nerveFunctor

/-- The nerve functor creates colimits of filtered (or empty) diagrams of categories. -/
noncomputable instance createsColimitsOfShape {J : Type w} [Category.{w'} J]
    [IsFilteredOrEmpty J] : CreatesColimitsOfShape J nerveFunctor.{u, u} where
  CreatesColimit {F} :=
    { lifts c t :=
        have : ∀ j, ((F ⋙ nerveFunctor).obj j).IsStrictSegal :=
          fun j ↦ Nerve.isStrictSegal (F.obj j)
        have h := SSet.mem_essImage_nerveFunctor_iff.2 (SSet.IsStrictSegal.of_isColimit t)
        (createsColimitOfFullyFaithfulOfIso' t h.witness h.getIso).lifts c t }

/-- The nerve functor preserves filtered colimits indexed by categories whose objects live in a
universe at most that of the categories. -/
instance preservesFilteredColimitsOfSize [UnivLE.{w, u}] :
    PreservesFilteredColimitsOfSize.{w', w} nerveFunctor.{u, u} where
  preserves_filtered_colimits _ _ _ := inferInstance

end CategoryTheory.nerveFunctor

/-- **Filtered colimits of categories are detected on arrows.** Let `c` be a cocone over a filtered
(or empty) diagram `D` of small categories. If every arrow of `c.pt` is the image of an arrow of a
stage, and two arrows of a stage with the same image in `c.pt` have the same image in a later stage,
then `c` is a colimit cocone. -/
theorem CategoryTheory.Cat.nonempty_isColimit_of_arrow {J : Type w} [Category.{w'} J]
    [UnivLE.{w, u}] [IsFilteredOrEmpty J] {D : J ⥤ Cat.{u, u}} {c : Cocone D}
    (hsurj : ∀ f : Arrow c.pt, ∃ (j : J) (g : Arrow (D.obj j)),
      (c.ι.app j).toFunctor.mapArrow.obj g = f)
    (hinj : ∀ (j : J) (f g : Arrow (D.obj j)),
      (c.ι.app j).toFunctor.mapArrow.obj f = (c.ι.app j).toFunctor.mapArrow.obj g →
        ∃ (k : J) (φ : j ⟶ k),
          (D.map φ).toFunctor.mapArrow.obj f = (D.map φ).toFunctor.mapArrow.obj g) :
    Nonempty (IsColimit c) := by
  have (j : J) : ((D ⋙ nerveFunctor).obj j).IsStrictSegal := Nerve.isStrictSegal (D.obj j)
  have : (nerveFunctor.mapCocone c).pt.IsStrictSegal := Nerve.isStrictSegal c.pt
  -- The edges of the nerve of a category are its arrows, by `ComposableArrows.arrowEquiv`, under
  -- which the nerve of a functor acts on edges as the functor on arrows, by definition.
  refine (SSet.IsStrictSegal.nonempty_isColimit_of_evaluation_one
    (Types.FilteredColimit.isColimitOf' _ _ (fun x ↦ ?_) fun j x y h ↦ ?_)).map
      fun h ↦ isColimitOfReflects nerveFunctor h
  · obtain ⟨j, g, hg⟩ := hsurj (ComposableArrows.arrowEquiv x)
    exact ⟨j, ComposableArrows.arrowEquiv.symm g, ComposableArrows.arrowEquiv.injective hg.symm⟩
  · obtain ⟨k, φ, hφ⟩ := hinj j (ComposableArrows.arrowEquiv x) (ComposableArrows.arrowEquiv y)
      (congrArg ComposableArrows.arrowEquiv h)
    exact ⟨k, φ, ComposableArrows.arrowEquiv.injective hφ⟩

namespace CategoryTheory.Nerve.nerveFunctor₂

/-- The 2-truncated nerve functor preserves filtered colimits indexed by categories whose objects
live in a universe at most that of the categories. -/
instance preservesFilteredColimitsOfSize [UnivLE.{w, u}] :
    PreservesFilteredColimitsOfSize.{w', w} nerveFunctor₂.{u, u} where
  preserves_filtered_colimits _ _ _ := by
    -- The 2-truncated nerve is the nerve followed by restriction to a full subcategory.
    unfold nerveFunctor₂ SSet.truncation SimplicialObject.truncation
    infer_instance

end CategoryTheory.Nerve.nerveFunctor₂
