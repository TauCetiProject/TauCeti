/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Image
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
import TauCeti.AlgebraicGeometry.Curves.Morphism
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.IntersectionNumber.ProjectionFormula

/-!
# Intersection numbers along maps from curves

A map from a proper integral curve contributes zero to the intersection pairing if it
contracts the curve to a point. Otherwise the pairing is the intersection on the
scheme-theoretic image multiplied by the degree of the map onto that image.

## References

* Adapted from QPainleve (Apache-2.0),
  [IntersectionNumber/CurveImage](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IntersectionNumber/CurveImage.lean).
-/

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable (k : Type u) [Field k] {C Y : Scheme.{u}} [C.Over (Spec (.of k))]

/-- An intersection number along a morphism whose scheme-theoretic image has at most one
point is zero. -/
theorem intersectionNumber_eq_zero_of_subsingleton_image (i : C ⟶ Y)
    (hi : Subsingleton i.image) (a : LineBundleClass Y) : intersectionNumber k i a = 0 := by
  rcases isEmpty_or_nonempty C with h | h
  · exact intersectionNumber_eq_zero_of_isEmpty k i a
  · obtain ⟨c⟩ := h
    exact intersectionNumber_eq_zero_of_eq_comp k i i.toImage i.imageι
      i.toImage_imageι.symm (t := i.toImage c) (fun y ↦ specializes_of_eq (hi.elim y _)) a

/-- The intersection number along a nonconstant map from a proper integral curve is the
intersection number on its image multiplied by the function-field degree over the image. -/
theorem intersectionNumber_eq_finrank_mul_of_not_subsingleton_image [C.IsCurveOver k]
    [Y.Over (Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] (i : C ⟶ Y) [i.IsOver (Spec (.of k))]
    (hi : ¬ Subsingleton i.image) (a : LineBundleClass Y) :
    intersectionNumber k i a =
      Module.finrank i.toImage.functionFieldMap.hom.fieldRange C.functionField *
        intersectionNumber k i.imageι a := by
  have : i.image.IsCurveOver k := i.isCurveOver_image_of_not_subsingleton hi
  have : i.toImage.IsOver (Spec (.of k)) := ⟨by
    rw [Scheme.IdealSheafData.over_eq_subschemeι_comp, ← Category.assoc, i.toImage_imageι,
      comp_over]⟩
  have : IsFinite i.toImage := i.toImage.isFinite_of_isDominant_of_isCurveOver (k := k)
  have : RelativeDimensionLE 1 (i.image ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  simpa only [intersectionNumber_pullback, Category.id_comp] using
    intersectionNumber_pullback_of_isDominant k i.toImage i.imageι i
      (ι' := 𝟙 C) (by simp) a

end TauCeti.AlgebraicGeometry.LineBundleClass
