/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.TopDimension
public import TauCeti.AlgebraicGeometry.Curves.Image.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
import TauCeti.AlgebraicGeometry.Curves.Morphism
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.IntersectionNumber.ProjectionFormula
import TauCeti.AlgebraicGeometry.Scheme.ConstantOnClosed

/-!
# Intersection numbers along maps from curves

A map from a proper integral curve contributes zero to the intersection pairing if it
contracts the curve to a point. Otherwise the pairing is the intersection on the
scheme-theoretic image multiplied by the degree of the map onto that image. In particular, for a
map over `k` to a scheme separated and locally of finite type over `k`, a class that is positive
along the map is positive on the image (`LineBundleClass.intersectionNumber_imageι_pos`).
For reduced point closures, these formulas use height zero for the contracted case and
the residue degree at the generic point for the curve-to-curve case.

## References

* W. Fulton, *Intersection Theory*, Proposition 2.5 (c), the projection formula.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 9.2.
* Adapted from QPainleve (Apache-2.0),
  [IntersectionNumber/CurveImage](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IntersectionNumber/CurveImage.lean).
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order
open AlgebraicGeometry.Scheme.IdealSheafData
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
  have : IsFinite i.toImage := i.toImage.isFinite_of_isDominant_of_isCurveOver (k := k)
  have : RelativeDimensionLE 1 (i.image ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  simpa only [intersectionNumber_pullback, Category.id_comp] using
    intersectionNumber_pullback_of_isDominant k i.toImage i.imageι i
      (ι' := 𝟙 C) (by simp) a

/-- Let `C` be a proper integral curve over `k`, and `i : C ⟶ Y` a morphism over `k` to a scheme
separated and locally of finite type over `k`. A line-bundle class on `Y` with positive
intersection number along `i` has positive intersection number with the scheme-theoretic image
of `C`. -/
theorem intersectionNumber_imageι_pos [C.IsCurveOver k]
    [Y.Over (Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] (i : C ⟶ Y) [i.IsOver (Spec (.of k))]
    {a : LineBundleClass Y} (h : 0 < intersectionNumber k i a) :
    0 < intersectionNumber k i.imageι a := by
  have hi : ¬ Subsingleton i.image := fun hi ↦
    h.ne' (intersectionNumber_eq_zero_of_subsingleton_image k i hi a)
  rw [intersectionNumber_eq_finrank_mul_of_not_subsingleton_image k i hi a] at h
  exact pos_of_mul_pos_right h (Nat.cast_nonneg _)

/-- **The projection formula between reduced point closures.** Let `f : Y ⟶ X` be a morphism and
`x` a point of `Y` with `f x = y`, and let `C′` and `C` be the reduced closures of `x` and `y`.
Suppose `C` is a proper curve over `k`, `C′` lies over `k`, and the morphism `C′ ⟶ C` induced by `f`
is finite and defined over `k`. Then the pullback along `f` of every line-bundle class `a` on `X`
has degree `[κ(x) : κ(y)] · (a · C)` on `C′`. Neither `X` nor `Y` need be a scheme over `k`. -/
theorem intersectionNumber_pullback_eq_residueDegree_mul_of_isFinite {X : Scheme.{u}}
    (f : Y ⟶ X) {x : Y} {y : X} (hxy : f x = y)
    (hle : vanishingIdeal ⟨closure {y}, isClosed_closure⟩ ≤
      (vanishingIdeal ⟨closure {x}, isClosed_closure⟩).map f)
    [(vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subscheme.Over (Spec (.of k))]
    [(vanishingIdeal ⟨closure {y}, isClosed_closure⟩).subscheme.Over (Spec (.of k))]
    [(subschemeMap _ _ f hle).IsOver (Spec (.of k))] [IsFinite (subschemeMap _ _ f hle)]
    [IsProper ((vanishingIdeal ⟨closure {y}, isClosed_closure⟩).subscheme ↘ Spec (.of k))]
    [RelativeDimensionLE 1
      ((vanishingIdeal ⟨closure {y}, isClosed_closure⟩).subscheme ↘ Spec (.of k))]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial
      (vanishingIdeal ⟨closure {y}, isClosed_closure⟩).subscheme).obj 0)]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial
      (vanishingIdeal ⟨closure {y}, isClosed_closure⟩).subscheme).obj 1)]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial
      (vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subscheme).obj 0)]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial
      (vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subscheme).obj 1)]
    (a : LineBundleClass X) :
    intersectionNumber k (vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subschemeι
        (pullback f a) =
      f.residueDegree x *
        intersectionNumber k (vanishingIdeal ⟨closure {y}, isClosed_closure⟩).subschemeι a := by
  have hg := subschemeMap_subschemeι _ _ f hle
  have := isDominant_subschemeMap_vanishingIdeal_closure_singleton f hxy hle
  -- The finite projection formula, with `[K(C′) : K(C)]` the residue degree of `f` at `x`.
  rw [intersectionNumber_pullback_of_isDominant k _ _ f hg.symm,
    (subschemeMap _ _ f hle).finrank_fieldRange_functionFieldMap_eq_residueDegree,
    Scheme.Hom.residueDegree_eq_of_comp_eq hg,
    subschemeι_genericPoint_vanishingIdeal_closure_singleton]

variable {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
  [Y.Over (Spec (.of k))]

open Chow

omit [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] in
/-- **Contracted curves.** If a morphism `f : Y ⟶ X` sends a point `x` to a point of height zero,
then the pullback along `f` of every line-bundle class has degree zero on the reduced closure of
`x`: this curve maps into the closed point `f x`, on which every line bundle is trivial. -/
theorem intersectionNumber_pullback_eq_zero_of_height_eq_zero (f : Y ⟶ X) (x : Y)
    (hx : Order.height (f x) = 0) (a : LineBundleClass X) :
    intersectionNumber k (vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subschemeι
      (pullback f a) = 0 := by
  -- The point `f x` is minimal for the specialization order, so it is closed.
  have hcl : IsClosed ({f x} : Set X) := closure_subset_iff_isClosed.mp fun z hz ↦ by
    rw [closure_singleton_eq_Iic] at hz
    exact (Specializes.antisymm (Order.height_eq_zero.mp hx hz) hz).eq
  obtain ⟨g, hg⟩ :=
    f.exists_subschemeι_comp_eq_of_image_subset (Z := ⟨closure {x}, isClosed_closure⟩) hcl
    (hcl.closure_eq ▸ ((Set.mapsTo_singleton.mpr rfl).closure f.continuous).image_subset)
  rw [intersectionNumber_pullback]
  exact intersectionNumber_eq_zero_of_eq_comp k _ g _ hg IsLocalRing.specializes_closedPoint a

variable [IsProper (Y ↘ Spec (.of k))]

/-- **The projection formula for a curve mapping onto a curve.** Let `f : Y ⟶ X` be a morphism of
proper schemes over `k`, and let `x` and `y = f x` be points of dimension one. Then the pullback
along `f` of a line-bundle class has degree `[κ(x) : κ(y)] · (a · C)` on the reduced closure of
`x`, where `C` is the reduced closure of `y`. -/
theorem intersectionNumber_pullback_eq_residueDegree_mul (f : Y ⟶ X) [f.IsOver (Spec (.of k))]
    (x : pointsOfDimension Y 1) (y : pointsOfDimension X 1) (hxy : f x = y)
    (a : LineBundleClass X) :
    intersectionNumber k (vanishingIdeal ⟨closure {(x : Y)}, isClosed_closure⟩).subschemeι
        (pullback f a) =
      f.residueDegree x *
        intersectionNumber k
          (vanishingIdeal ⟨closure {(y : X)}, isClosed_closure⟩).subschemeι a := by
  set I := vanishingIdeal (⟨closure {(x : Y)}, isClosed_closure⟩ : Closeds Y)
  set J := vanishingIdeal (⟨closure {(y : X)}, isClosed_closure⟩ : Closeds X)
  have hI :=
    topologicalKrullDim_subscheme_vanishingIdeal_closure_of_mem_pointsOfDimension x.property
  have hJ :=
    topologicalKrullDim_subscheme_vanishingIdeal_closure_of_mem_pointsOfDimension y.property
  -- `f` restricts to a morphism `g` from the reduced closure of `x` to that of `y`.
  have hle : J ≤ I.map f :=
    vanishingIdeal_le_map_vanishingIdeal f ((Set.mapsTo_singleton.mpr hxy).closure f.continuous)
  let g := subschemeMap I J f hle
  have := isDominant_subschemeMap_vanishingIdeal_closure_singleton f hxy hle
  have : I.subscheme.IsCurveOver k := Scheme.isCurveOver_iff.mpr ⟨inferInstance, inferInstance, hI⟩
  have : J.subscheme.IsCurveOver k := Scheme.isCurveOver_iff.mpr ⟨inferInstance, inferInstance, hJ⟩
  have : IsFinite g := g.isFinite_of_isDominant_of_isCurveOver (k := k)
  have : RelativeDimensionLE 1 (J.subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hJ.le
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k
    (X := I.subscheme) hI.le
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k
    (X := J.subscheme) hJ.le
  exact intersectionNumber_pullback_eq_residueDegree_mul_of_isFinite k f hxy hle a

end TauCeti.AlgebraicGeometry.LineBundleClass
