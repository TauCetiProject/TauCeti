/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Copyright (c) 2026 The QPainleve contributors. All rights reserved. -/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Ample
import TauCeti.AlgebraicGeometry.Cohomology.ClosedCover
import TauCeti.AlgebraicGeometry.Curves.Degree.Criterion
import TauCeti.AlgebraicGeometry.Curves.Projectivity

/-!
# The degree criterion on proper schemes of dimension at most one

Let `X` be a proper scheme of dimension at most one over a field `k`, possibly reducible and
nonreduced. A line bundle on `X` is ample if and only if it has positive degree on every integral
closed curve of `X`
(`LineBundleClass.isAmple_iff_intersectionNumber_pos_of_topologicalKrullDim_le_one`), and it is
enough to test the irreducible components of dimension one with their reduced structure
(`LineBundleClass.isAmple_iff_forall_irreducibleComponents_intersectionNumber_pos`). No
projectivity of `X` is assumed.
Ampleness is tested on the irreducible components with their reduced structure
(`TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_iff_forall_irreducibleComponents`): a
one-dimensional component is an integral proper curve, which is projective
(`AlgebraicGeometry.Scheme.isProjectiveOver_of_isCurveOver`) and on which positive
degree gives ampleness (`TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_of_eulerDegree_pos`),
and a zero-dimensional component is a point, on which every line bundle is ample.

This development is adapted from the QPainleve project
(https://github.com/q-painleve-lean/QPainleve, Apache-2.0), file
`QPainleve/AlgebraicGeometry/Curves/Degree/Components.lean`.

## References

* [The Stacks Project, Lemma 33.44.17, Tag 0B5Y](https://stacks.math.columbia.edu/tag/0B5Y).
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))]

/-- **The degree criterion on the irreducible components.** On a proper scheme `X` of dimension at
most one over a field `k`, possibly reducible and nonreduced, a line-bundle class is ample if and
only if it has positive degree on every irreducible component of dimension one, with its reduced
structure. -/
theorem isAmple_iff_forall_irreducibleComponents_intersectionNumber_pos
    (a : LineBundleClass X) (hX : topologicalKrullDim X ≤ 1) :
    a.IsAmple ↔ ∀ Z : Closeds X, (Z : Set X) ∈ irreducibleComponents X →
      topologicalKrullDim (Scheme.IdealSheafData.vanishingIdeal Z).subscheme = 1 →
        0 < intersectionNumber k (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι a := by
  refine ⟨fun ha Z hZ hdim ↦ ?_, fun ha ↦ ?_⟩
  · have : IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z).subscheme :=
      Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal hZ.1
    exact ha.intersectionNumber_pos _ hdim
  refine (a.isAmple_iff_forall_irreducibleComponents (X ↘ Spec (.of k))).mpr fun Z ↦ ?_
  let J := Scheme.IdealSheafData.vanishingIdeal
    (⟨Z.val, isClosed_of_mem_irreducibleComponents _ Z.property⟩ : Closeds X)
  have hdim : topologicalKrullDim J.subscheme ≤ 1 :=
    J.subschemeι.isEmbedding.isInducing.topologicalKrullDim_le.trans hX
  have : IsIntegral J.subscheme :=
    Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal Z.property.1
  rcases Scheme.isCurveOver_or_isFinite_of_topologicalKrullDim_le_one k hdim with _ | _
  · -- A one-dimensional component is a curve over `k`, hence projective.
    have : RelativeDimensionLE 1 (J.subscheme ↘ Spec (.of k)) :=
      (relativeDimensionLE_iff_of_field _).mpr hdim
    refine isAmple_of_eulerDegree_pos k ?_
    rw [← intersectionNumber_def]
    exact ha _ Z.property (Scheme.IsCurveOver.topologicalKrullDim_eq_one k)
  · -- A zero-dimensional component is finite over `k`, hence affine.
    have : IsAffine J.subscheme := isAffine_of_isAffineHom (J.subscheme ↘ Spec (.of k))
    exact isAmple_of_isAffine _

/-- **The degree criterion for ampleness in dimension at most one.** On a proper scheme `X` of
dimension at most one over a field `k`, possibly reducible and nonreduced, a line-bundle class is
ample if and only if it has positive degree on every integral closed curve of `X`. -/
theorem isAmple_iff_intersectionNumber_pos_of_topologicalKrullDim_le_one
    (a : LineBundleClass X) (hX : topologicalKrullDim X ≤ 1) :
    a.IsAmple ↔
      ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))] (i : C ⟶ X)
        [IsClosedImmersion i], C ↘ Spec (.of k) = i ≫ X ↘ Spec (.of k) →
          topologicalKrullDim C = 1 → 0 < intersectionNumber k i a := by
  refine ⟨fun ha C _ _ i _ hi hC ↦ ?_, fun ha ↦ ?_⟩
  · -- A closed subscheme of the proper `X`, with the induced structure morphism, is proper.
    have : IsProper (C ↘ Spec (.of k)) := by rw [hi]; infer_instance
    exact ha.intersectionNumber_pos i hC
  refine (isAmple_iff_forall_irreducibleComponents_intersectionNumber_pos (k := k) a hX).mpr
    fun Z hZ hdim ↦ ?_
  have : IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z).subscheme :=
    Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal hZ.1
  exact ha _ _ (Scheme.IdealSheafData.over_eq_subschemeι_comp _ (S := Spec (.of k))) hdim

end TauCeti.AlgebraicGeometry.LineBundleClass
