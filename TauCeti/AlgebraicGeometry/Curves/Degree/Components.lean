/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.Limits
import TauCeti.AlgebraicGeometry.Cohomology.ClosedCover
import TauCeti.AlgebraicGeometry.Curves.Degree.Criterion
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

/-!
# The degree criterion on projective schemes of dimension at most one

Let `X` be a projective scheme of dimension at most one over a field `k`, possibly reducible and
nonreduced. A line bundle on `X` is ample if and only if it has positive degree on every integral
closed curve of `X`
(`LineBundleClass.isAmple_iff_intersectionNumber_pos_of_topologicalKrullDim_le_one`).
Ampleness is tested on the irreducible components with their reduced structure
(`TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_iff_forall_irreducibleComponents`): a
one-dimensional component is an integral projective curve, on which positive degree gives
ampleness (`TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_of_eulerDegree_pos`), and a
zero-dimensional component is a point, on which every line bundle is ample.

On a projective surface, an effective Cartier divisor is such a scheme. Hence a line bundle of
positive degree on every integral closed curve of a projective scheme of dimension at most two
restricts to an ample line bundle on every effective Cartier divisor
(`IdealSheafData.IsEffectiveCartier.isAmple_pullback_subschemeι_of_intersectionNumber_pos`).
This is the step of the Nakai–Moishezon criterion that passes from positivity on curves to
ampleness on a divisor in a multiple of the given class.

This development is adapted from the QPainleve project
(https://github.com/q-painleve-lean/QPainleve, Apache-2.0), file
`QPainleve/AlgebraicGeometry/Curves/Degree/Components.lean`.

## References

* [The Stacks Project, Lemma 33.44.15, Tag 0B5Y](https://stacks.math.columbia.edu/tag/0B5Y).
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, proof of Theorem V.1.10.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- **The degree criterion for ampleness in dimension at most one.** On a projective scheme `X` of
dimension at most one over a field `k`, possibly reducible and nonreduced, a line-bundle class is
ample if and only if it has positive degree on every integral closed curve of `X`. -/
theorem isAmple_iff_intersectionNumber_pos_of_topologicalKrullDim_le_one [X.IsProjectiveOver k]
    (a : LineBundleClass X) (hX : topologicalKrullDim X ≤ 1) :
    a.IsAmple ↔
      ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
        (i : C ⟶ X) [IsClosedImmersion i], C ↘ Spec (.of k) = i ≫ X ↘ Spec (.of k) →
          topologicalKrullDim C = 1 → 0 < intersectionNumber k i a := by
  refine ⟨fun ha _ _ _ _ i _ _ hC ↦ ha.intersectionNumber_pos i hC, fun ha ↦ ?_⟩
  refine (isAmple_iff_forall_irreducibleComponents (R := k) a).mpr fun Z ↦ ?_
  let J := Scheme.IdealSheafData.vanishingIdeal
    (⟨Z.val, isClosed_of_mem_irreducibleComponents _ Z.property⟩ : Closeds X)
  have hdim : topologicalKrullDim J.subscheme ≤ 1 :=
    J.subschemeι.isEmbedding.isInducing.topologicalKrullDim_le.trans hX
  rcases le_or_gt 1 (topologicalKrullDim J.subscheme) with hZ | hZ
  · -- A one-dimensional component is an integral projective curve.
    have : IsIntegral J.subscheme :=
      Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal Z.property.1
    have : RelativeDimensionLE 1 (J.subscheme ↘ Spec (.of k)) :=
      (relativeDimensionLE_iff_of_field _).mpr hdim
    refine isAmple_of_eulerDegree_pos k ?_
    rw [← intersectionNumber_def]
    exact ha J.subscheme J.subschemeι (J.over_eq_subschemeι_comp (S := Spec (.of k)))
      (hdim.antisymm hZ)
  · -- A zero-dimensional component is a finite discrete, hence affine, scheme.
    have : IsLocallyNoetherian J.subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian (J.subscheme ↘ Spec (.of k))
    have : IsLocallyArtinian J.subscheme :=
      .of_topologicalKrullDim_le_zero (Order.le_of_lt_succ hZ)
    have : CompactSpace J.subscheme :=
      QuasiCompact.compactSpace_of_compactSpace (J.subscheme ↘ Spec (.of k))
    have : Finite J.subscheme := finite_of_compact_of_discrete
    exact isAmple_of_isAffine _

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

open TauCeti.AlgebraicGeometry

/-- **Ampleness on effective Cartier divisors of a surface.** Let `X` be a projective scheme of
dimension at most two over a field `k`, and `a` a line-bundle class of positive degree on every
integral closed curve of `X`. Then the restriction of `a` to every effective Cartier divisor of
`X` is ample. -/
theorem isAmple_pullback_subschemeι_of_intersectionNumber_pos
    {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) (hX : topologicalKrullDim X ≤ 2)
    (a : LineBundleClass X)
    (ha : ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
      (i : C ⟶ X) [IsClosedImmersion i], C ↘ Spec (.of k) = i ≫ X ↘ Spec (.of k) →
        topologicalKrullDim C = 1 → 0 < LineBundleClass.intersectionNumber k i a) :
    (LineBundleClass.pullback I.subschemeι a).IsAmple := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  refine (LineBundleClass.isAmple_iff_intersectionNumber_pos_of_topologicalKrullDim_le_one
    (k := k) _ (hI.topologicalKrullDim_subscheme_le (d := 1) hX)).mpr
    fun C _ _ _ i _ hi hC ↦ ?_
  rw [LineBundleClass.intersectionNumber_pullback]
  exact ha C (i ≫ I.subschemeι) (by rw [hi, I.over_eq_subschemeι_comp, Category.assoc]) hC

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier
