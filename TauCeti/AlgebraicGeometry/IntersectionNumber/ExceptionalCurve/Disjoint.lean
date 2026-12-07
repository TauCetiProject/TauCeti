/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.IsoLocus
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.IsoLocus

/-!
# Exceptional curves away from the centre of a contraction

Let `f : X ⟶ Y` be a morphism of schemes, for instance the contraction of an exceptional curve
on a regular surface or on a regular model of a curve over a discrete valuation ring. Over its iso
locus `f.isoLocus` the morphism `f` is an isomorphism, and its complement is the centre `f.centre`.
A closed subscheme `E ⊆ X` whose image `f(E)` is closed and lies in the iso locus is carried
isomorphically onto the closed subscheme of `Y` cut out by the pushforward ideal `E.map f`, and
`E` is recovered as its inverse image: `(E.map f).comap f = E`
(`TauCeti/AlgebraicGeometry/IdealSheaf/IsoLocus.lean`). Since `f` is an isomorphism near
`f(E)`, the image is an effective Cartier divisor exactly when `E` is, and its conormal bundle
pulls back to that of `E`. Hence the image of an exceptional curve of the first kind is again
one.

For a universally closed `f` (such as a proper contraction) the hypotheses hold as soon as `E` is
disjoint from the preimage `f⁻¹(f.centre)` of the centre, and distinct such curves keep disjoint
images (`AlgebraicGeometry.Scheme.IdealSheafData.disjoint_support_map`). This is the step that
allows contractions of exceptional curves to be iterated: when an exceptional curve `E₁` of a
configuration of pairwise disjoint exceptional curves is contracted, the preimage of the centre is
`E₁`, so the remaining curves descend to pairwise disjoint exceptional curves on the contracted
scheme, which can be contracted in turn. On a regular model of a curve of positive genus over a
discrete valuation ring, distinct exceptional curves are disjoint, and this is how all of them are
contracted to reach the minimal model.

## Main results

* `IsExceptionalCurveOfFirstKind.map_of_image_subset_isoLocus`, in the namespace
  `AlgebraicGeometry.Scheme.IdealSheafData`: the image of an exceptional curve of the first kind
  with closed image in the iso locus is an exceptional curve of the first kind.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind.map_of_disjoint_centre`:
  the same for a universally closed morphism and a curve disjoint from the preimage of its
  centre.

## References

* [The Stacks Project, Lemma 54.16.9](https://stacks.math.columbia.edu/tag/0C2N), the
  contraction of an exceptional curve, and
  [Lemmas 55.10.1 and 55.10.2](https://stacks.math.columbia.edu/tag/0C6B), the contraction of
  the disjoint exceptional curves of a regular model to its minimal model.
* Adapted from `QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/Disjoint.lean` of
  [QPainleve](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/Disjoint.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}}

namespace IsExceptionalCurveOfFirstKind

variable {E : X.IdealSheafData}

/-- **Exceptional curves away from a contraction.** If `E` is an exceptional curve of the first
kind on `X` and `f : X ⟶ Y` is an isomorphism near `f(E)`, that is, `f(E)` is closed and lies in
the iso locus of `f`, then the image `E.map f` is an exceptional curve of the first kind on `Y`. -/
theorem map_of_image_subset_isoLocus (hE : E.IsExceptionalCurveOfFirstKind) (f : X ⟶ Y)
    (hclosed : IsClosed (f '' E.support)) (h : f '' E.support ⊆ f.isoLocus) :
    (E.map f).IsExceptionalCurveOfFirstKind := by
  have := E.isClosedImmersion_subschemeι_comp_of_image_subset_isoLocus f hclosed h
  have hcomap := E.comap_map_of_image_subset_isoLocus f hclosed h
  have hsupp : ((E.map f).support : Set Y) ⊆ f.isoLocus := by
    rwa [E.coe_support_map_of_image_subset_isoLocus f hclosed h]
  -- `E.map f` is the kernel of `E.subschemeι ≫ f`, whose subscheme is the scheme-theoretic image
  -- `(E.subschemeι ≫ f).image`, identified with `E.subscheme` by `toImage`.
  rw [map] at hcomap hsupp ⊢
  have hC : (E.subschemeι ≫ f).ker.IsEffectiveCartier :=
    (isEffectiveCartier_comap_iff_of_support_subset_isoLocus f hsupp).mp
      (hcomap.symm ▸ hE.isEffectiveCartier)
  let eJ := asIso (E.subschemeι ≫ f).toImage
  have heJ : eJ.hom ≫ (E.subschemeι ≫ f).imageι = E.subschemeι ≫ f :=
    (E.subschemeι ≫ f).toImage_imageι
  obtain ⟨hCE, κ, _, e, he⟩ := isExceptionalCurveOfFirstKind_iff_intersectionNumber.mp hE
  refine isExceptionalCurveOfFirstKind_iff_intersectionNumber.mpr ⟨hC, κ, _, e ≪≫ eJ, ?_⟩
  have hclass : LineBundleClass.pullback f (LineBundleClass.mk hC.toInvertibleSheaf) =
      LineBundleClass.mk hCE.toInvertibleSheaf :=
    (hC.pullback_mk_toInvertibleSheaf (hcomap.symm ▸ hCE)).trans
      (LineBundleClass.mk_toInvertibleSheaf_congr _ hCE hcomap)
  rw [Iso.trans_hom, Category.assoc, heJ, ← Category.assoc,
    ← LineBundleClass.intersectionNumber_pullback, LineBundleClass.pullback_inv, hclass, he]

/-- **Exceptional curves disjoint from a contraction.** If `E` is an exceptional curve of the
first kind on `X` and `f : X ⟶ Y` is universally closed, for instance proper, with `E` disjoint
from the preimage of the centre of `f`, then the image `E.map f` is an exceptional curve of the
first kind on `Y`. -/
theorem map_of_disjoint_centre (hE : E.IsExceptionalCurveOfFirstKind) (f : X ⟶ Y)
    [UniversallyClosed f] (hd : Disjoint (E.support : Set X) (f ⁻¹' f.centre)) :
    (E.map f).IsExceptionalCurveOfFirstKind :=
  hE.map_of_image_subset_isoLocus f (f.isClosedMap _ E.support.isClosed)
    (f.image_subset_isoLocus_iff.mpr hd)

end IsExceptionalCurveOfFirstKind

end AlgebraicGeometry.Scheme.IdealSheafData
