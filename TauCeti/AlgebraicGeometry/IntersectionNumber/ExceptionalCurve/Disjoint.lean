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
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.IsoLocus
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre

/-!
# Exceptional curves away from the centre of a contraction

Let `f : X ⟶ Y` be a morphism of schemes, for instance the contraction of an exceptional curve
on a regular surface or on a regular model of a curve over a discrete valuation ring. Over its iso
locus `f.isoLocus` the morphism `f` is an isomorphism, and its complement is the centre `f.centre`.
A closed subscheme `E ⊆ X` whose image `f(E)` is closed and lies in the iso locus is carried
isomorphically onto the closed subscheme of `Y` cut out by the pushforward ideal `E.map f`, and
`E` is recovered as its inverse image: `(E.map f).comap f = E`. Since `f` is an isomorphism near
`f(E)`, the image is an effective Cartier divisor exactly when `E` is, and its conormal bundle
pulls back to that of `E`. Hence the image of an exceptional curve of the first kind is again
one.

For a universally closed `f` (such as a proper contraction) the hypotheses hold as soon as `E` is
disjoint from the preimage `f⁻¹(f.centre)` of the centre, and distinct such curves keep disjoint
images. This is the step that allows contractions of exceptional curves to be iterated: when an
exceptional curve `E₁` of a configuration of pairwise disjoint exceptional curves is contracted,
the preimage of the centre is `E₁`, so the remaining curves descend to pairwise disjoint
exceptional curves on the contracted scheme, which can be contracted in turn. On a regular model
of a curve of positive genus over a discrete valuation ring, distinct exceptional curves are
disjoint, and this is how all of them are contracted to reach the minimal model.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.comap_map_of_image_subset_isoLocus`: a closed
  subscheme with closed image in the iso locus is the inverse image of its image.
* `IsExceptionalCurveOfFirstKind.map_of_image_subset_isoLocus`, in the namespace
  `AlgebraicGeometry.Scheme.IdealSheafData`: the image of an exceptional curve of the first kind
  with closed image in the iso locus is an exceptional curve of the first kind.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind.map_of_disjoint_centre`:
  the same for a universally closed morphism and a curve disjoint from the preimage of its
  centre.
* `AlgebraicGeometry.Scheme.IdealSheafData.disjoint_support_map_centre` and
  `AlgebraicGeometry.Scheme.IdealSheafData.disjoint_support_map`: such images avoid the centre
  and stay pairwise disjoint.
* `AlgebraicGeometry.Scheme.IdealSheafData.preimage_centre_comp_of_disjoint_centre`: contracting
  the image of such a closed subscheme afterwards contracts exactly that subscheme together with
  what was contracted before.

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

open CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}}

/-- The closed subscheme cut out by `I` maps onto its image in `Y` by the closed immersion
`I.subschemeι ≫ f`, and is the fibre product of that image with `X`, when its image is closed and
lies in the iso locus of `f`. -/
private theorem isClosedImmersion_and_isPullback_of_image_subset_isoLocus (I : X.IdealSheafData)
    (f : X ⟶ Y) (hclosed : IsClosed (f '' I.support)) (h : f '' I.support ⊆ f.isoLocus) :
    IsClosedImmersion (I.subschemeι ≫ f) ∧
      IsPullback I.subschemeι (I.subschemeι ≫ f).toImage f (I.subschemeι ≫ f).imageι := by
  have hr : Set.range (I.subschemeι ≫ f) = f '' I.support := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, I.range_subschemeι]
  have : IsClosedImmersion (I.subschemeι ≫ f) :=
    I.subschemeι.isClosedImmersion_comp_of_range_subset_isoLocus f (by rwa [hr]) (by rwa [hr])
  exact ⟨this, I.subschemeι.isPullback_toImage_of_range_subset_isoLocus f (by rwa [hr])⟩

/-- A closed subscheme of `X`, cut out by `I`, whose image under `f` is closed and lies in the iso
locus of `f` is the inverse image of its image: `(I.map f).comap f = I`. -/
theorem comap_map_of_image_subset_isoLocus (I : X.IdealSheafData) (f : X ⟶ Y)
    (hclosed : IsClosed (f '' I.support)) (h : f '' I.support ⊆ f.isoLocus) :
    (I.map f).comap f = I := by
  obtain ⟨_, hpb⟩ := I.isClosedImmersion_and_isPullback_of_image_subset_isoLocus f hclosed h
  rw [map]
  simpa only [Scheme.Hom.imageι, ker_subschemeι] using
    (ker_eq_comap_of_isPullback (I.subschemeι ≫ f).imageι hpb).symm

/-- The image of a closed subscheme whose image is closed and lies in the iso locus of `f` is
supported on that image. -/
theorem coe_support_map_of_image_subset_isoLocus (I : X.IdealSheafData) (f : X ⟶ Y)
    (hclosed : IsClosed (f '' I.support)) (h : f '' I.support ⊆ f.isoLocus) :
    ((I.map f).support : Set Y) = f '' I.support := by
  have : IsClosedImmersion (I.subschemeι ≫ f) :=
    (I.isClosedImmersion_and_isPullback_of_image_subset_isoLocus f hclosed h).1
  rw [map, Scheme.Hom.support_ker, Scheme.Hom.comp_base, TopCat.coe_comp,
    Set.range_comp, I.range_subschemeι, hclosed.closure_eq]

/-- For a universally closed `f`, a closed subscheme disjoint from the preimage of the centre is
the inverse image of its image. -/
theorem comap_map_of_disjoint_centre (I : X.IdealSheafData) (f : X ⟶ Y) [UniversallyClosed f]
    (hd : Disjoint (I.support : Set X) (f ⁻¹' f.centre)) : (I.map f).comap f = I :=
  I.comap_map_of_image_subset_isoLocus f (f.isClosedMap _ I.support.isClosed)
    (f.image_subset_isoLocus_iff.mpr hd)

/-- For a universally closed `f`, the image of a closed subscheme disjoint from the preimage of the
centre is disjoint from the centre. -/
theorem disjoint_support_map_centre (I : X.IdealSheafData) (f : X ⟶ Y) [UniversallyClosed f]
    (hd : Disjoint (I.support : Set X) (f ⁻¹' f.centre)) :
    Disjoint ((I.map f).support : Set Y) f.centre := by
  have hclosed := f.isClosedMap _ I.support.isClosed
  have h := f.image_subset_isoLocus_iff.mpr hd
  rw [I.coe_support_map_of_image_subset_isoLocus f hclosed h,
    ← Set.subset_compl_iff_disjoint_right, f.compl_centre]
  exact h

/-- For a universally closed `f`, the images of two disjoint closed subschemes, each disjoint from
the preimage of the centre, are disjoint. -/
theorem disjoint_support_map (I J : X.IdealSheafData) (f : X ⟶ Y) [UniversallyClosed f]
    (hI : Disjoint (I.support : Set X) (f ⁻¹' f.centre))
    (hJ : Disjoint (J.support : Set X) (f ⁻¹' f.centre))
    (h : Disjoint (I.support : Set X) J.support) :
    Disjoint ((I.map f).support : Set Y) (J.map f).support := by
  rw [I.coe_support_map_of_image_subset_isoLocus f (f.isClosedMap _ I.support.isClosed)
      (f.image_subset_isoLocus_iff.mpr hI),
    J.coe_support_map_of_image_subset_isoLocus f (f.isClosedMap _ J.support.isClosed)
      (f.image_subset_isoLocus_iff.mpr hJ)]
  rintro s hsI hsJ y hy
  obtain ⟨x, hx, rfl⟩ := hsI hy
  obtain ⟨x', hx', hxx'⟩ := hsJ hy
  -- `f` is injective over its iso locus, so the two preimages of `y` coincide.
  have hiso := f.image_subset_isoLocus_iff.mpr hI ⟨x, hx, rfl⟩
  have hiso' : x' ∈ f ⁻¹' (f.isoLocus : Set Y) := by
    rw [Set.mem_preimage, hxx']
    exact hiso
  rw [f.injOn_preimage_isoLocus hiso' hiso hxx'] at hx'
  exact (Set.disjoint_left.mp h hx hx').elim

/-- **Successive contractions.** Let `f : X ⟶ Y` be universally closed and surjective onto a reduced
scheme, and let `I` cut out a closed subscheme disjoint from the preimage of the centre of `f`. If
`g : Y ⟶ Z` is separated and universally closed and contracts exactly the image of `I`, in the
sense that the preimage of its centre is the support of `I.map f`, then the composite `f ≫ g`
contracts exactly `I` together with what `f` contracts. -/
theorem preimage_centre_comp_of_disjoint_centre (I : X.IdealSheafData) (f : X ⟶ Y)
    [UniversallyClosed f] [Surjective f] [IsReduced Y]
    (hd : Disjoint (I.support : Set X) (f ⁻¹' f.centre)) {Z : Scheme.{u}} (g : Y ⟶ Z)
    [IsSeparated g] [UniversallyClosed g] (hg : g ⁻¹' g.centre = (I.map f).support) :
    (f ≫ g) ⁻¹' (f ≫ g).centre = (I.support : Set X) ∪ f ⁻¹' f.centre := by
  -- `g` is an isomorphism over the image of the centre of `f`, so it does not identify a point of
  -- that centre with any other point.
  have hcentre : g ⁻¹' (g '' f.centre) = f.centre := by
    refine subset_antisymm (fun y hy ↦ ?_) (Set.subset_preimage_image _ _)
    obtain ⟨y', hy', hyy'⟩ := hy
    have hiso : ∀ {y : Y}, y ∈ f.centre → y ∈ g ⁻¹' (g.isoLocus : Set Z) := fun {y} hy ↦ by
      rw [← g.compl_centre, Set.preimage_compl, hg]
      exact Set.disjoint_right.mp (I.disjoint_support_map_centre f hd) hy
    have hy'' : y ∈ g ⁻¹' (g.isoLocus : Set Z) := by
      rw [Set.mem_preimage, ← hyy']
      exact hiso hy'
    rwa [← g.injOn_preimage_isoLocus (hiso hy') hy'' hyy']
  rw [Scheme.Hom.centre_comp, Set.preimage_union, Scheme.Hom.comp_base, TopCat.coe_comp,
    Set.preimage_comp, Set.preimage_comp, hg, hcentre, ← Closeds.coe_preimage _ f.continuous,
    ← support_comap, I.comap_map_of_disjoint_centre f hd]

namespace IsExceptionalCurveOfFirstKind

variable {E : X.IdealSheafData}

/-- **Exceptional curves away from a contraction.** If `E` is an exceptional curve of the first
kind on `X` and `f : X ⟶ Y` is an isomorphism near `f(E)`, that is, `f(E)` is closed and lies in
the iso locus of `f`, then the image `E.map f` is an exceptional curve of the first kind on `Y`. -/
theorem map_of_image_subset_isoLocus (hE : E.IsExceptionalCurveOfFirstKind) (f : X ⟶ Y)
    (hclosed : IsClosed (f '' E.support)) (h : f '' E.support ⊆ f.isoLocus) :
    (E.map f).IsExceptionalCurveOfFirstKind := by
  have : IsClosedImmersion (E.subschemeι ≫ f) :=
    (E.isClosedImmersion_and_isPullback_of_image_subset_isoLocus f hclosed h).1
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
