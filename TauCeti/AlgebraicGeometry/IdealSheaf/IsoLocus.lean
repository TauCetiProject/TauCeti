/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.IsoLocus

public import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField

/-!
# Closed subschemes over the iso locus of a morphism

Let `f : X ⟶ Y` be a morphism of schemes. Over its iso locus `f.isoLocus` the morphism `f` is an
isomorphism, and its complement is the centre `f.centre`. A closed subscheme of `X`, cut out by an
ideal sheaf `I`, whose image `f(I)` is closed and lies in the iso locus is carried isomorphically
onto the closed subscheme of `Y` cut out by the pushforward ideal `I.map f`, which is supported on
`f(I)`, and `I` is recovered as its inverse image: `(I.map f).comap f = I`.

For a universally closed `f`, for instance a proper contraction, these hypotheses hold as soon as
the support of `I` is disjoint from the exceptional locus `f.exceptionalLocus`. Such images avoid
the centre, and the images of disjoint closed subschemes stay disjoint. For any `I`
and a quasi-compact `f` that is surjective onto a reduced scheme, contracting the image of `I`
afterwards contracts exactly `I` together with what `f` contracted.

## Main results

* `isClosedImmersion_subschemeι_comp_of_image_subset_isoLocus`, in the namespace
  `AlgebraicGeometry.Scheme.IdealSheafData`: a closed subscheme with closed image in the iso locus
  maps to `Y` by a closed immersion.
* `AlgebraicGeometry.Scheme.IdealSheafData.comap_map_of_image_subset_isoLocus`: such a closed
  subscheme is the inverse image of its image.
* `AlgebraicGeometry.Scheme.IdealSheafData.coe_support_map_of_image_subset_isoLocus`: its image
  is supported on the image of its support.
* `AlgebraicGeometry.Scheme.IdealSheafData.comap_map_of_disjoint_exceptionalLocus`: the same
  descent for a universally closed morphism and a closed subscheme disjoint from its exceptional
  locus.
* `AlgebraicGeometry.Scheme.IdealSheafData.disjoint_support_map_centre` and
  `AlgebraicGeometry.Scheme.IdealSheafData.disjoint_support_map`: such images avoid the centre
  and stay pairwise disjoint.
* `AlgebraicGeometry.Scheme.IdealSheafData.exceptionalLocus_comp_eq_support_union`: for a
  quasi-compact morphism that is surjective onto a reduced scheme and any closed subscheme,
  contracting its image afterwards contracts exactly that subscheme together with what was
  contracted before.
* `AlgebraicGeometry.Scheme.Hom.comap_ker_fromSpecResidueField_of_mem_isoLocus`: the ideal of a
  closed point of `Y` lying in the iso locus pulls back to the ideal of the point over it.

## References

* [The Stacks Project, Lemma 54.16.9](https://stacks.math.columbia.edu/tag/0C2N) and
  [Lemma 55.10.2](https://stacks.math.columbia.edu/tag/0C6B), where these statements are used to
  contract disjoint exceptional curves one after another.
* Adapted from `QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/Disjoint.lean` of
  [QPainleve](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/Disjoint.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}}

/-- The closed subscheme cut out by `I` maps onto its image in `Y` by the closed immersion
`I.subschemeι ≫ f` when its image under `f` is closed and lies in the iso locus of `f`. -/
theorem isClosedImmersion_subschemeι_comp_of_image_subset_isoLocus (I : X.IdealSheafData)
    (f : X ⟶ Y) (hclosed : IsClosed (f '' I.support)) (h : f '' I.support ⊆ f.isoLocus) :
    IsClosedImmersion (I.subschemeι ≫ f) :=
  I.subschemeι.isClosedImmersion_comp_of_range_subset_isoLocus f
    (by rwa [range_subschemeι_comp]) (by rwa [range_subschemeι_comp])

/-- A closed subscheme of `X`, cut out by `I`, whose image under `f` is closed and lies in the iso
locus of `f` is the inverse image of its image: `(I.map f).comap f = I`. -/
theorem comap_map_of_image_subset_isoLocus (I : X.IdealSheafData) (f : X ⟶ Y)
    (hclosed : IsClosed (f '' I.support)) (h : f '' I.support ⊆ f.isoLocus) :
    (I.map f).comap f = I := by
  have := I.isClosedImmersion_subschemeι_comp_of_image_subset_isoLocus f hclosed h
  have hpb := I.subschemeι.isPullback_toImage_of_range_subset_isoLocus f
    (by rwa [range_subschemeι_comp])
  rw [map]
  simpa only [Scheme.Hom.imageι, ker_subschemeι] using
    (ker_eq_comap_of_isPullback (I.subschemeι ≫ f).imageι hpb).symm

/-- The image of a closed subscheme whose image is closed and lies in the iso locus of `f` is
supported on that image. -/
theorem coe_support_map_of_image_subset_isoLocus (I : X.IdealSheafData) (f : X ⟶ Y)
    (hclosed : IsClosed (f '' I.support)) (h : f '' I.support ⊆ f.isoLocus) :
    ((I.map f).support : Set Y) = f '' I.support := by
  have := I.isClosedImmersion_subschemeι_comp_of_image_subset_isoLocus f hclosed h
  rw [map, Scheme.Hom.support_ker, range_subschemeι_comp, hclosed.closure_eq]

/-- For a universally closed `f`, a closed subscheme disjoint from the exceptional locus is
the inverse image of its image. -/
theorem comap_map_of_disjoint_exceptionalLocus (I : X.IdealSheafData) (f : X ⟶ Y)
    [UniversallyClosed f] (hd : Disjoint (I.support : Set X) f.exceptionalLocus) :
    (I.map f).comap f = I :=
  I.comap_map_of_image_subset_isoLocus f (f.isClosedMap _ I.support.isClosed)
    (f.image_subset_isoLocus_iff.mpr hd)

/-- For a universally closed `f`, the image of a closed subscheme disjoint from the exceptional
locus is disjoint from the centre. -/
theorem disjoint_support_map_centre (I : X.IdealSheafData) (f : X ⟶ Y) [UniversallyClosed f]
    (hd : Disjoint (I.support : Set X) f.exceptionalLocus) :
    Disjoint ((I.map f).support : Set Y) f.centre := by
  have hclosed := f.isClosedMap _ I.support.isClosed
  have h := f.image_subset_isoLocus_iff.mpr hd
  rw [I.coe_support_map_of_image_subset_isoLocus f hclosed h,
    ← Set.subset_compl_iff_disjoint_right, f.compl_centre]
  exact h

/-- For a universally closed `f`, the images of two disjoint closed subschemes, each disjoint from
the exceptional locus, are disjoint. -/
theorem disjoint_support_map (I J : X.IdealSheafData) (f : X ⟶ Y) [UniversallyClosed f]
    (hI : Disjoint (I.support : Set X) f.exceptionalLocus)
    (hJ : Disjoint (J.support : Set X) f.exceptionalLocus)
    (h : Disjoint (I.support : Set X) J.support) :
    Disjoint ((I.map f).support : Set Y) (J.map f).support := by
  have hI' := f.image_subset_isoLocus_iff.mpr hI
  have hJ' := f.image_subset_isoLocus_iff.mpr hJ
  rw [I.coe_support_map_of_image_subset_isoLocus f (f.isClosedMap _ I.support.isClosed) hI',
    J.coe_support_map_of_image_subset_isoLocus f (f.isClosedMap _ J.support.isClosed) hJ']
  -- `f` is injective over its iso locus, which contains both images.
  exact h.image f.injOn_preimage_isoLocus (Set.image_subset_iff.mp hI')
    (Set.image_subset_iff.mp hJ')

/-- **Successive contractions.** Let `f : X ⟶ Y` be quasi-compact and surjective onto a reduced
scheme, and let `I` cut out a closed subscheme of `X`. If the exceptional locus of `g : Y ⟶ Z` is
the support of `I.map f`, that is, `g` contracts exactly the closure of the image of `I`, then the
composite `f ≫ g` contracts exactly `I` together with what `f` contracts. -/
theorem exceptionalLocus_comp_eq_support_union (I : X.IdealSheafData) (f : X ⟶ Y)
    [QuasiCompact f] [Surjective f] [IsReduced Y] {Z : Scheme.{u}} (g : Y ⟶ Z)
    (hg : g.exceptionalLocus = (I.map f).support) :
    (f ≫ g).exceptionalLocus = (I.support : Set X) ∪ f.exceptionalLocus := by
  have hs : ((I.map f).support : Set Y) = closure (f '' I.support) := by
    rw [map, Scheme.Hom.support_ker, range_subschemeι_comp]
  rw [f.exceptionalLocus_comp g, hg, hs, Set.union_comm]
  ext x
  by_cases hx : x ∈ f.exceptionalLocus
  · simp only [Set.mem_union, hx, or_true]
  simp only [Set.mem_union, hx, or_false, Set.mem_preimage]
  refine ⟨fun hcl ↦ ?_, fun h ↦ subset_closure ⟨x, h, rfl⟩⟩
  rw [Scheme.Hom.mem_exceptionalLocus_iff, not_not] at hx
  by_contra hxI
  -- `f` maps the open set of points over its iso locus outside `I` onto an open set of `Y`, which
  -- avoids the image of `I`.
  let j := (f ⁻¹ᵁ f.isoLocus).ι ≫ f
  have hopen := j.isOpenEmbedding.isOpenMap _
    (I.support.isClosed.isOpen_compl.preimage (f ⁻¹ᵁ f.isoLocus).ι.continuous)
  obtain ⟨_, ⟨z, hz, rfl⟩, y, hy, hyz⟩ := mem_closure_iff.mp hcl _ hopen ⟨⟨x, hx⟩, hxI, rfl⟩
  have hfz : f y = f z.val := hyz
  have hzU : f z.val ∈ f.isoLocus := z.property
  have hyz' : y = z.val := f.injOn_preimage_isoLocus (hfz ▸ hzU : f y ∈ f.isoLocus) hzU hfz
  exact hz (hyz' ▸ hy : z.val ∈ (I.support : Set X))

end AlgebraicGeometry.Scheme.IdealSheafData

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

/-- The complement of the point ideal of a singleton centre is the isomorphism locus. -/
theorem support_compl_ker_fromSpecResidueField_eq_isoLocus {X Y : Scheme.{u}}
    (c : X ⟶ Y) {q : Y} (hc : c.centre = {q}) :
    (Y.fromSpecResidueField q).ker.support.compl = c.isoLocus := by
  have hq : IsClosed ({q} : Set Y) := c.isClosed_singleton_of_centre_eq_singleton hc
  rw [← SetLike.coe_set_eq, Closeds.coe_compl, ← c.compl_centre, hc,
    Scheme.support_ker_fromSpecResidueField_of_isClosed hq]

/-- **The ideal of a point in the iso locus pulls back to the ideal of the point over it.** If the
image of a point `x` of `X` under `f : X ⟶ Y` is a closed point lying in the iso locus of `f`, the
ideal of the reduced point `f x` pulls back to the ideal of the reduced point `x`. -/
theorem comap_ker_fromSpecResidueField_of_mem_isoLocus {X Y : Scheme.{u}} (f : X ⟶ Y) {x : X}
    (hfx : IsClosed ({f x} : Set Y)) (h : f x ∈ f.isoLocus) :
    (Y.fromSpecResidueField (f x)).ker.comap f = (X.fromSpecResidueField x).ker := by
  have himg : f '' ((X.fromSpecResidueField x).ker.support : Set X) = {f x} := by
    rw [Scheme.support_ker_fromSpecResidueField_of_isClosed
      (f.isClosed_singleton_of_mem_isoLocus hfx h), Set.image_singleton]
  rw [← f.map_ker_fromSpecResidueField x]
  exact (X.fromSpecResidueField x).ker.comap_map_of_image_subset_isoLocus f (himg ▸ hfx)
    (himg ▸ Set.singleton_subset_iff.mpr h)

end AlgebraicGeometry.Scheme.Hom
