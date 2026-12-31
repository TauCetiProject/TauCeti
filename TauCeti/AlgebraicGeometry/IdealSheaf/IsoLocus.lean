/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.IdealSheaf.Extension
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
the centre, and are disjoint from the images of the closed subschemes disjoint from `I`.

If the closed subscheme cut out by `I` is quasi-compact over `Y`, for instance if `f` is
quasi-compact, then a point of `X` outside the exceptional locus of `f` lies on the support of `I`
exactly when its image lies on the support of `I.map f`. If moreover `f` is surjective onto a
reduced scheme and the exceptional locus of `g : Y ⟶ Z` is the support of `I.map f`, then the
exceptional locus of `f ≫ g` is the union of the support of `I` and the exceptional locus of `f`.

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
* `AlgebraicGeometry.Scheme.IdealSheafData.apply_mem_support_map_iff`: for a closed subscheme
  quasi-compact over `Y`, a point outside the exceptional locus lies on the support of `I` exactly
  when its image lies on the support of `I.map f`.
* `AlgebraicGeometry.Scheme.IdealSheafData.disjoint_support_map_centre` and
  `AlgebraicGeometry.Scheme.IdealSheafData.disjoint_support_map`: such images avoid the centre,
  and are disjoint from the image of any closed subscheme disjoint from the given one.
* `AlgebraicGeometry.Scheme.IdealSheafData.exceptionalLocus_comp_eq_support_union`: for `f`
  surjective onto a reduced scheme and a closed subscheme quasi-compact over `Y`, if the exceptional
  locus of `g` is the support of `I.map f`, then that of `f ≫ g` is the support of `I` together with
  that of `f`.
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

/-- If a closed subscheme is disjoint from the exceptional locus of `f` and its image is closed, as
for universally closed `f`, then its image is disjoint from the centre. -/
theorem disjoint_support_map_centre (I : X.IdealSheafData) (f : X ⟶ Y)
    (hclosed : IsClosed (f '' I.support))
    (hd : Disjoint (I.support : Set X) f.exceptionalLocus) :
    Disjoint ((I.map f).support : Set Y) f.centre := by
  have h := f.image_subset_isoLocus_iff.mpr hd
  rw [I.coe_support_map_of_image_subset_isoLocus f hclosed h,
    ← Set.subset_compl_iff_disjoint_right, f.compl_centre]
  exact h

/-- **Supports of images away from the exceptional locus.** If the closed subscheme cut out by `I`
is quasi-compact over `Y`, for instance if `f` is quasi-compact, then a point `x` outside the
exceptional locus lies on it exactly when `f x` lies on its image. -/
theorem apply_mem_support_map_iff (I : X.IdealSheafData) (f : X ⟶ Y)
    [QuasiCompact (I.subschemeι ≫ f)] {x : X} (hx : x ∉ f.exceptionalLocus) :
    f x ∈ (I.map f).support ↔ x ∈ I.support := by
  refine ⟨fun hfx ↦ ?_, fun h ↦ ?_⟩
  · rw [Scheme.Hom.mem_exceptionalLocus_iff, not_not] at hx
    by_contra hxI
    -- Over the iso locus of `f`, the points outside `I` are the preimage of an open of `Y`, which
    -- avoids the support of `I.map f`.
    obtain ⟨V, -, hV⟩ :=
      f.exists_le_and_preimage_eq_inf_of_isIso_morphismRestrict f.isoLocus I.support.compl
    have hxV : x ∈ f ⁻¹ᵁ V := hV ▸ ⟨hx, hxI⟩
    refine Set.disjoint_left.mp ((I.disjoint_support_map_iff f V).mpr ?_) hxV hfx
    exact Set.disjoint_left.mpr fun y hy ↦ (hV.le hy).2
  · exact (I.subschemeι ≫ f).range_subset_ker_support (I.range_subschemeι_comp f ▸ ⟨x, h, rfl⟩)

/-- The images of two disjoint closed subschemes are disjoint if one of them is disjoint from the
exceptional locus and has closed image, as for universally closed `f`, and the other is
quasi-compact over `Y`, as for quasi-compact `f`. -/
theorem disjoint_support_map (I J : X.IdealSheafData) (f : X ⟶ Y) [QuasiCompact (J.subschemeι ≫ f)]
    (hclosed : IsClosed (f '' I.support))
    (hI : Disjoint (I.support : Set X) f.exceptionalLocus)
    (h : Disjoint (I.support : Set X) J.support) :
    Disjoint ((I.map f).support : Set Y) (J.map f).support := by
  rw [I.coe_support_map_of_image_subset_isoLocus f hclosed (f.image_subset_isoLocus_iff.mpr hI),
    Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hxJ
  exact Set.disjoint_left.mp h hx
    ((J.apply_mem_support_map_iff f (Set.disjoint_left.mp hI hx)).mp hxJ)

/-- **The exceptional locus of a composite over a closed subscheme.** Let `f : X ⟶ Y` be
surjective onto a reduced scheme, and let `I` cut out a closed subscheme of `X` which is
quasi-compact over `Y`, for instance any closed subscheme if `f` is quasi-compact. If the
exceptional locus of `g : Y ⟶ Z` is the support of `I.map f`, then the exceptional locus of `f ≫ g`
is the union of the support of `I` and the exceptional locus of `f`. -/
theorem exceptionalLocus_comp_eq_support_union (I : X.IdealSheafData) (f : X ⟶ Y)
    [QuasiCompact (I.subschemeι ≫ f)] [Surjective f] [IsReduced Y] {Z : Scheme.{u}} (g : Y ⟶ Z)
    (hg : g.exceptionalLocus = (I.map f).support) :
    (f ≫ g).exceptionalLocus = (I.support : Set X) ∪ f.exceptionalLocus := by
  rw [f.exceptionalLocus_comp g, hg, Set.union_comm]
  ext x
  by_cases hx : x ∈ f.exceptionalLocus
  · simp only [Set.mem_union, hx, or_true]
  · simp only [Set.mem_union, hx, or_false, Set.mem_preimage]
    exact I.apply_mem_support_map_iff f hx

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
