/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic

/-!
# Closed subschemes over the iso locus of a morphism

Let `f : X ⟶ Y` be a morphism of schemes and `i : C ⟶ X` a preimmersion, for instance an
immersion, whose image is carried by `f` into the iso locus `f.isoLocus`, the open of `Y` over
which `f` is an isomorphism. Over that open `f` changes nothing, so the composite `i ≫ f` is again
a preimmersion, and a closed immersion as soon as its image is closed.
The square formed by `i`, `f`, the scheme-theoretic image `(i ≫ f).imageι` and the induced map
`(i ≫ f).toImage` is then cartesian, so `C` is recovered from its image in `Y` as a fibre product.

This transports closed subschemes, such as curves on a surface, along a proper birational
morphism that contracts something disjoint from them.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isClosedImmersion_comp_of_range_subset_isoLocus`: a preimmersion
  followed by `f` is a closed immersion when its image is closed and lies in `f.isoLocus`.
* `AlgebraicGeometry.Scheme.Hom.isPullback_toImage_of_range_subset_isoLocus`: such a closed
  subscheme is the fibre product of its image with `X`.

## References

* Adapted from `QPainleve/AlgebraicGeometry/Morphisms/ClosedImmersion/IsoLocus.lean` of
  [QPainleve](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Morphisms/ClosedImmersion/IsoLocus.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

/-- A preimmersion `i` followed by a morphism `f` which is an isomorphism over the image of `i ≫ f`
is a closed immersion when that image is closed in the target. -/
theorem isClosedImmersion_comp_of_range_subset_isoLocus {C X Y : Scheme} (i : C ⟶ X)
    (f : X ⟶ Y) [IsPreimmersion i] (hclosed : IsClosed (Set.range (i ≫ f)))
    (h : Set.range (i ≫ f) ⊆ f.isoLocus) : IsClosedImmersion (i ≫ f) := by
  let U := f.isoLocus
  have hi : Set.range i ⊆ Set.range (f ⁻¹ᵁ U).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact f.mem_preimage.mpr (h (Set.mem_range_self x))
  let j := IsOpenImmersion.lift (f ⁻¹ᵁ U).ι i hi
  have hj : j ≫ (f ⁻¹ᵁ U).ι = i := IsOpenImmersion.lift_fac _ _ _
  have : IsPreimmersion (j ≫ (f ⁻¹ᵁ U).ι) := hj ▸ inferInstanceAs (IsPreimmersion i)
  have : IsPreimmersion j := .of_comp j (f ⁻¹ᵁ U).ι
  have : IsPreimmersion (i ≫ f) := by
    rw [← hj, Category.assoc, ← morphismRestrict_ι f U, ← Category.assoc]
    infer_instance
  exact .of_isPreimmersion _ hclosed

/-- A closed immersion `i ≫ f` whose image lies in the iso locus of `f` exhibits `C` as the fibre
product of its scheme-theoretic image with `X` over `Y`. -/
theorem isPullback_toImage_of_range_subset_isoLocus {C X Y : Scheme} (i : C ⟶ X) (f : X ⟶ Y)
    [IsClosedImmersion (i ≫ f)] (h : Set.range (i ≫ f) ⊆ f.isoLocus) :
    IsPullback i (i ≫ f).toImage f (i ≫ f).imageι := by
  refine f.isPullback_of_isIso_of_range_subset_isoLocus (i ≫ f).toImage_imageι.symm ?_
  rwa [(i ≫ f).range_imageι, (i ≫ f).isClosedEmbedding.isClosed_range.closure_eq]

end AlgebraicGeometry.Scheme.Hom
