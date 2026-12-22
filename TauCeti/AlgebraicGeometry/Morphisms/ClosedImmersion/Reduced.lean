/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

/-!
# Lifting morphisms from reduced schemes along closed immersions

A morphism `g : X ⟶ Z` from a reduced scheme factors through a closed immersion `i : Y ⟶ Z` as
soon as it does so on points, and it is enough to know this on a dense set of points of `X`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.ker_le_ker_of_range_subset`: if `X` is reduced and the image of
  `g` lies in the image of `i`, the kernel of `i` is contained in the kernel of `g`.
* `AlgebraicGeometry.IsClosedImmersion.exists_comp_eq_of_dense`: a morphism from a reduced scheme
  that maps a dense set of points into the image of a closed immersion `i` factors through `i`.
* `AlgebraicGeometry.IsClosedImmersion.isoOfRangeEq`: two closed immersions from reduced schemes
  with equal ranges are isomorphic.
* `AlgebraicGeometry.Scheme.exists_reduced_closure_of_family`: any family of morphisms from
  reduced schemes into `X` factors through a reduced closed subscheme in which the union of their
  images is dense.

## References

* The Stacks Project, Tag 0356, for the factorisation of a morphism from a reduced scheme through
  the reduced induced closed subscheme on a closed set that contains its image.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X Y Z : Scheme.{u}} (i : Y ⟶ Z) (g : X ⟶ Z)

/-- If `X` is reduced and the image of `g : X ⟶ Z` lies in the image of `i : Y ⟶ Z`, the kernel of
`i` is contained in the kernel of `g`. -/
theorem Scheme.Hom.ker_le_ker_of_range_subset [IsReduced X] (h : Set.range g ⊆ Set.range i) :
    i.ker ≤ g.ker := by
  rw [g.ker_eq_vanishingIdeal_closure_range,
    ← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
  exact TopologicalSpace.Closeds.closure_le.2 (h.trans i.range_subset_ker_support)

namespace IsClosedImmersion

/-- A morphism from a reduced scheme that maps a dense set of points into the image of a closed
immersion `i` factors through `i`. -/
theorem exists_comp_eq_of_dense [IsClosedImmersion i] [IsReduced X] {S : Set X} (hS : Dense S)
    (h : g '' S ⊆ Set.range i) : ∃ ψ : X ⟶ Y, ψ ≫ i = g :=
  ⟨lift i g (i.ker_le_ker_of_range_subset g
    ((g.continuous.range_subset_closure_image_dense hS).trans
      (closure_minimal h i.isClosedEmbedding.isClosed_range))), lift_fac _ _ _⟩

section IsoOfRangeEq

variable (f : X ⟶ Z) (g : Y ⟶ Z) [IsClosedImmersion f] [IsClosedImmersion g] [IsReduced X]
  [IsReduced Y]

/-- **Closed immersions of reduced schemes with equal ranges are isomorphic.** A reduced closed
subscheme is determined by its underlying closed subset. -/
noncomputable def isoOfRangeEq (e : Set.range f = Set.range g) : X ≅ Y where
  hom := lift g f (g.ker_le_ker_of_range_subset f e.le)
  inv := lift f g (f.ker_le_ker_of_range_subset g e.ge)
  hom_inv_id := by rw [← cancel_mono f]; simp
  inv_hom_id := by rw [← cancel_mono g]; simp

@[reassoc (attr := simp)]
theorem isoOfRangeEq_hom_fac (e : Set.range f = Set.range g) : (isoOfRangeEq f g e).hom ≫ g = f :=
  lift_fac _ _ _

@[reassoc (attr := simp)]
theorem isoOfRangeEq_inv_fac (e : Set.range f = Set.range g) : (isoOfRangeEq f g e).inv ≫ f = g :=
  lift_fac _ _ _

end IsoOfRangeEq

end IsClosedImmersion

/-- Any family of morphisms `ξ z : T z ⟶ X` from reduced schemes factors through a reduced closed
subscheme `i : Y ⟶ X` in which the union of the images of the lifted morphisms is dense.

Adapted from `New.exists_reduced_closure` in
`grh/src/Lib/General/Geometry/DenseComplexPoints.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem Scheme.exists_reduced_closure_of_family {ι : Sort*} {T : ι → Scheme.{u}}
    [∀ z, IsReduced (T z)] {X : Scheme.{u}} (ξ : ∀ z, T z ⟶ X) :
    ∃ (Y : Scheme.{u}) (i : Y ⟶ X) (e : ∀ z, T z ⟶ Y),
      IsClosedImmersion i ∧ IsReduced Y ∧ (∀ z, e z ≫ i = ξ z) ∧
        Dense (⋃ z, Set.range (e z)) := by
  let Z : TopologicalSpace.Closeds X := .closure (⋃ z, Set.range (ξ z))
  let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Z
  have hlift (z : ι) : ∃ g : T z ⟶ I.subscheme, g ≫ I.subschemeι = ξ z := by
    have hsub : Set.range (ξ z) ⊆ (Z : Set X) :=
      (Set.subset_iUnion (fun z ↦ Set.range (ξ z)) z).trans subset_closure
    exact ((Scheme.IdealSheafData.existsUnique_comp_subschemeι_vanishingIdeal_iff (ξ z) Z).mpr
      hsub).exists
  choose e he using hlift
  refine ⟨I.subscheme, I.subschemeι, e, inferInstance, inferInstance, he, ?_⟩
  rw [I.subschemeι.isClosedEmbedding.isInducing.dense_iff]
  intro y
  have hy : I.subschemeι y ∈ (Z : Set X) := by
    have hmem : I.subschemeι y ∈ Set.range I.subschemeι := ⟨y, rfl⟩
    rwa [Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal] at hmem
  refine closure_mono ?_ hy
  refine Set.iUnion_subset fun z ↦ ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨e z x, Set.mem_iUnion.mpr ⟨z, x, rfl⟩, by rw [← Scheme.Hom.comp_apply, he z]⟩

end AlgebraicGeometry
