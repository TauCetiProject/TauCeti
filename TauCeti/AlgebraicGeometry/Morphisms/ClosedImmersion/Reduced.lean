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

end IsClosedImmersion

end AlgebraicGeometry
