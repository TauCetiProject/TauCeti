/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.Convex.NormalCone.Basic
import TauCeti.Analysis.Convex.Subdifferential.Sum.Intrinsic

/-!
# The normal cone of an intersection

Let `C` and `D` be convex sets in a finite-dimensional real normed space whose relative interiors
meet. At every point `x ∈ C ∩ D`, the normal cone of `C ∩ D` is the sum of the normal cones of `C`
and `D`. On an inner product space this is restated for the normal vectors `u`, those with
`⟪u, c - x⟫ ≤ 0` on the set.

For all sets the sum is contained in the normal cone of the intersection. The reverse inclusion
fails without a qualification: two closed discs in the plane touching at one point intersect in
that point, whose normal cone is the whole dual space, while the two normal cones there are
opposite rays.

## Main results

* `TauCeti.normalCone_sup_normalCone_le`: the inclusion that holds for all sets.
* `Convex.normalCone_inter_of_intrinsicInterior`: the normal cone of an intersection.
* `Convex.setOf_forall_inner_sub_nonpos_inter_of_intrinsicInterior`: the same for the inner product.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970, Corollary 23.8.1.
-/

public section

open Set
open scoped Pointwise RealInnerProductSpace

/-- For all sets `C` and `D`, the sum of the normal cones of `C` and `D` at `x` is contained in the
normal cone of `C ∩ D` at `x`. -/
theorem TauCeti.normalCone_sup_normalCone_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (C D : Set V) (x : V) :
    normalCone C x ⊔ normalCone D x ≤ normalCone (C ∩ D) x :=
  sup_le (normalCone_anti inter_subset_left x) (normalCone_anti inter_subset_right x)

namespace Convex

open TauCeti

/-- **The normal cone of an intersection.** If the relative interiors of two convex sets `C` and `D`
in a finite-dimensional real normed space meet, then at every `x ∈ C ∩ D` the normal cone of
`C ∩ D` is the sum of the normal cones of `C` and `D`. -/
theorem normalCone_inter_of_intrinsicInterior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D)
    (hri : (intrinsicInterior ℝ C ∩ intrinsicInterior ℝ D).Nonempty) {x : E} (hx : x ∈ C ∩ D) :
    normalCone (C ∩ D) x = normalCone C x ⊔ normalCone D x := by
  have hdom (S : Set E) : {y | constraintIndicator S y ≠ ⊤} = S := by
    ext y
    simp
  have hadd : constraintIndicator C + constraintIndicator D = constraintIndicator (C ∩ D) :=
    funext (constraintIndicator_add_constraintIndicator C D)
  -- The normal cones are the subdifferentials of the indicators, so the sum rule applies.
  have h := subdifferential_topDualPairing_flip_add_of_intrinsicInterior
    (convex_epigraph_constraintIndicator hC) (convex_epigraph_constraintIndicator hD)
    (by rwa [hdom, hdom]) x
  rw [hadd, subdifferential_constraintIndicator hx, subdifferential_constraintIndicator hx.1,
    subdifferential_constraintIndicator hx.2, ← Submodule.coe_sup] at h
  exact SetLike.coe_injective h

/-- **The normal cone of an intersection, for the inner product.** If the relative interiors of two
convex sets `C` and `D` in a finite-dimensional real inner product space meet, then at every
`x ∈ C ∩ D` the vectors `u` with `⟪u, c - x⟫ ≤ 0` on `C ∩ D` are the sums of a vector with this
property on `C` and one with this property on `D`. -/
theorem setOf_forall_inner_sub_nonpos_inter_of_intrinsicInterior {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C D : Set E}
    (hC : Convex ℝ C) (hD : Convex ℝ D)
    (hri : (intrinsicInterior ℝ C ∩ intrinsicInterior ℝ D).Nonempty) {x : E} (hx : x ∈ C ∩ D) :
    {u : E | ∀ c ∈ C ∩ D, ⟪u, c - x⟫ ≤ 0} =
      {u : E | ∀ c ∈ C, ⟪u, c - x⟫ ≤ 0} + {u : E | ∀ c ∈ D, ⟪u, c - x⟫ ≤ 0} := by
  have himage (S : Set E) :
      InnerProductSpace.toDual ℝ E '' {u : E | ∀ c ∈ S, ⟪u, c - x⟫ ≤ 0} = normalCone S x := by
    ext f
    obtain ⟨u, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective f
    rw [(InnerProductSpace.toDual ℝ E).injective.mem_set_image, SetLike.mem_coe,
      mem_normalCone_iff]
    simp only [mem_ofPred_eq, InnerProductSpace.toDual_apply_apply]
  refine (InnerProductSpace.toDual ℝ E).injective.image_injective ?_
  rw [image_add, himage, himage, himage, hC.normalCone_inter_of_intrinsicInterior hD hri hx,
    Submodule.coe_sup]

end Convex
