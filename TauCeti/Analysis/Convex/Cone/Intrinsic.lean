/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Intrinsic
public import TauCeti.Geometry.Convex.Cone.Indicator
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# Relative interiors of finitely generated cones

A point is in the relative interior of a finitely generated real cone precisely when
it admits a presentation with every coefficient positive. The generators may be redundant.
The cone is the linear image of the nonnegative orthant, so this is an application of
`LinearMap.intrinsicInterior_image` (Rockafellar, *Convex Analysis*, Theorem 6.6).

For indicator cones, this identifies the relative interior with the positive indicator
sums on the entire family. In the closed cone the coefficients may vanish.
-/

public section

open Set

/-- Over a linearly ordered field with the order topology, the relative interior of the
nonnegative orthant in a finite product is the strictly positive orthant.
This includes the empty product. -/
theorem TauCeti.intrinsicInterior_Ici_zero_pi {𝕜 ι : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] [Finite ι] :
    intrinsicInterior 𝕜 (Ici (0 : ι → 𝕜)) = {c | ∀ i, 0 < c i} := by
  refine Subset.antisymm (fun c hc i ↦ ?_) (Subset.trans ?_ interior_subset_intrinsicInterior)
  · have hc₀ : 0 ≤ c := intrinsicInterior_subset hc
    refine (hc₀ i).lt_of_ne' fun hi ↦ ?_
    have h := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior
      (g := (LinearMap.proj i : (ι → 𝕜) →ₗ[𝕜] 𝕜).toAffineMap)
      (fun y hy ↦ (mem_Ici.mp hy) i) hc hi (y := 1) (mem_Ici.mpr zero_le_one)
    exact one_ne_zero h
  · rw [← pi_univ_Ici, interior_pi_set (finite_univ : (univ : Set ι).Finite)]
    simp only [Pi.zero_apply, interior_Ici]
    exact fun c hc i _ ↦ hc i

/-- The relative interior of a finitely generated cone consists of all combinations of
its generators with strictly positive coefficients. -/
theorem PointedCone.mem_intrinsicInterior_hull_range_iff {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] {v : ι → E} {x : E} :
    x ∈ intrinsicInterior ℝ (hull ℝ (range v) : Set E) ↔
      ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∑ i, c i • v i = x := by
  have heq : (hull ℝ (range v) : Set E) =
      Fintype.linearCombination ℝ v '' Ici (0 : ι → ℝ) := by
    ext y
    rw [SetLike.mem_coe, ← image_univ, mem_hull_image_iff_sum]
    simp [Fintype.linearCombination_apply, Pi.le_def]
  rw [heq, LinearMap.intrinsicInterior_image _ (convex_Ici _),
    TauCeti.intrinsicInterior_Ici_zero_pi]
  simp only [mem_image, mem_ofPred_eq, Fintype.linearCombination_apply]

/-- Membership in the relative interior of an indicator cone uses positive coefficients
on the whole family. -/
theorem Finset.mem_intrinsicInterior_indicatorCone_iff {α : Type*} {𝓕 : Finset (Set α)}
    {w : α → ℝ} :
    w ∈ intrinsicInterior ℝ (𝓕.indicatorCone ℝ : Set (α → ℝ)) ↔
      ∃ c : Set α → ℝ, (∀ F ∈ 𝓕, 0 < c F) ∧ (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) = w := by
  have hsum (c : Set α → ℝ) :
      ∑ F : 𝓕, c F.val • F.val.indicator (1 : α → ℝ) =
        ∑ F ∈ 𝓕, F.indicator fun _ ↦ c F := by
    rw [Finset.sum_coe_sort 𝓕 (fun F ↦ c F • F.indicator (1 : α → ℝ))]
    exact Finset.sum_congr rfl fun F _ ↦ funext (Set.smul_indicator_one_apply F (c F))
  rw [indicatorCone_def, image_eq_range, PointedCone.mem_intrinsicInterior_hull_range_iff]
  constructor
  · rintro ⟨b, hb, rfl⟩
    let c := Function.extend Subtype.val b (0 : Set α → ℝ)
    have he (F : 𝓕) : c F.val = b F := Subtype.val_injective.extend_apply b _ F
    refine ⟨c, fun F h ↦ (he ⟨F, h⟩).symm ▸ hb ⟨F, h⟩, ?_⟩
    rw [← hsum]
    exact Finset.sum_congr rfl fun F _ ↦ by rw [he F]
  · rintro ⟨c, hc, rfl⟩
    exact ⟨fun F ↦ c F.val, fun F ↦ hc F.val F.property, hsum c⟩
