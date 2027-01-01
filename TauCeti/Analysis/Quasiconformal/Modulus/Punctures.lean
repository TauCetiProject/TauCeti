/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Quasiconformal.Modulus.Annulus

/-!
# Countable punctures and joining modulus

The nonconstant continuous paths meeting a countable set on `[0, 1]` form a family of
modulus zero. A constant joining path takes its value in the domain and both end sets. If a
countable set misses those common points, deleting it from all three sets preserves the joining
modulus. One can also delete just a subset from each set.

This applies to the paths joining the two circles of a round annulus, including punctures
on the circles. The annular joining modulus is `2π / log (R / r)`. The ring modulus
`log (R / r)` appears in the equicontinuity estimate for normalized quasiconformal maps.

## Main statements

* `TauCeti.pathModulus_setOf_image_inter_nonempty_nontrivial` gives zero modulus for the
  nonconstant continuous paths meeting a countable set.
* `TauCeti.pathModulus_joiningPaths_sdiff_countable` preserves the joining modulus when a
  countable set is deleted from the domain and both end sets without losing constant paths.
* `TauCeti.pathModulus_joiningPaths_eq_of_sdiff_subset` allows partial deletion in each set.
* `TauCeti.pathModulus_joiningPaths_sdiff_countable_domain` allows deletion from the domain alone.
* `TauCeti.pathModulus_joiningPaths_sphere_sphere_sdiff_countable` computes the joining modulus
  of a round annulus with countably many punctures.

## References

* Wu Xiaobin, *Li Zhong QC*, Chapter 1, §8, for the annular estimate in the normal-family
  argument. [Public formalization](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/Ch01/S08_Compactness.lean#L942-L975),
  [Apache 2.0 license](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/LICENSE).
-/

open Set MeasureTheory Metric
open scoped ENNReal Real

public section

namespace TauCeti

variable {S D α β : Set ℂ}

/-- The nonconstant continuous paths meeting a countable set on `[0, 1]` have modulus zero. -/
theorem pathModulus_setOf_image_inter_nonempty_nontrivial (hS : S.Countable) :
    pathModulus {γ | ContinuousOn γ (Icc 0 1) ∧ (γ '' Icc 0 1 ∩ S).Nonempty ∧
      (γ '' Icc 0 1).Nontrivial} = 0 := by
  refine measure_mono_null (t := ⋃ z ∈ S, {γ | ContinuousOn γ (Icc 0 1) ∧
    z ∈ γ '' Icc 0 1 ∧ (γ '' Icc 0 1).Nontrivial}) ?_
      ((measure_biUnion_null_iff hS).2 fun z _ => pathModulus_setOf_mem_image_nontrivial z)
  rintro γ ⟨hcont, ⟨z, hz, hzS⟩, hnt⟩
  exact mem_iUnion₂_of_mem hzS ⟨hcont, hz, hnt⟩

/-- Removing a countable set from the domain and both end sets preserves the joining modulus
if no constant joining path is removed. -/
theorem pathModulus_joiningPaths_sdiff_countable (hS : S.Countable)
    (hdisj : Disjoint (S ∩ D) (α ∩ β)) :
    pathModulus (joiningPaths (D \ S) (α \ S) (β \ S)) = pathModulus (joiningPaths D α β) := by
  refine (measure_mono (joiningPaths_mono sdiff_subset sdiff_subset sdiff_subset)).antisymm ?_
  rw [← measure_sdiff_null (s := joiningPaths D α β)
    (pathModulus_setOf_image_inter_nonempty_nontrivial hS)]
  refine measure_mono ?_
  rintro γ ⟨hγ, hnotMem⟩
  obtain ⟨hcont, hstart, hend, hthrough⟩ := mem_joiningPaths.1 hγ
  have hzero : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.2 zero_le_one
  have hone : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.2 zero_le_one
  have havoid (t : ℝ) (ht : t ∈ Icc 0 1) : γ t ∉ S := by
    intro htS
    have htImage := mem_image_of_mem γ ht
    have hconst : (γ '' Icc 0 1).Subsingleton :=
      not_nontrivial_iff.1 fun hnt => hnotMem ⟨hcont, ⟨γ t, htImage, htS⟩, hnt⟩
    have heq {s : ℝ} (hs : s ∈ Icc 0 1) : γ s = γ t :=
      hconst (mem_image_of_mem γ hs) htImage
    obtain ⟨s, hs⟩ := nonempty_Ioo.2 (zero_lt_one : (0 : ℝ) < 1)
    exact hdisj.notMem_of_mem_left ⟨htS, heq (Ioo_subset_Icc_self hs) ▸ hthrough s hs⟩
      ⟨heq hzero ▸ hstart, heq hone ▸ hend⟩
  exact mem_joiningPaths.2 ⟨hcont, ⟨hstart, havoid 0 hzero⟩, ⟨hend, havoid 1 hone⟩,
    fun t ht => ⟨hthrough t ht, havoid t (Ioo_subset_Icc_self ht)⟩⟩

/-- One may remove any subsets of the countable set from the domain and both end sets
while preserving the joining modulus, provided no constant path is lost even by removing
the whole countable set from all three. -/
theorem pathModulus_joiningPaths_eq_of_sdiff_subset {D' α' β' : Set ℂ}
    (hS : S.Countable) (hdisj : Disjoint (S ∩ D) (α ∩ β))
    (hD₁ : D \ S ⊆ D') (hD₂ : D' ⊆ D) (hα₁ : α \ S ⊆ α') (hα₂ : α' ⊆ α)
    (hβ₁ : β \ S ⊆ β') (hβ₂ : β' ⊆ β) :
    pathModulus (joiningPaths D' α' β') = pathModulus (joiningPaths D α β) := by
  refine (measure_mono (joiningPaths_mono hD₂ hα₂ hβ₂)).antisymm ?_
  rw [← pathModulus_joiningPaths_sdiff_countable hS hdisj]
  exact measure_mono (joiningPaths_mono hD₁ hα₁ hβ₁)

/-- Removing a countable set from the domain alone preserves the joining modulus
if no constant joining path is removed. -/
theorem pathModulus_joiningPaths_sdiff_countable_domain (hS : S.Countable)
    (hdisj : Disjoint (S ∩ D) (α ∩ β)) :
    pathModulus (joiningPaths (D \ S) α β) = pathModulus (joiningPaths D α β) :=
  pathModulus_joiningPaths_eq_of_sdiff_subset hS hdisj
    subset_rfl sdiff_subset sdiff_subset subset_rfl sdiff_subset subset_rfl

/-- The paths joining the circles of radii `r` and `R` through the annulus centered at `c`
still have modulus `2π / log (R / r)` after removing a countable set from the annulus
and the circles. -/
theorem pathModulus_joiningPaths_sphere_sphere_sdiff_countable (c : ℂ) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hS : S.Countable) :
    pathModulus (joiningPaths ({z : ℂ | r < ‖z - c‖ ∧ ‖z - c‖ < R} \ S)
      (sphere c r \ S) (sphere c R \ S)) = ENNReal.ofReal (2 * π / Real.log (R / r)) := by
  have hcircles : Disjoint (sphere c r) (sphere c R) :=
    sphere_disjoint_ball.symm.mono_left (sphere_subset_ball hrR)
  rw [pathModulus_joiningPaths_sdiff_countable hS]
  · exact pathModulus_joiningPaths_sphere_sphere c hr hrR
  · simp [hcircles.inter_eq]

end TauCeti
