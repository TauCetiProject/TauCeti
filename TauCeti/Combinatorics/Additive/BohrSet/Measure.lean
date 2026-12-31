/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.BohrSet.Basic
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Group.Measure

/-!
# The size of Bohr sets

Let `B` be a Bohr set of rank `d` with positive widths `w ψ`. The whole group is covered by at most
`∏ ψ, (1 + 2 / w ψ) ^ 2` translates of the chord set of `B`, and the chord set of a dilate `ρ • B`
is covered by at most `(1 + 2 ρ) ^ (2 d)` such translates. For a translation-invariant
probability measure this says that the chord set has measure at least
`(∏ ψ, (1 + 2 / w ψ) ^ 2)⁻¹`, and that doubling the widths multiplies the measure by at
most `25 ^ d`. The rank thus plays the role of a dimension.

The frequencies map the group to a product of `d` unit circles in `ℂ`, and two points whose images
are within `w ψ` of each other in every coordinate `ψ` differ by a point of the chord set. So it is
enough to choose a net in the image, and its size is bounded by comparing volumes in `ℂ ^ d`. The
argument uses neither compactness of the group nor measurability of the chord set, and the measure
enters only through translation invariance.

## Main results

* `TauCeti.BohrSet.exists_finset_subset_biUnion_vadd_chordSet`: a set on which every frequency `ψ`
  takes values in a disc of radius `r ψ` is covered by `∏ ψ, (1 + 2 r ψ / w ψ) ^ 2` translates.
* `TauCeti.BohrSet.exists_finset_biUnion_vadd_chordSet_eq_univ` and
  `TauCeti.BohrSet.exists_finset_chordSet_smul_subset`: the cases of the whole group and of a
  dilate.
* `TauCeti.BohrSet.inv_prod_le_measureReal_chordSet` and
  `TauCeti.BohrSet.inv_pow_le_measureReal_chordSet`: lower bounds for the measure of a chord set, in
  terms of the widths and in terms of the rank and a lower bound for the widths.
* `TauCeti.BohrSet.measureReal_chordSet_two_smul_le`: the doubling bound
  `μ (2 • B) ≤ 25 ^ rank B * μ B`.

## References

* T. Tao and V. Vu, *Additive Combinatorics*, Cambridge University Press (2006), Section 4.4.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal Pointwise Finset

namespace TauCeti.BohrSet

variable {G : Type*} [AddGroup G] [TopologicalSpace G]

/-! ### Covering by translates -/

/-- **Covering by translates of a Bohr set.** Suppose that on `A` every frequency `ψ` of `B` takes
values in a disc of radius `r ψ`. Then `A` is covered by at most `∏ ψ, (1 + 2 r ψ / w ψ) ^ 2`
translates of the chord set of `B` by points of `A`, where `w ψ` is the width at `ψ`. A width may
be zero if the corresponding radius is; the factor of `ψ` is then `1`. -/
theorem exists_finset_subset_biUnion_vadd_chordSet (B : BohrSet G) {A : Set G}
    {c : AddChar G Circle → ℂ} {r : AddChar G Circle → ℝ}
    (hr0 : ∀ ψ ∈ B.frequencies, B.width ψ = 0 → r ψ = 0)
    (hA : ∀ x ∈ A, ∀ ψ ∈ B.frequencies, ‖(ψ x : ℂ) - c ψ‖ ≤ r ψ) :
    ∃ F : Finset G, (F : Set G) ⊆ A ∧
      (#F : ℝ) ≤ ∏ ψ ∈ B.frequencies, (1 + 2 * r ψ / B.width ψ) ^ 2 ∧
      A ⊆ ⋃ a ∈ F, a +ᵥ B.chordSet := by
  classical
  obtain rfl | ⟨x₀, hx₀⟩ := A.eq_empty_or_nonempty
  · exact ⟨∅, by simp, by simpa using Finset.prod_nonneg fun _ _ ↦ sq_nonneg _, by simp⟩
  have hr (ψ : B.frequencies) : 0 ≤ r ψ := (norm_nonneg _).trans (hA x₀ hx₀ ψ ψ.property)
  -- At a frequency of width zero the net may be taken at any scale, since the radius is zero.
  let w (ψ : B.frequencies) : ℝ := if B.width ψ = 0 then 1 else B.width ψ
  have hw (ψ : B.frequencies) : 0 < w ψ := by
    by_cases h : B.width ψ = 0
    · simp [w, h]
    · simpa [w, h] using pos_iff_ne_zero.2 h
  obtain ⟨F, hFA, hcard, hF⟩ := exists_finset_subset_forall_dist_le_of_mem_closedBall
    (E := fun _ : B.frequencies ↦ ℂ) (f := fun ψ x ↦ (ψ.val x : ℂ)) (x := fun ψ ↦ c ψ)
    (r := fun ψ ↦ r ψ) hr hw fun a ha ψ ↦
      mem_closedBall_iff_norm.2 (hA a ha ψ ψ.property)
  refine ⟨F, hFA, hcard.trans_eq ?_, fun x hx ↦ ?_⟩
  · rw [← Finset.prod_coe_sort B.frequencies]
    refine Finset.prod_congr rfl fun ψ _ ↦ ?_
    rw [Complex.finrank_real_complex]
    by_cases h : B.width ψ = 0
    · simp [h, hr0 ψ ψ.property h]
    · simp [w, h]
  · obtain ⟨a, ha, hxa⟩ := hF x hx
    refine Set.mem_iUnion₂.2 ⟨a, ha, Set.mem_vadd_set_iff_neg_vadd_mem.2 ?_⟩
    rw [vadd_eq_add, neg_add_mem_chordSet_iff]
    intro ψ hψ
    by_cases h : B.width ψ = 0
    · have hx' := hA x hx ψ hψ
      have ha' := hA a (hFA ha) ψ hψ
      rw [hr0 ψ hψ h, norm_le_zero_iff, sub_eq_zero] at hx' ha'
      simp [hx', ha']
    · simpa [w, h, dist_eq_norm] using hxa ⟨ψ, hψ⟩

/-- The whole group is covered by at most `∏ ψ, (1 + 2 / w ψ) ^ 2` translates of the chord set of a
Bohr set with positive widths `w ψ`. -/
theorem exists_finset_biUnion_vadd_chordSet_eq_univ {B : BohrSet G} (hB : ∀ ψ, 0 < B.ewidth ψ) :
    ∃ F : Finset G, (#F : ℝ) ≤ ∏ ψ ∈ B.frequencies, (1 + 2 / B.width ψ : ℝ) ^ 2 ∧
      ⋃ a ∈ F, a +ᵥ B.chordSet = Set.univ := by
  obtain ⟨F, -, hcard, hF⟩ := B.exists_finset_subset_biUnion_vadd_chordSet (A := Set.univ)
    (c := 0) (r := 1) (fun ψ hψ h ↦ absurd h ((width_pos_iff hψ).2 (hB ψ)).ne') (by simp)
  exact ⟨F, by simpa using hcard, Set.univ_subset_iff.1 hF⟩

/-- The chord set of the dilate `ρ • B` is covered by at most `(1 + 2 ρ) ^ (2 * rank B)` translates
of the chord set of `B`. The widths may be zero. -/
theorem exists_finset_chordSet_smul_subset (ρ : ℝ≥0) (B : BohrSet G) :
    ∃ F : Finset G, (F : Set G) ⊆ (ρ • B).chordSet ∧
      (#F : ℝ) ≤ (1 + 2 * ρ : ℝ) ^ (2 * B.rank) ∧
      (ρ • B).chordSet ⊆ ⋃ a ∈ F, a +ᵥ B.chordSet := by
  obtain ⟨F, hFA, hcard, hF⟩ := B.exists_finset_subset_biUnion_vadd_chordSet
    (A := (ρ • B).chordSet) (c := 1) (r := fun ψ ↦ ρ * B.width ψ)
    (fun ψ _ h ↦ by simp [h]) fun x hx ↦ mem_chordSet_smul.1 hx
  refine ⟨F, hFA, hcard.trans ?_, hF⟩
  rw [pow_mul, ← card_frequencies, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun ψ _ ↦ ?_
  rw [← mul_assoc, mul_div_assoc]
  gcongr (1 + ?_) ^ 2
  exact mul_le_of_le_one_right (by positivity) (div_self_le_one (B.width ψ : ℝ))

/-! ### The measure of a Bohr set -/

section Measure

variable [MeasurableSpace G] [MeasurableAdd G] {μ : Measure G} [μ.IsAddLeftInvariant]
  {B : BohrSet G}

/-- For a translation-invariant measure, the measure of the group is at most
`∏ ψ, (1 + 2 / w ψ) ^ 2` times the measure of the chord set of a Bohr set with positive
widths `w ψ`. -/
theorem measure_univ_le_mul_measure_chordSet (hB : ∀ ψ, 0 < B.ewidth ψ) :
    μ Set.univ ≤
      ENNReal.ofReal (∏ ψ ∈ B.frequencies, (1 + 2 / B.width ψ : ℝ) ^ 2) * μ B.chordSet := by
  obtain ⟨F, hcard, hF⟩ := exists_finset_biUnion_vadd_chordSet_eq_univ hB
  refine (Measure.measure_le_card_mul_of_subset_biUnion_vadd hF.ge).trans ?_
  gcongr
  simpa using ENNReal.ofReal_le_ofReal hcard

/-- The chord set of a Bohr set with positive widths has positive measure for every nonzero
translation-invariant measure. -/
theorem measure_chordSet_pos [NeZero μ] (hB : ∀ ψ, 0 < B.ewidth ψ) : 0 < μ B.chordSet := by
  refine pos_iff_ne_zero.2 fun h ↦ NeZero.ne (μ Set.univ) (nonpos_iff_eq_zero.1 ?_)
  simpa [h] using measure_univ_le_mul_measure_chordSet (μ := μ) hB

/-- **The measure of a Bohr set.** For a translation-invariant probability measure, the chord set
of a Bohr set with positive widths `w ψ` has measure at least `(∏ ψ, (1 + 2 / w ψ) ^ 2)⁻¹`. -/
theorem inv_prod_le_measureReal_chordSet [IsProbabilityMeasure μ] (hB : ∀ ψ, 0 < B.ewidth ψ) :
    (∏ ψ ∈ B.frequencies, (1 + 2 / B.width ψ : ℝ) ^ 2)⁻¹ ≤ μ.real B.chordSet := by
  have hpos : 0 < ∏ ψ ∈ B.frequencies, (1 + 2 / B.width ψ : ℝ) ^ 2 := by positivity
  have h := measure_univ_le_mul_measure_chordSet (μ := μ) hB
  rw [measure_univ, ← ofReal_measureReal, ← ENNReal.ofReal_mul hpos.le, ENNReal.one_le_ofReal] at h
  exact (inv_le_iff_one_le_mul₀' hpos).2 h

/-- For a translation-invariant probability measure, the chord set of a Bohr set all of whose
widths are at least `w > 0` has measure at least `(1 + 2 / w) ^ (-2 * rank B)`. -/
theorem inv_pow_le_measureReal_chordSet [IsProbabilityMeasure μ] {w : ℝ≥0} (hw : 0 < w)
    (hB : ∀ ψ, w ≤ B.ewidth ψ) :
    ((1 + 2 / w : ℝ) ^ (2 * B.rank))⁻¹ ≤ μ.real B.chordSet := by
  refine le_trans (inv_anti₀ (by positivity) ?_)
    (inv_prod_le_measureReal_chordSet fun ψ ↦ (ENNReal.coe_pos.2 hw).trans_le (hB ψ))
  rw [pow_mul, ← card_frequencies, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun ψ hψ ↦ ?_
  have : w ≤ B.width ψ := by
    rw [← ENNReal.coe_le_coe, coe_width hψ]
    exact hB ψ
  gcongr

/-- For a translation-invariant measure, scaling the widths of a Bohr set by `ρ` multiplies the
measure of its chord set by at most `(1 + 2 ρ) ^ (2 * rank B)`. -/
theorem measure_chordSet_smul_le (ρ : ℝ≥0) (B : BohrSet G) :
    μ (ρ • B).chordSet ≤ ENNReal.ofReal ((1 + 2 * ρ : ℝ) ^ (2 * B.rank)) * μ B.chordSet := by
  obtain ⟨F, -, hcard, hF⟩ := exists_finset_chordSet_smul_subset ρ B
  refine (Measure.measure_le_card_mul_of_subset_biUnion_vadd hF).trans ?_
  gcongr
  simpa using ENNReal.ofReal_le_ofReal hcard

/-- **The doubling bound for Bohr sets.** For a translation-invariant measure, doubling the widths
of a Bohr set multiplies the measure of its chord set by at most `25 ^ rank B`. If the chord set has
infinite measure, both sides are zero by the convention for `μ.real`; `measure_chordSet_smul_le` is
the version with values in `ℝ≥0∞`. -/
theorem measureReal_chordSet_two_smul_le (B : BohrSet G) :
    μ.real ((2 : ℝ≥0) • B).chordSet ≤ 25 ^ B.rank * μ.real B.chordSet := by
  by_cases hB : μ B.chordSet = ∞
  · have h2 : μ ((2 : ℝ≥0) • B).chordSet = ∞ :=
      measure_mono_top (chordSet_mono (le_smul_self one_le_two B)) hB
    simp [measureReal_def, hB, h2]
  have h := measure_chordSet_smul_le (μ := μ) 2 B
  rw [← ofReal_measureReal hB, ← ENNReal.ofReal_mul (by positivity)] at h
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h).trans_eq ?_
  rw [pow_mul]
  norm_num

end Measure

end TauCeti.BohrSet
