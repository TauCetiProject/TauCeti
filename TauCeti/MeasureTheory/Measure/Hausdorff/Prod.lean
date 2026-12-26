/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.BoxCountingDimension
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Measure.Hausdorff.Frostman
import TauCeti.MeasureTheory.Measure.PowerBound
import TauCeti.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff measure and dimension of products

For subsets `A` and `B` of two extended metric spaces, the product `A ×ˢ B` carrying the maximum
distance, this file proves the two classical inequalities

`dimH A + dimH B ≤ dimH (A ×ˢ B) ≤ dimH A + upperBoxDim B`.

The upper bound holds for all sets. The lower bound, Marstrand's product theorem, is proved for
nonempty σ-compact sets in finite-dimensional real normed spaces, in particular for compact and
for closed ones. If `B` has equal Hausdorff and upper box-counting dimensions, as attractors of
similarities satisfying the open set condition do, the dimension of the product is the sum of the
dimensions. In general both inequalities can be strict.

Both come from statements about Hausdorff measures.

* If the covering numbers of `B` satisfy `N(ε, B) ≤ C ε ^ (-β)` for small `ε`, then
  `μH[α + β] (A ×ˢ B) ≤ C * 2 ^ (α + β) * μH[α] A`. Take a cover of `A` by sets `tₙ` with
  `∑ (diam tₙ) ^ α` close to `μH[α] A`, and radii `δₙ > 0` slightly larger than the diameters.
  The products of `tₙ` with the at most `C δₙ ^ (-β)` balls of radius `δₙ` that cover `B` have
  diameter at most `2 δₙ`, so their `(α + β)`-dimensional sum is at most
  `C * 2 ^ (α + β) * ∑ δₙ ^ α`.
* If `μH[α] A ≠ 0` and `μH[β] B ≠ 0`, then `μH[α + β] (A ×ˢ B) ≠ 0`. By Frostman's lemma `A` and
  `B` carry measures giving every ball of radius `r` mass at most `r ^ α` and `r ^ β`. Their
  product gives such a ball mass at most `r ^ (α + β)`, so it is bounded by `μH[α + β]`.

## Main results

* `TauCeti.hausdorffMeasure_prod_le`: the bound of `μH[α + β] (A ×ˢ B)` by `μH[α] A`.
* `TauCeti.dimH_prod_le`, `TauCeti.dimH_prod_le'`: the dimension of a product is at most the
  Hausdorff dimension of one factor plus the upper box-counting dimension of the other.
* `IsSigmaCompact.hausdorffMeasure_prod_ne_zero`: products of σ-compact sets of positive measure
  have positive measure.
* `IsSigmaCompact.add_dimH_le_dimH_prod`: **Marstrand's product theorem**.
* `IsSigmaCompact.dimH_prod_eq_add`: equality when `dimH B = upperBoxDim B`.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Theorem 3.2.1 and inequality (3.2.2).
* J. M. Marstrand, *The dimension of Cartesian product sets*, Proc. Cambridge Philos. Soc. 50
  (1954), 198–202.
-/

public section

open Filter MeasureTheory Measure Metric Set Topology
open scoped ENNReal NNReal

universe v

namespace TauCeti

section Upper

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]

/-- The product of a set of diameter at most `δ` with a closed ball of radius `δ` has diameter at
most `2 δ`. -/
private theorem ediam_prod_closedEBall_le {t : Set X} {δ : ℝ≥0∞} (ht : ediam t ≤ δ) (y : Y) :
    ediam (t ×ˢ closedEBall y δ) ≤ 2 * δ :=
  ediam_le fun _ hp _ hq => max_le
    (((edist_le_ediam_of_mem hp.1 hq.1).trans ht).trans (le_mul_of_one_le_left' one_le_two))
    ((edist_le_ediam_of_mem hp.2 hq.2).trans ediam_closedEBall_le)

/-- For `N(δ, B) ≤ C δ ^ (-β)`, the products of a set `t` of diameter at most `δ` with the balls of
radius `δ` about a minimal cover of `B` have `(α + β)`-dimensional sum at most
`C * 2 ^ (α + β) * δ ^ α`. -/
private theorem tsum_ediam_prod_closedEBall_le {t : Set X} {B : Set Y} {δ C β : ℝ≥0} {α : ℝ}
    (hα : 0 ≤ α) (hδ : 0 < δ) (ht : ediam t ≤ δ)
    (hB : (coveringNumber δ B : ℝ≥0∞) ≤ C * (δ : ℝ≥0∞)⁻¹ ^ (β : ℝ)) :
    ∑' y : minimalCover δ B, ediam (t ×ˢ closedEBall (y : Y) δ) ^ (α + β) ≤
      C * 2 ^ (α + β) * (δ : ℝ≥0∞) ^ α := by
  have h0 : (δ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hδ.ne'
  have hαβ : 0 ≤ α + β := add_nonneg hα β.coe_nonneg
  have hcard : ENat.card (minimalCover δ B) ≤ coveringNumber δ B := by
    rw [ENat.card_coe_set_eq]
    by_cases h : coveringNumber δ B = ⊤
    · simp [h]
    · exact (encard_minimalCover h).le
  calc ∑' y : minimalCover δ B, ediam (t ×ˢ closedEBall (y : Y) δ) ^ (α + β)
      ≤ ∑' _ : minimalCover δ B, (2 * (δ : ℝ≥0∞)) ^ (α + β) :=
        tsum_le_tsum fun y =>
          ENNReal.rpow_le_rpow (ediam_prod_closedEBall_le ht (y : Y)) hαβ
    _ ≤ coveringNumber δ B * (2 * (δ : ℝ≥0∞)) ^ (α + β) := by
        rw [ENNReal.tsum_const]
        gcongr
    _ ≤ C * (δ : ℝ≥0∞)⁻¹ ^ (β : ℝ) * (2 * (δ : ℝ≥0∞)) ^ (α + β) := by gcongr
    _ = C * 2 ^ (α + β) * (δ : ℝ≥0∞) ^ α * ((δ : ℝ≥0∞) ^ (β : ℝ) * ((δ : ℝ≥0∞) ^ (β : ℝ))⁻¹) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hαβ, ENNReal.rpow_add _ _ h0 ENNReal.coe_ne_top,
          ENNReal.inv_rpow]
        ring
    _ = C * 2 ^ (α + β) * (δ : ℝ≥0∞) ^ α := by
        rw [ENNReal.mul_inv_cancel (by simp [h0]) (by simp [h0]), mul_one]

/-- A set `A` with `μH[α] A < c` has, for every `δ > 0`, a countable cover by sets `tₙ` of diameter
at most `δₙ`, for some radii `0 < δₙ ≤ δ` with `∑ δₙ ^ α < c`. -/
private theorem exists_cover_radii_tsum_lt [MeasurableSpace X] [BorelSpace X] {A : Set X} {α : ℝ}
    {c : ℝ≥0∞} (hA : μH[α] A < c) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ (ι : Type) (_ : Countable ι) (t : ι → Set X) (r : ι → ℝ≥0), A ⊆ ⋃ i, t i ∧
      (∀ i, 0 < r i ∧ r i ≤ δ ∧ ediam (t i) ≤ r i) ∧ ∑' i, (r i : ℝ≥0∞) ^ α < c := by
  have hδ2 : (0 : ℝ≥0∞) < (δ / 2 : ℝ≥0) := ENNReal.coe_pos.2 (half_pos hδ)
  rw [hausdorffMeasure_apply] at hA
  have h := (le_iSup₂ _ hδ2).trans_lt hA
  simp only [iInf_lt_iff] at h
  obtain ⟨t, hAt, htδ, hsum⟩ := h
  -- enlarge the diameters of the nonempty sets to positive radii, at an arbitrarily small cost
  obtain ⟨e, he0, hesum⟩ :=
    ENNReal.exists_pos_sum_of_countable (tsub_pos_of_lt hsum).ne' ℕ
  have hlt (n : ℕ) : ediam (t n) < δ :=
    (htδ n).trans_lt (ENNReal.coe_lt_coe.2 (half_lt_self hδ))
  choose η hη0 hηδ hη using fun n =>
    ENNReal.exists_pos_forall_mem_Icc_rpow_le_add (hlt n) (ENNReal.coe_ne_zero.2 (he0 n).ne') α
  have hr (n : ℕ) : ((ediam (t n) + η n).toNNReal : ℝ≥0∞) = ediam (t n) + η n :=
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (hηδ n))
  refine ⟨{n // (t n).Nonempty}, inferInstance, fun n => t n,
    fun n => (ediam (t n) + η n).toNNReal, fun x hx => ?_, fun n => ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.1 (hAt hx)
    exact mem_iUnion.2 ⟨⟨n, x, hn⟩, hn⟩
  · rw [← ENNReal.coe_pos, hr]
    exact (ENNReal.coe_pos.2 (hη0 n)).trans_le le_add_self
  · rw [← ENNReal.coe_le_coe, hr]
    exact hηδ n
  · rw [hr]
    exact le_self_add
  calc ∑' n : {n // (t n).Nonempty}, ((ediam (t n) + η n).toNNReal : ℝ≥0∞) ^ α
      ≤ ∑' n : {n // (t n).Nonempty}, ((⨆ _ : (t n).Nonempty, ediam (t n) ^ α) + e n) :=
        tsum_le_tsum fun n => by
          rw [hr, ciSup_pos n.property]
          exact hη n _ ⟨le_self_add, le_rfl⟩
    _ ≤ ∑' n, ((⨆ _ : (t n).Nonempty, ediam (t n) ^ α) + e n) :=
        tsum_comp_le_tsum_of_injective Subtype.val_injective
          fun n => (⨆ _ : (t n).Nonempty, ediam (t n) ^ α) + (e n : ℝ≥0∞)
    _ = (∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ α) + ∑' n, (e n : ℝ≥0∞) := tsum_add
    _ < c := by simpa [add_comm] using lt_tsub_iff_left.1 hesum

/-- If `N(ε, B) ≤ C ε ^ (-β)` for `0 < ε ≤ δ` and `μH[α] A` is finite, then `A ×ˢ B` has a countable
cover by sets of diameter at most `2 δ` with `(α + β)`-dimensional sum at most
`C * 2 ^ (α + β) * (μH[α] A + δ)`. -/
private theorem exists_cover_prod_tsum_le {Y : Type v} [EMetricSpace Y] [MeasurableSpace X]
    [BorelSpace X] {A : Set X} {B : Set Y} {C β δ : ℝ≥0} {α : ℝ}
    (hα : 0 ≤ α) (hA : μH[α] A ≠ ∞) (hδ : 0 < δ)
    (hB : ∀ ε : ℝ≥0, 0 < ε → ε ≤ δ →
      (coveringNumber ε B : ℝ≥0∞) ≤ C * (ε : ℝ≥0∞)⁻¹ ^ (β : ℝ)) :
    ∃ (ι : Type v) (_ : Countable ι) (t : ι → Set (X × Y)), A ×ˢ B ⊆ ⋃ i, t i ∧
      (∀ i, ediam (t i) ≤ 2 * δ) ∧
      ∑' i, ediam (t i) ^ (α + β) ≤ C * 2 ^ (α + β) * (μH[α] A + δ) := by
  obtain ⟨ι, hι, t, r, hAt, hr, hsum⟩ :=
    exists_cover_radii_tsum_lt (ENNReal.lt_add_right hA (ENNReal.coe_ne_zero.2 hδ.ne')) hδ
  have hBr (i : ι) := hB (r i) (hr i).1 (hr i).2.1
  have hfin (i : ι) : coveringNumber (r i) B ≠ ⊤ := ENat.toENNReal_ne_top.1 <|
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg β.coe_nonneg
        (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 (hr i).1.ne')))) (hBr i)
  have (i : ι) : Countable (minimalCover (r i) B) := finite_minimalCover.countable.to_subtype
  refine ⟨Σ i, minimalCover (r i) B, inferInstance,
    fun p => t p.1 ×ˢ closedEBall (p.2 : Y) (r p.1), fun p hp => ?_, fun p => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hAt hp.1)
    obtain ⟨y, hy, hpy⟩ := isCover_minimalCover (hfin i) hp.2
    exact mem_iUnion.2 ⟨⟨i, y, hy⟩, hi, hpy⟩
  · refine (ediam_prod_closedEBall_le (hr p.1).2.2 _).trans ?_
    gcongr
    exact (hr p.1).2.1
  · rw [tsum_sigma']
    calc _ ≤ ∑' i, C * 2 ^ (α + β) * (r i : ℝ≥0∞) ^ α := tsum_le_tsum fun i =>
          tsum_ediam_prod_closedEBall_le hα (hr i).1 (hr i).2.2 (hBr i)
      _ ≤ C * 2 ^ (α + β) * (μH[α] A + δ) := by
          rw [ENNReal.tsum_mul_left]
          gcongr

/-- If the covering numbers of `B` satisfy `N(ε, B) ≤ C ε ^ (-β)` for all small `ε > 0`, then
`μH[α + β] (A ×ˢ B) ≤ C * 2 ^ (α + β) * μH[α] A` for every set `A`, the product carrying the
maximum distance. -/
theorem hausdorffMeasure_prod_le [MeasurableSpace X] [BorelSpace X] [MeasurableSpace (X × Y)]
    [BorelSpace (X × Y)] (A : Set X) {B : Set Y} {C β : ℝ≥0} (α : ℝ)
    (hB : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, (coveringNumber ε B : ℝ≥0∞) ≤ C * (ε : ℝ≥0∞)⁻¹ ^ (β : ℝ)) :
    μH[α + β] (A ×ˢ B) ≤ C * 2 ^ (α + β) * μH[α] A := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  rcases eq_or_ne C 0 with rfl | hC
  · -- the covering numbers of `B` vanish, so `B` is empty
    obtain ⟨ε, hε⟩ := hB.exists
    have hB0 : B = ∅ := by simpa using hε
    simp [hB0]
  rcases eq_or_ne (μH[α] A) ∞ with hA | hA
  · have h2 : (2 : ℝ≥0∞) ^ (α + β) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff]
    simp [hA, hC, h2]
  have hα : 0 ≤ α := by
    by_contra! hα
    exact (hausdorffMeasure_zero_or_top hα A).elim
      (one_pos.trans_le (one_le_hausdorffMeasure_zero_of_nonempty hAne)).ne' hA
  -- covers of `A ×ˢ B` at scales `u k → 0` below which the covering numbers of `B` are bounded
  obtain ⟨ε₀, hε₀, hBε⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hB
  obtain ⟨u, -, hu, hu0⟩ := exists_seq_strictAnti_tendsto' (mem_Ioi.1 hε₀)
  have hu0' : Tendsto (fun k => (u k : ℝ≥0∞)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_coe.2 hu0
  choose ι hι t hcov hdiam hsum using fun k => exists_cover_prod_tsum_le (B := B) hα hA (hu k).1
    fun ε hε hεk => hBε ⟨hε, hεk.trans_lt (hu k).2⟩
  have hc : (C : ℝ≥0∞) * 2 ^ (α + β) ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (add_nonneg hα β.coe_nonneg) ENNReal.ofNat_ne_top)
  have hlim : Tendsto (fun k => C * 2 ^ (α + β) * (μH[α] A + u k)) atTop
      (𝓝 (C * 2 ^ (α + β) * μH[α] A)) := by
    simpa using ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hu0') (Or.inr hc)
  calc μH[α + β] (A ×ˢ B)
      ≤ liminf (fun k => ∑' i, ediam (t k i) ^ (α + β)) atTop :=
        hausdorffMeasure_le_liminf_tsum _ _ (fun k => 2 * (u k : ℝ≥0∞))
          (by simpa using ENNReal.Tendsto.const_mul hu0' (Or.inr ENNReal.ofNat_ne_top)) t
          (.of_forall hdiam) (.of_forall hcov)
    _ ≤ liminf (fun k => C * 2 ^ (α + β) * (μH[α] A + u k)) atTop :=
        liminf_le_liminf (.of_forall hsum)
    _ = C * 2 ^ (α + β) * μH[α] A := hlim.liminf_eq

/-- **The upper product inequality.** For arbitrary sets `A` and `B` in extended metric spaces, the
product carrying the maximum distance, `dimH (A ×ˢ B) ≤ dimH A + upperBoxDim B`. -/
theorem dimH_prod_le (A : Set X) (B : Set Y) : dimH (A ×ˢ B) ≤ dimH A + upperBoxDim B := by
  borelize X
  borelize (X × Y)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt => ?_
  obtain ⟨hA, hB⟩ := ENNReal.add_lt_top.1 hlt
  lift dimH A to ℝ≥0 using hA.ne with a ha
  lift upperBoxDim B to ℝ≥0 using hB.ne with b hb
  -- the exponents `a + ε / 2` and `b + ε / 2` exceed the two dimensions
  have hε2 : 0 < ε / 2 := half_pos hε
  have hA0 : μH[(a + ε / 2 : ℝ≥0)] A = 0 :=
    hausdorffMeasure_of_dimH_lt (by rw [← ha]; exact_mod_cast lt_add_of_pos_right a hε2)
  have hBN := eventually_coveringNumber_le_of_upperBoxDim_lt (A := B) (d := b + ε / 2)
    (by rw [← hb]; exact_mod_cast lt_add_of_pos_right b hε2)
  have h := hausdorffMeasure_prod_le A (B := B) (C := 1) (β := b + ε / 2) (a + ε / 2 : ℝ≥0)
    (by simpa using hBN)
  rw [hA0, mul_zero, nonpos_iff_eq_zero, ← NNReal.coe_add] at h
  refine (dimH_le_of_hausdorffMeasure_ne_top (h.trans_ne ENNReal.zero_ne_top)).trans_eq ?_
  rw [← ENNReal.coe_add, ← ENNReal.coe_add, add_add_add_comm, add_halves]

/-- The upper product inequality with the roles of the factors exchanged:
`dimH (A ×ˢ B) ≤ upperBoxDim A + dimH B`. -/
theorem dimH_prod_le' (A : Set X) (B : Set Y) : dimH (A ×ˢ B) ≤ upperBoxDim A + dimH B := by
  have hswap : Isometry (Prod.swap : Y × X → X × Y) := fun p q => by
    simp [Prod.edist_eq, max_comm]
  rw [← image_swap_prod, hswap.dimH_image, add_comm]
  exact dimH_prod_le B A

end Upper

section Lower

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {A : Set E} {B : Set F}

/-- The product of two compact sets of nonzero `α`- and `β`-dimensional Hausdorff measure, with
`α, β ≥ 0`, has nonzero `(α + β)`-dimensional Hausdorff measure. -/
private theorem hausdorffMeasure_prod_ne_zero_of_isCompact [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F] (hA : IsCompact A) (hB : IsCompact B) {α β : ℝ≥0}
    (hα : μH[α] A ≠ 0) (hβ : μH[β] B ≠ 0) : μH[α + β] (A ×ˢ B) ≠ 0 := by
  obtain ⟨μ, _, hμA, -, hμr⟩ := exists_frostman_measure hA α.coe_nonneg hα
  obtain ⟨ν, _, hνB, -, hνr⟩ := exists_frostman_measure hB β.coe_nonneg hβ
  -- closed balls of the product are products of closed balls
  have hball (p : E × F) (r : ℝ) :
      μ.prod ν (closedBall p r) ≤ (1 : ℝ≥0) * ENNReal.ofReal r ^ ((α + β : ℝ≥0) : ℝ) := by
    rw [← closedBall_prod_same, prod_prod, ENNReal.coe_one, one_mul, NNReal.coe_add,
      ENNReal.rpow_add_of_nonneg _ _ α.coe_nonneg β.coe_nonneg]
    exact mul_le_mul' (hμr _ r) (hνr _ r)
  have hle : μ.prod ν ≤ μH[α + β] := le_hausdorffMeasure _ _ 1 one_pos fun s _ => by
    simpa using (measure_mono subset_closure).trans (measure_closure_le_mul_ediam_rpow hball s)
  refine ((pos_iff_ne_zero.2 ?_).trans_le (hle _)).ne'
  rw [prod_prod]
  exact mul_ne_zero hμA hνB

/-- If a σ-compact set `A` has `μH[α] A ≠ 0`, then some compact `K ⊆ A` has `μH[max α 0] K ≠ 0`. -/
private theorem exists_isCompact_subset_hausdorffMeasure_ne_zero {X : Type*}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] {A : Set X} (hA : IsSigmaCompact A)
    {α : ℝ} (hα : μH[α] A ≠ 0) :
    ∃ K ⊆ A, IsCompact K ∧ μH[α.toNNReal] K ≠ 0 := by
  have h : μH[α.toNNReal] A ≠ 0 := by
    rcases le_total 0 α with h | h
    · rwa [Real.coe_toNNReal α h]
    · rw [Real.toNNReal_of_nonpos h, NNReal.coe_zero]
      exact (one_pos.trans_le (one_le_hausdorffMeasure_zero_of_nonempty
        (nonempty_of_measure_ne_zero hα))).ne'
  obtain ⟨K, hK, rfl⟩ := hA
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null h
  exact ⟨K n, subset_iUnion K n, hK n, hn.ne'⟩

/-- The product of two σ-compact sets of nonzero `α`- and `β`-dimensional Hausdorff measure in
finite-dimensional real normed spaces has nonzero `(α + β)`-dimensional Hausdorff measure. -/
theorem _root_.IsSigmaCompact.hausdorffMeasure_prod_ne_zero [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F] (hA : IsSigmaCompact A) (hB : IsSigmaCompact B) {α β : ℝ}
    (hα : μH[α] A ≠ 0) (hβ : μH[β] B ≠ 0) : μH[α + β] (A ×ˢ B) ≠ 0 := by
  obtain ⟨K, hKA, hK, hαK⟩ := exists_isCompact_subset_hausdorffMeasure_ne_zero hA hα
  obtain ⟨L, hLB, hL, hβL⟩ := exists_isCompact_subset_hausdorffMeasure_ne_zero hB hβ
  refine ((pos_iff_ne_zero.2 (hausdorffMeasure_prod_ne_zero_of_isCompact hK hL hαK hβL)).trans_le
    ((measure_mono (prod_mono hKA hLB)).trans (hausdorffMeasure_mono ?_ _))).ne'
  exact add_le_add (Real.le_coe_toNNReal α) (Real.le_coe_toNNReal β)

/-- **Marstrand's product theorem.** For nonempty σ-compact sets `A` and `B` in finite-dimensional
real normed spaces, for instance compact or closed ones, `dimH A + dimH B ≤ dimH (A ×ˢ B)`, the
product carrying the maximum distance. -/
theorem _root_.IsSigmaCompact.add_dimH_le_dimH_prod (hA : IsSigmaCompact A)
    (hB : IsSigmaCompact B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    dimH A + dimH B ≤ dimH (A ×ˢ B) := by
  borelize E
  borelize F
  rw [dimH_eq_iSup_hausdorffMeasure_ne_zero A, dimH_eq_iSup_hausdorffMeasure_ne_zero B]
  -- the exponent `0` qualifies for both suprema, the sets being nonempty
  have hA0 := (one_pos.trans_le (one_le_hausdorffMeasure_zero_of_nonempty hAne)).ne'
  have hB0 := (one_pos.trans_le (one_le_hausdorffMeasure_zero_of_nonempty hBne)).ne'
  refine ENNReal.biSup_add_biSup_le' (by exact ⟨0, hA0⟩) (by exact ⟨0, hB0⟩) fun α hα β hβ => ?_
  exact_mod_cast le_dimH_of_hausdorffMeasure_ne_zero (d := α + β)
    (by simpa using hA.hausdorffMeasure_prod_ne_zero hB hα hβ)

/-- The Hausdorff dimension of a product of nonempty σ-compact sets is the sum of the dimensions
as soon as the Hausdorff and upper box-counting dimensions of the second one agree. -/
theorem _root_.IsSigmaCompact.dimH_prod_eq_add (hA : IsSigmaCompact A) (hB : IsSigmaCompact B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (h : upperBoxDim B = dimH B) :
    dimH (A ×ˢ B) = dimH A + dimH B :=
  le_antisymm (h ▸ dimH_prod_le A B) (hA.add_dimH_le_dimH_prod hB hAne hBne)

end Lower

end TauCeti
