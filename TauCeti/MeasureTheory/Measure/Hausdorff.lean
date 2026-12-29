/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Measure.Count.Basic
import TauCeti.Topology.MetricSpace.Antilipschitz.Basic

/-!
# Hausdorff measure

Results on the `d`-dimensional Hausdorff measure `μH[d]`: it is counting measure in dimension
zero, the fiber measures of a map continuous on a compact or σ-compact set are measurable, and
countable covers by closed balls of small radii bound `μH[d]` from above. Inverse-Lipschitz
control on a set gives a lower image-measure bound. Lipschitz and inverse-Lipschitz maps compare
`μH[d]` on an image with the push-forward of `μH[d]` on the parameter set, and hence `Lᵖ(μH[d])`
norms of a function and of its pullback; these are the change-of-variables inequalities for
surface integrals over images of a reference set. Lipschitz and inverse-Lipschitz maps
transport a.e. assertions forward and backward respectively, giving null-set and a.e.
equivalences for bi-Lipschitz parametrizations in every nonnegative real dimension. A map that
multiplies all distances by the same factor `K ≠ 0`, a similarity of ratio `K`, multiplies
`μH[d]` by `K ^ d` for `d ≥ 0`.
The image bound for Hölder maps needs the Hölder condition only near each point.
No measurability of the parameter set or its image is required for these transport results.

## Zero-dimensional Hausdorff measure

Zero-dimensional Hausdorff measure `μH[0]` is counting measure on every extended metric Borel
space: each singleton has measure `1`, so finite sets are counted by finite additivity, and an
infinite set contains finite subsets of every cardinality, so its measure is `∞`.

## Fiber measures on compact sets

If `K` is a compact subset of an extended metric space and `f` is continuous on `K` with values in
a Hausdorff space, then `y ↦ μH[d] (K ∩ f ⁻¹' {y})` is Borel measurable for every real `d`. The
same follows for σ-compact sets, by continuity of measures from below, and up to `μ`-null sets when
`A` contains a σ-compact subset `S` whose complement `A \ S` has `μH[d]`-null fibers `μ`-almost
everywhere. These are the fiber measures integrated by the coarea formula.

Fix a scale `r`. Write `H_r (s)` for the approximate Hausdorff content of `s` at scale `r`,
the infimum of `∑ i, diam (t i) ^ d` over countable covers of `s` by sets of diameter at most
`r`, and `G_r (s)` for the same infimum over covers by *open* sets. For a compact set `K`, the
function `y ↦ G_r (K ∩ f ⁻¹' {y})` is upper semicontinuous. Indeed, if an open set `U` contains
the fiber over `y`, then the image under `f` of the compact set `K \ U` is closed and misses `y`,
so `U` also contains the fibers over all `y'` near `y`. Enlarging each set of a cover to a small
open neighbourhood gives `H_r ≤ G_r ≤ H_r'` for `r' < r`. Hence
`μH[d] (s) = ⨆ r > 0, H_r (s)` is the countable supremum `⨆ k, G_(1 / k) (s)` of upper
semicontinuous functions of `y`.

The comparison of `H_r` with `G_r` also shows that covers by open sets compute `μH[d]`: if
`μH[d] s < M`, then `s` has countable covers by arbitrarily small open sets with
`∑ i, diam (t i) ^ d < M` (`TauCeti.exists_isOpen_cover_tsum_ediam_rpow_lt`).

## Covers by closed balls

In a metric space, `μH[d] A ≤ M` as soon as `A` has countable covers by closed balls of arbitrarily
small radii `rᵢ` with `∑ (2 rᵢ) ^ d` arbitrarily close to `M`, since a closed ball of radius `r` has
diameter at most `2 r`. Conversely, if `μH[d] A ≠ 0` with `d ≥ 0`, the sums `∑ ediam (tᵢ) ^ d`
over all countable covers of `A`, of any size, are bounded below by a positive constant: this is
the lower bound that Frostman's lemma needs, since its covers by dyadic cubes are not small.

## Volume in real coordinates

For the maximum norm on a finite product of real lines, a Lipschitz map with constant
`K` expands volume by at most `K` to the power of the dimension. An antilipschitz bound
gives the corresponding estimate on preimages within the domain.

## Main declarations

* `LipschitzOnWith.volume_image_le` bounds the volume of an image.
* `AntilipschitzWith.volume_inter_preimage_le` bounds the volume of a preimage.

* `AntilipschitzWith.le_hausdorffMeasure_image_of_domRestrict`: localized lower image-measure bound.
* `AntilipschitzWith.ae_hausdorffMeasure_of_image` and
  `LipschitzOnWith.ae_hausdorffMeasure_image`: one-sided a.e. transport.
* `LipschitzOnWith.hausdorffMeasure_image_eq_zero_iff` and
  `LipschitzOnWith.ae_hausdorffMeasure_image_iff`: bi-Lipschitz null-set and a.e. transport.
* `LipschitzOnWith.hausdorffMeasure_image_lt_top`: a Lipschitz image of a bounded subset of a
  finite-dimensional real normed space `E` has finite `μH[dim E]`.
* `LipschitzOnWith.restrict_image_hausdorffMeasure_le` and
  `AntilipschitzWith.map_restrict_hausdorffMeasure_le`: comparison of `μH[d]` on `f '' s` with
  the push-forward of `μH[d]` on `s`, with factor `K ^ d` for a `K`-Lipschitz map and `L ^ d` in
  the other direction for an `L`-inverse-Lipschitz one.
* `LipschitzOnWith.eLpNorm_restrict_image_smul_hausdorffMeasure_le` and
  `AntilipschitzWith.eLpNorm_comp_restrict_smul_hausdorffMeasure_le`: the resulting two-sided
  comparison of `Lᵖ(μH[d])` norms of `g` on `f '' s` and of `g ∘ f` on `s`.
* `TauCeti.hausdorffMeasure_image_of_edist_eq`: a map scaling all distances by `K ≠ 0` scales
  `μH[d]` by `K ^ d` for `d ≥ 0`.
* `TauCeti.hausdorffMeasure_image_le_of_locally_holder_on`: a map that is Hölder near each point
  of `s`, with constant `C` and exponent `r > 0`, satisfies `μH[d] (f '' s) ≤ C ^ d * μH[r * d] s`.
* `TauCeti.hausdorffMeasure_zero_eq_count`: zero-dimensional Hausdorff measure is counting
  measure, and `TauCeti.hausdorffMeasure_zero_apply`: it gives `encard` on every set.
* `IsCompact.measurable_hausdorffMeasure_inter_preimage`: fiber measures of a continuous map on a
  compact set are measurable.
* `IsSigmaCompact.measurable_hausdorffMeasure_inter_preimage`: the same on a σ-compact set.
* `TauCeti.aemeasurable_hausdorffMeasure_inter_preimage_of_ae_eq_zero`: almost-everywhere
  measurability of fiber measures when `A` contains a σ-compact subset `S` on which `f` is
  continuous and `A \ S` has almost-everywhere null fibers.
* `TauCeti.exists_isOpen_cover_tsum_ediam_rpow_lt`: if `μH[d] s < M`, then `s` has countable covers
  by arbitrarily small open sets with `d`-dimensional sum less than `M`.
* `IsCompact.le_hausdorffMeasure_of_forall_finset_cover`: a lower bound for `μH[d]` of a compact set
  from finite covers by small sets.
* `TauCeti.hausdorffMeasure_le_of_forall_exists_closedBall_cover`: an upper bound for `μH[d]` from
  countable covers by small closed balls.
* `TauCeti.exists_pos_forall_le_tsum_ediam_rpow`: a set of nonzero `μH[d]`, `d ≥ 0`, has
  `d`-dimensional cover sums bounded below by a positive constant, for covers of any size.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  §3.4.1 (measurability of the fiber measures in the coarea formula).
* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Proposition 1.2.6 (covers of any size).
-/

public section

open Set MeasureTheory Measure Metric Filter
open scoped ENNReal NNReal Topology

namespace AntilipschitzWith

variable {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {L : ℝ≥0} {f : X → Y} {s : Set X}

/-- Inverse-Lipschitz control on `s` bounds its raw Hausdorff measure by that of its image. -/
theorem le_hausdorffMeasure_image_of_domRestrict
    (hi : AntilipschitzWith L (s.domRestrict f)) {d : ℝ} (hd : 0 ≤ d) :
    μH[d] s ≤ (L : ℝ≥0∞) ^ d * μH[d] (f '' s) := by
  have hle := hi.le_hausdorffMeasure_image hd Set.univ
  rw [← isometry_subtypeVal.hausdorffMeasure_image (Or.inl hd) (Set.univ : Set s),
    Set.image_univ, Subtype.range_coe, Set.image_univ, Set.range_domRestrict] at hle
  exact hle

/-- Inverse-Lipschitz control on a parameter set pulls a.e. assertions on its image back
for raw Hausdorff measure. No Lipschitz hypothesis on the parametrization is needed. -/
theorem ae_hausdorffMeasure_of_image (hi : AntilipschitzWith L (s.domRestrict f))
    {d : ℝ} (hd : 0 ≤ d) {p : Y → Prop}
    (h : ∀ᵐ y ∂(μH[d] : Measure Y), y ∈ f '' s → p y) :
    ∀ᵐ x ∂(μH[d] : Measure X), x ∈ s → p (f x) := by
  simp only [ae_iff, not_imp, ofPred_and, ofPred_mem_eq] at h ⊢
  rw [← Set.image_inter_preimage f s {y | ¬p y}] at h
  rw [← Set.preimage_ofPred_eq (f := f) (p := fun y => ¬p y)]
  have hle := (hi.domRestrict_mono Set.inter_subset_left).le_hausdorffMeasure_image_of_domRestrict
    (s := s ∩ f ⁻¹' {y | ¬p y}) hd
  exact nonpos_iff_eq_zero.mp (hle.trans_eq (by rw [h, mul_zero]))

/-- **Push-forward of Hausdorff measure under an inverse-Lipschitz map.** If `f` is
`L`-inverse-Lipschitz on `s`, then the push-forward under `f` of `μH[d]` restricted to `s` is at
most `L ^ d` times `μH[d]` restricted to `f '' s`, for every `d ≥ 0`. -/
theorem map_restrict_hausdorffMeasure_le (hi : AntilipschitzWith L (s.domRestrict f)) {d : ℝ}
    (hfm : AEMeasurable f (μH[d].restrict s)) (hd : 0 ≤ d) :
    (μH[d].restrict s).map f ≤ ((L : ℝ≥0∞) ^ d) • (μH[d] : Measure Y).restrict (f '' s) := by
  refine Measure.le_iff.2 fun t ht ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hfm ht,
    Measure.restrict_apply₀ (hfm.nullMeasurableSet_preimage ht), smul_apply, smul_eq_mul,
    Measure.restrict_apply ht, ← Set.image_preimage_inter]
  exact (hi.domRestrict_mono Set.inter_subset_right).le_hausdorffMeasure_image_of_domRestrict hd

/-- For a finite nonnegative multiple of Hausdorff measure of dimension `d ≥ 0`,
the `Lᵖ` seminorm of a pullback along an `L`-inverse-Lipschitz map is at most
`(L ^ d) ^ (1 / p).toReal` times the seminorm on the image. The exponent is zero for
`p = 0` and `p = ∞`. The map must be a.e. measurable
for the raw Hausdorff measure restricted to its source set. -/
theorem eLpNorm_comp_restrict_smul_hausdorffMeasure_le {ε : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] (hi : AntilipschitzWith L (s.domRestrict f)) {d : ℝ} {c : ℝ≥0}
    (hfm : AEMeasurable f (μH[d].restrict s)) (hd : 0 ≤ d) {g : Y → ε}
    (p : ℝ≥0∞) :
    eLpNorm (g ∘ f) p ((c • μH[d]).restrict s) ≤
      ((L : ℝ≥0∞) ^ d) ^ (1 / p).toReal * eLpNorm g p ((c • μH[d]).restrict (f '' s)) := by
  refine eLpNorm_comp_le_of_map_le_smul
    (Measure.restrict_smul c _ _ ▸ hfm.smul_measure c) ?_ p
  simpa only [Measure.restrict_smul, Measure.map_smul _ hfm, smul_comm c] using
    smul_le_smul_left c (hi.map_restrict_hausdorffMeasure_le hfm hd)

end AntilipschitzWith

namespace LipschitzOnWith

variable {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {K L : ℝ≥0} {f : X → Y} {s : Set X}

/-- A bi-Lipschitz parametrization preserves and reflects raw Hausdorff null sets in every
nonnegative real dimension, without measurability assumptions on the parameter set. -/
theorem hausdorffMeasure_image_eq_zero_iff
    (hf : LipschitzOnWith K f s) (hi : AntilipschitzWith L (s.domRestrict f))
    {d : ℝ} (hd : 0 ≤ d) : μH[d] (f '' s) = 0 ↔ μH[d] s = 0 := by
  constructor
  · intro h
    exact nonpos_iff_eq_zero.mp ((hi.le_hausdorffMeasure_image_of_domRestrict hd).trans_eq
      (by simp [h]))
  · intro h
    exact nonpos_iff_eq_zero.mp ((hf.hausdorffMeasure_image_le hd).trans_eq (by simp [h]))

/-- Lipschitz maps send parameter-a.e. assertions to image-a.e. assertions for raw Hausdorff
measure. No inverse-Lipschitz or injectivity hypothesis is needed. -/
theorem ae_hausdorffMeasure_image (hf : LipschitzOnWith K f s) {d : ℝ} (hd : 0 ≤ d)
    {p : Y → Prop} (h : ∀ᵐ x ∂(μH[d] : Measure X), x ∈ s → p (f x)) :
    ∀ᵐ y ∂(μH[d] : Measure Y), y ∈ f '' s → p y := by
  simp only [ae_iff, not_imp, ofPred_and, ofPred_mem_eq] at h ⊢
  rw [← Set.preimage_ofPred_eq (f := f) (p := fun y => ¬p y)] at h
  rw [← Set.image_inter_preimage f s {y | ¬p y}]
  exact nonpos_iff_eq_zero.mp
    (((hf.mono Set.inter_subset_left).hausdorffMeasure_image_le hd).trans_eq
      (by rw [h, mul_zero]))

/-- Almost-everywhere assertions on a bi-Lipschitz image are equivalent to their pullbacks
for raw Hausdorff measure in any nonnegative real dimension. -/
theorem ae_hausdorffMeasure_image_iff (hf : LipschitzOnWith K f s)
    (hi : AntilipschitzWith L (s.domRestrict f)) {d : ℝ} (hd : 0 ≤ d) {p : Y → Prop} :
    (∀ᵐ y ∂(μH[d] : Measure Y), y ∈ f '' s → p y) ↔
      ∀ᵐ x ∂(μH[d] : Measure X), x ∈ s → p (f x) := by
  exact ⟨hi.ae_hausdorffMeasure_of_image hd, hf.ae_hausdorffMeasure_image hd⟩

/-- **Lipschitz images of bounded sets have finite Hausdorff measure in the source dimension.**
If `f` is Lipschitz on a bounded subset `s` of a finite-dimensional real normed space `E`, then
`f '' s` has finite `μH[dim E]`: the image measure is at most `K ^ dim E` times `μH[dim E] s`,
which is finite since `μH[dim E]` is an additive Haar measure on `E`. -/
theorem hausdorffMeasure_image_lt_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → Y} {s : Set E}
    (hf : LipschitzOnWith K f s) (hs : Bornology.IsBounded s) :
    μH[Module.finrank ℝ E] (f '' s) < ∞ :=
  (hf.hausdorffMeasure_image_le (Nat.cast_nonneg _)).trans_lt
    (ENNReal.mul_lt_top (by finiteness) hs.measure_lt_top)

/-- **Hausdorff measure on a Lipschitz image.** If `f` is `K`-Lipschitz on `s`, then `μH[d]`
restricted to `f '' s` is at most `K ^ d` times the push-forward under `f` of `μH[d]` restricted
to `s`, for every `d ≥ 0`. No injectivity of `f` is needed. -/
theorem restrict_image_hausdorffMeasure_le (hf : LipschitzOnWith K f s) {d : ℝ}
    (hfm : AEMeasurable f (μH[d].restrict s)) (hd : 0 ≤ d) :
    (μH[d] : Measure Y).restrict (f '' s) ≤ ((K : ℝ≥0∞) ^ d) • (μH[d].restrict s).map f := by
  refine Measure.le_iff.2 fun t ht ↦ ?_
  rw [Measure.restrict_apply ht, smul_apply, smul_eq_mul,
    Measure.map_apply_of_aemeasurable hfm ht, ← Set.image_preimage_inter]
  exact ((hf.mono Set.inter_subset_right).hausdorffMeasure_image_le hd).trans
    (mul_le_mul_right (Measure.le_restrict_apply _ _) _)

/-- For a finite nonnegative multiple of Hausdorff measure in dimension `d ≥ 0`, the `Lᵖ`
seminorm on the image of a `K`-Lipschitz map is at most `(K ^ d) ^ (1 / p)` times the seminorm
of the pullback. The map is a.e. measurable on the source for Hausdorff measure, and the
function is a.e. strongly measurable for the pushforward of the scaled source measure. -/
theorem eLpNorm_restrict_image_smul_hausdorffMeasure_le {ε : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] (hf : LipschitzOnWith K f s) {d : ℝ} {c : NNReal}
    (hfm : AEMeasurable f (μH[d].restrict s)) (hd : 0 ≤ d) {g : Y → ε}
    (hg : AEStronglyMeasurable g (((c • μH[d]).restrict s).map f)) (p : ℝ≥0∞) :
    eLpNorm g p ((c • μH[d]).restrict (f '' s)) ≤
      ((K : ℝ≥0∞) ^ d) ^ (1 / p).toReal *
        eLpNorm (g ∘ f) p ((c • μH[d]).restrict s) := by
  rw [← eLpNorm_map_measure hg (Measure.restrict_smul c _ _ ▸ hfm.smul_measure c)]
  apply eLpNorm_le_of_measure_le_smul
  simpa only [Measure.restrict_smul, Measure.map_smul _ hfm, smul_comm c] using
    (smul_le_smul_left c (hf.restrict_image_hausdorffMeasure_le hfm hd))

end LipschitzOnWith

namespace TauCeti

/-- Zero-dimensional Hausdorff measure is counting measure. Thus the normalized Euclidean
Hausdorff measure `μHE[0]` also counts points, by `euclideanHausdorffMeasure_zero`. -/
@[simp]
theorem hausdorffMeasure_zero_eq_count {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] : (μH[0] : Measure X) = count := by
  have hfinite (s : Set X) (hs : s.Finite) : μH[0] s = count s := by
    simpa [count_apply_finite _ hs] using
      (sum_measure_singleton (μ := μH[0]) (s := hs.toFinset)).symm
  ext s _
  rcases s.finite_or_infinite with hfin | hinf
  · exact hfinite s hfin
  · rw [count_apply_infinite hinf]
    refine top_unique (le_of_tendsto' ENNReal.tendsto_nat_nhds_top fun n ↦ ?_)
    obtain ⟨t, ht, htcard⟩ := hinf.exists_subset_card_eq n
    calc
      (n : ℝ≥0∞) = count (t : Set X) := by simp [htcard]
      _ = μH[0] (t : Set X) := (hfinite t t.finite_toSet).symm
      _ ≤ μH[0] s := measure_mono ht

/-- Zero-dimensional Hausdorff measure counts the points of any set, measurable or not. -/
theorem hausdorffMeasure_zero_apply {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (s : Set X) : μH[0] s = s.encard := by
  rw [hausdorffMeasure_zero_eq_count]
  simpa using Measure.restrict_count_apply .univ s

/-- A map multiplying every extended distance by the same factor `K ≠ 0` multiplies the
`d`-dimensional Hausdorff measure of every set by `K ^ d`, for `d ≥ 0`. -/
theorem hausdorffMeasure_image_of_edist_eq {X Y : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} {K : ℝ≥0}
    (hK : K ≠ 0) (hf : ∀ x y, edist (f x) (f y) = K * edist x y) {d : ℝ} (hd : 0 ≤ d)
    (s : Set X) : μH[d] (f '' s) = (K : ℝ≥0∞) ^ d * μH[d] s := by
  have hlip : LipschitzWith K f := fun x y ↦ (hf x y).le
  have hanti : AntilipschitzWith K⁻¹ f := fun x y ↦ by
    rw [hf, ← mul_assoc]
    simp [hK, ENNReal.inv_mul_cancel]
  refine le_antisymm (hlip.hausdorffMeasure_image_le hd s) ?_
  have hKd : (K : ℝ≥0∞) ^ d * ((K⁻¹ : ℝ≥0) : ℝ≥0∞) ^ d = 1 := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hd]
    simp [hK, ENNReal.mul_inv_cancel]
  calc (K : ℝ≥0∞) ^ d * μH[d] s
      ≤ (K : ℝ≥0∞) ^ d * (((K⁻¹ : ℝ≥0) : ℝ≥0∞) ^ d * μH[d] (f '' s)) := by
        gcongr
        exact hanti.le_hausdorffMeasure_image hd s
    _ = μH[d] (f '' s) := by rw [← mul_assoc, hKd, one_mul]

/-- **Hausdorff measure of a locally Hölder image.** If every point of `s` has a neighbourhood
within `s` on which `f` is Hölder continuous with constant `C` and exponent `r > 0`, the same for
all points, then `μH[d] (f '' s) ≤ C ^ d * μH[r * d] s` for `d ≥ 0`. This is the local form of
`HolderOnWith.hausdorffMeasure_image_le`; the set `s` need not be measurable. -/
theorem hausdorffMeasure_image_le_of_locally_holder_on {X Y : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [EMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {C r : ℝ≥0} {f : X → Y} {s : Set X} (hr : 0 < r)
    (hf : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, HolderOnWith C r f t) {d : ℝ} (hd : 0 ≤ d) :
    μH[d] (f '' s) ≤ (C : ℝ≥0∞) ^ d * μH[r * d] s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  -- Countably many open sets `V (x n)`, with `x n ∈ s`, cover `s`, and `f` is Hölder on each
  -- `s ∩ V (x n)`. Making them disjoint gives a measurable partition `T` of the cover.
  have hU (x : X) (hx : x ∈ s) : ∃ U, IsOpen U ∧ x ∈ U ∧ HolderOnWith C r f (s ∩ U) := by
    obtain ⟨t, ht, hft⟩ := hf x hx
    obtain ⟨U, hUo, hxU, hUt⟩ := mem_nhdsWithin.1 ht
    exact ⟨U, hUo, hxU, hft.mono (by rwa [inter_comm])⟩
  choose! V hVo hxV hfV using hU
  obtain ⟨c, hcs, hc, hsc⟩ := TopologicalSpace.countable_cover_nhdsWithin
    fun x hx ↦ mem_nhdsWithin_of_mem_nhds ((hVo x hx).mem_nhds (hxV x hx))
  obtain ⟨x, rfl⟩ := hc.exists_eq_range (by
    obtain ⟨y, hy⟩ := hs
    obtain ⟨z, hz, -⟩ := mem_iUnion₂.1 (hsc hy)
    exact ⟨z, hz⟩)
  rw [biUnion_range] at hsc
  have hxs (n : ℕ) : x n ∈ s := hcs (mem_range_self n)
  let T : ℕ → Set X := disjointed fun n ↦ V (x n)
  have hsT : s ⊆ ⋃ n, T n := by rwa [iUnion_disjointed]
  have hTm (n : ℕ) : MeasurableSet (T n) :=
    .disjointed (fun n ↦ (hVo _ (hxs n)).measurableSet) n
  calc μH[d] (f '' s) = μH[d] (⋃ n, f '' (s ∩ T n)) := by
        rw [← image_iUnion, ← inter_iUnion, inter_eq_self_of_subset_left hsT]
    _ ≤ ∑' n, μH[d] (f '' (s ∩ T n)) := measure_iUnion_le _
    _ ≤ ∑' n, (C : ℝ≥0∞) ^ d * μH[r * d] (s ∩ T n) := by
        gcongr with n
        exact ((hfV _ (hxs n)).mono (inter_subset_inter_right s (disjointed_subset _ n)))
          |>.hausdorffMeasure_image_le hr hd
    _ = (C : ℝ≥0∞) ^ d * μH[r * d] s := by
        simp_rw [ENNReal.tsum_mul_left, ← restrict_apply' (hTm _)]
        rw [← sum_apply_of_countable, ← restrict_iUnion (disjoint_disjointed _) hTm,
          restrict_apply' (.iUnion hTm), inter_eq_self_of_subset_left hsT]

end TauCeti

variable {X Y : Type*} [EMetricSpace X]

/-- The approximate `d`-dimensional Hausdorff content of `s` at scale `r`: the infimum of the
`d`-dimensional sums of countable covers of `s` by sets of diameter at most `r`. -/
private noncomputable def content (d : ℝ) (r : ℝ≥0∞) (s : Set X) : ℝ≥0∞ :=
  ⨅ (t : ℕ → Set X) (_ : s ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r),
    ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d

/-- The approximate `d`-dimensional Hausdorff content of `s` at scale `r` computed with covers by
open sets. -/
private noncomputable def openContent (d : ℝ) (r : ℝ≥0∞) (s : Set X) : ℝ≥0∞ :=
  ⨅ (t : ℕ → Set X) (_ : ∀ n, IsOpen (t n)) (_ : s ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r),
    ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d

private theorem content_anti (d : ℝ) {r r' : ℝ≥0∞} (hr : r' ≤ r) (s : Set X) :
    content d r s ≤ content d r' s :=
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun h ↦ ⟨fun n ↦ (h n).trans hr, le_rfl⟩

private theorem content_le_openContent (d : ℝ) (r : ℝ≥0∞) (s : Set X) :
    content d r s ≤ openContent d r s :=
  iInf_mono fun _ ↦ le_iInf fun _ ↦ le_rfl

/-- Enlarging the sets of a cover to small open neighbourhoods shows that covers by open sets of
diameter at most `r` are as efficient as arbitrary covers of diameter at most `r' < r`. -/
private theorem openContent_le_content (d : ℝ) {r r' : ℝ≥0∞} (hr : r' < r) (s : Set X) :
    openContent d r s ≤ content d r' s := by
  refine le_iInf₂ fun t hst ↦ le_iInf fun htr ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨ε', hε'0, hε'⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.2 hε.ne') ℕ
  choose η' hη'0 hηr hηd using fun n ↦ ENNReal.exists_pos_forall_mem_Icc_rpow_le_add
    ((htr n).trans_lt hr) (ENNReal.coe_ne_zero.2 (hε'0 n).ne') d
  -- Thicken by `η' n / 2`, which enlarges the diameter by at most `η' n`.
  set η : ℕ → ℝ≥0 := fun n ↦ η' n / 2
  have hη0 (n : ℕ) : 0 < η n := half_pos (hη'0 n)
  have hdiam (n : ℕ) : ediam (thickening (η n) (t n)) ≤ ediam (t n) + η' n := by
    refine (ediam_thickening_le _).trans_eq ?_
    rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul, mul_div_cancel₀ _ two_ne_zero]
  calc openContent d r s
      ≤ ∑' n, ⨆ _ : (thickening (η n) (t n)).Nonempty, ediam (thickening (η n) (t n)) ^ d :=
        iInf_le_of_le (fun n ↦ thickening (η n) (t n)) <| iInf_le_of_le (fun _ ↦ isOpen_thickening)
          <| iInf_le_of_le (hst.trans (iUnion_mono fun n ↦ self_subset_thickening
            (NNReal.coe_pos.2 (hη0 n)) _)) <| iInf_le_of_le (fun n ↦ (hdiam n).trans (hηr n)) le_rfl
    _ ≤ ∑' n, ((⨆ _ : (t n).Nonempty, ediam (t n) ^ d) + ε' n) := by
        refine _root_.tsum_le_tsum fun n ↦ iSup_le fun hne ↦ ?_
        have hne' : (t n).Nonempty :=
          (thickening_nonempty_iff_of_pos (NNReal.coe_pos.2 (hη0 n))).1 hne
        rw [iSup_pos hne']
        exact hηd n _ ⟨ediam_mono (self_subset_thickening (NNReal.coe_pos.2 (hη0 n)) _),
          hdiam n⟩
    _ = (∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d) + ∑' n, (ε' n : ℝ≥0∞) := _root_.tsum_add
    _ ≤ (∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d) + ε := by gcongr

/-- The open-cover content of the fibers of a map continuous on a compact set is upper
semicontinuous in the base point. -/
private theorem upperSemicontinuous_openContent [TopologicalSpace Y] [T2Space Y] {f : X → Y}
    {K : Set X} (hK : IsCompact K) (hf : ContinuousOn f K) (d : ℝ) (r : ℝ≥0∞) :
    UpperSemicontinuous fun y ↦ openContent d r (K ∩ f ⁻¹' {y}) := by
  intro y a ha
  simp only [openContent, iInf_lt_iff] at ha
  obtain ⟨t, hto, hcov, htr, ht⟩ := ha
  -- The points of `K` outside the open set `⋃ n, t n` have a compact image, which misses `y`.
  have hC : IsClosed (f '' (K \ ⋃ n, t n)) :=
    ((hK.diff (isOpen_iUnion hto)).image_of_continuousOn (hf.mono sdiff_subset)).isClosed
  have hy : y ∉ f '' (K \ ⋃ n, t n) := by
    rintro ⟨x, hx, rfl⟩
    exact hx.2 (hcov ⟨hx.1, rfl⟩)
  filter_upwards [hC.isOpen_compl.mem_nhds hy] with y' hy'
  refine lt_of_le_of_lt (iInf_le_of_le t <| iInf_le_of_le hto <| iInf_le_of_le
    (fun x hx ↦ by_contra fun hxU ↦ hy' ⟨x, ⟨hx.1, hxU⟩, hx.2⟩) <| iInf_le_of_le htr le_rfl) ht

variable [MeasurableSpace X] [BorelSpace X]

/-- Hausdorff measure is the countable supremum of the open-cover contents at the scales
`1 / k`. -/
private theorem hausdorffMeasure_eq_iSup_openContent (d : ℝ) (s : Set X) :
    μH[d] s = ⨆ k : ℕ, openContent d (k : ℝ≥0∞)⁻¹ s := by
  refine le_antisymm ?_ (iSup_le fun k ↦ ?_)
  · rw [hausdorffMeasure_apply]
    refine iSup₂_le fun r hr ↦ ?_
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hr.ne'
    exact le_iSup_of_le k ((content_anti d hk.le s).trans (content_le_openContent d _ s))
  · have hk : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ < (k : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_lt_inv.2 (by exact_mod_cast k.lt_succ_self)
    refine (openContent_le_content d hk s).trans ?_
    rw [hausdorffMeasure_apply]
    exact le_iSup₂ (f := fun r (_ : 0 < r) ↦ content d r s) _
      (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _))

section Compact

variable [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {f : X → Y}

/-- **Fiber measures on a compact set are measurable.** If `f` is continuous on a compact set
`K` of an extended metric space, with values in a Hausdorff space, then for every `d` the
function `y ↦ μH[d] (K ∩ f ⁻¹' {y})` is Borel measurable. -/
theorem IsCompact.measurable_hausdorffMeasure_inter_preimage {K : Set X} (hK : IsCompact K)
    (hf : ContinuousOn f K) (d : ℝ) : Measurable fun y ↦ μH[d] (K ∩ f ⁻¹' {y}) := by
  simp_rw [hausdorffMeasure_eq_iSup_openContent d]
  exact Measurable.iSup fun k ↦ (upperSemicontinuous_openContent hK hf d _).measurable

/-- **Fiber measures on a σ-compact set are measurable.** If `f` is continuous on a σ-compact set
`A` of an extended metric space, with values in a Hausdorff space, then for every `d` the
function `y ↦ μH[d] (A ∩ f ⁻¹' {y})` is Borel measurable. -/
theorem IsSigmaCompact.measurable_hausdorffMeasure_inter_preimage {A : Set X}
    (hA : IsSigmaCompact A) (hf : ContinuousOn f A) (d : ℝ) :
    Measurable fun y ↦ μH[d] (A ∩ f ⁻¹' {y}) := by
  obtain ⟨K, hK, rfl⟩ := hA
  have h (y : Y) : μH[d] ((⋃ n, K n) ∩ f ⁻¹' {y}) =
      ⨆ n, μH[d] (accumulate K n ∩ f ⁻¹' {y}) := by
    rw [← iUnion_accumulate, iUnion_inter]
    exact (monotone_accumulate.inter monotone_const).measure_iUnion
  simp_rw [h]
  exact Measurable.iSup fun n ↦
    (isCompact_accumulate hK n).measurable_hausdorffMeasure_inter_preimage
      (hf.mono (accumulate_subset_iUnion n)) d

/-- **Fiber measures on a set σ-compact up to a fiberwise-null remainder are almost everywhere
measurable.** If `f` is continuous on a σ-compact subset `S ⊆ A` of an extended metric space, with
values in a Hausdorff space whose open sets are measurable, and `μ`-almost every fiber of `A \ S`
is `μH[d]`-null, then `y ↦ μH[d] (A ∩ f ⁻¹' {y})` is `μ`-almost everywhere measurable. -/
theorem TauCeti.aemeasurable_hausdorffMeasure_inter_preimage_of_ae_eq_zero {A S : Set X}
    {μ : Measure Y} {d : ℝ} (hSA : S ⊆ A) (hS : IsSigmaCompact S) (hf : ContinuousOn f S)
    (hnull : ∀ᵐ y ∂μ, μH[d] ((A \ S) ∩ f ⁻¹' {y}) = 0) :
    AEMeasurable (fun y ↦ μH[d] (A ∩ f ⁻¹' {y})) μ := by
  refine (hS.measurable_hausdorffMeasure_inter_preimage hf d).aemeasurable.congr ?_
  filter_upwards [hnull] with y hy
  exact measure_eq_measure_of_null_sdiff (inter_subset_inter_left _ hSA)
    (by rwa [← inter_sdiff_distrib_right])

end Compact

universe u

namespace TauCeti

/-- **Efficient covers by open sets.** If `μH[d] s < M`, then for every `r > 0` the set `s` has a
countable cover by open sets of diameter at most `r` whose `d`-dimensional sum is less than `M`;
empty sets of the cover contribute `0` to the sum. -/
theorem exists_isOpen_cover_tsum_ediam_rpow_lt {d : ℝ} {s : Set X} {M : ℝ≥0∞} (h : μH[d] s < M)
    {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ t : ℕ → Set X, (∀ n, IsOpen (t n)) ∧ s ⊆ ⋃ n, t n ∧ (∀ n, ediam (t n) ≤ r) ∧
      ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d < M := by
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hr.ne'
  rw [hausdorffMeasure_eq_iSup_openContent] at h
  have hc := (le_iSup (fun k : ℕ ↦ openContent d (k : ℝ≥0∞)⁻¹ s) k).trans_lt h
  simp only [openContent, iInf_lt_iff] at hc
  obtain ⟨t, hto, hst, htr, ht⟩ := hc
  exact ⟨t, hto, hst, fun n ↦ (htr n).trans hk.le, ht⟩

/-- **Lower bound for the Hausdorff measure of a compact set from finite covers.** Let `K` be
compact and `r > 0`. Suppose that `c ≤ ∑ j ∈ J, ρ j ^ d` whenever finitely many nonempty sets `t j`,
`j ∈ J`, cover `K` and the numbers `ρ j ∈ (0, r)` bound their diameters. Then `c ≤ μH[d] K`. The
bounds `ρ j` are positive even for sets of diameter `0`, so they can serve as scales. -/
theorem _root_.IsCompact.le_hausdorffMeasure_of_forall_finset_cover {K : Set X} (hK : IsCompact K)
    {d : ℝ} {c : ℝ≥0∞} {r : ℝ≥0} (hr : 0 < r)
    (h : ∀ (J : Finset ℕ) (t : ℕ → Set X) (ρ : ℕ → ℝ≥0), K ⊆ ⋃ j ∈ J, t j →
      (∀ j ∈ J, (t j).Nonempty ∧ 0 < ρ j ∧ ρ j < r ∧ ediam (t j) ≤ ρ j) →
        c ≤ ∑ j ∈ J, (ρ j : ℝ≥0∞) ^ d) : c ≤ μH[d] K := by
  classical
  refine ENNReal.le_of_forall_pos_le_add fun η hη hfin ↦ ?_
  have hη₂ : (η / 2 : ℝ≥0∞) ≠ 0 := by simpa using hη.ne'
  obtain ⟨t, hto, hKt, htr, hsum⟩ := exists_isOpen_cover_tsum_ediam_rpow_lt
    (ENNReal.lt_add_right hfin.ne hη₂) (ENNReal.half_pos (ENNReal.coe_pos.2 hr).ne')
  obtain ⟨ε, hε, hεsum⟩ := ENNReal.exists_pos_sum_of_countable hη₂ ℕ
  -- Enlarge the diameter of each nonempty set of the cover to a number `ρ j` in `(0, r)`.
  have hρ (j : ℕ) (hj : (t j).Nonempty) : ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ < r ∧ ediam (t j) ≤ ρ ∧
      (ρ : ℝ≥0∞) ^ d ≤ ediam (t j) ^ d + ε j := by
    have hlt : ediam (t j) < r := (htr j).trans_lt
      (ENNReal.half_lt_self (ENNReal.coe_pos.2 hr).ne' ENNReal.coe_ne_top)
    have htop : ediam (t j) ^ d ≠ ∞ := by
      have := (le_tsum (fun n ↦ ⨆ _ : (t n).Nonempty, ediam (t n) ^ d) j).trans_lt hsum
      rw [iSup_pos hj] at this
      exact this.ne_top
    have hev : ∀ᶠ x in 𝓝[>] ediam (t j), x ^ d < ediam (t j) ^ d + ε j :=
      (ENNReal.continuous_rpow_const.tendsto _).mono_left nhdsWithin_le_nhds
        |>.eventually_lt_const (ENNReal.lt_add_right htop (ENNReal.coe_ne_zero.2 (hε j).ne'))
    have : (𝓝[>] ediam (t j)).NeBot := nhdsGT_neBot_of_exists_gt ⟨r, hlt⟩
    obtain ⟨x, hx, hx₁, hx₂⟩ := (hev.and (Ioo_mem_nhdsGT hlt)).exists
    lift x to ℝ≥0 using hx₂.ne_top
    exact ⟨x, ENNReal.coe_pos.1 (pos_of_gt hx₁), ENNReal.coe_lt_coe.1 hx₂, hx₁.le, hx.le⟩
  choose! ρ hρ₀ hρr hρt hρd using hρ
  obtain ⟨J, hJ⟩ := hK.elim_finite_subcover t hto hKt
  have hmem (j : ℕ) (hj : j ∈ J.filter fun j ↦ (t j).Nonempty) : (t j).Nonempty :=
    (Finset.mem_filter.1 hj).2
  calc c ≤ ∑ j ∈ J.filter fun j ↦ (t j).Nonempty, (ρ j : ℝ≥0∞) ^ d := by
        refine h _ t ρ (fun x hx ↦ ?_) fun j hj ↦ ⟨hmem j hj, hρ₀ j (hmem j hj),
          hρr j (hmem j hj), hρt j (hmem j hj)⟩
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (hJ hx)
        exact mem_iUnion₂.2 ⟨j, Finset.mem_filter.2 ⟨hj, x, hxj⟩, hxj⟩
    _ ≤ ∑ j ∈ J.filter fun j ↦ (t j).Nonempty,
          ((⨆ _ : (t j).Nonempty, ediam (t j) ^ d) + ε j) :=
        Finset.sum_le_sum fun j hj ↦ by
          rw [iSup_pos (hmem j hj)]
          exact hρd j (hmem j hj)
    _ ≤ (∑' j, ⨆ _ : (t j).Nonempty, ediam (t j) ^ d) + ∑' j, (ε j : ℝ≥0∞) := by
        rw [← tsum_add]
        exact sum_le_tsum _
    _ ≤ (μH[d] K + η / 2) + η / 2 := add_le_add hsum.le hεsum.le
    _ = μH[d] K + η := by rw [add_assoc, ENNReal.add_halves]

/-- **Hausdorff measure from closed-ball covers.** If for every `δ > 0` and `ε > 0` the set `A` is
covered by countably many closed balls of radii at most `δ` with `∑ (2 rᵢ) ^ d ≤ M + ε`, then
`μH[d] A ≤ M`. This is `hausdorffMeasure_le_liminf_tsum` for covers by closed balls. -/
theorem hausdorffMeasure_le_of_forall_exists_closedBall_cover {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {d : ℝ} {A : Set X} {M : ℝ≥0∞}
    (h : ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ (ι : Type u) (_ : Countable ι) (x : ι → X) (r : ι → ℝ), (∀ i, r i ≤ δ) ∧
        A ⊆ ⋃ i, closedBall (x i) (r i) ∧ ∑' i, ENNReal.ofReal (2 * r i) ^ d ≤ M + ε) :
    μH[d] A ≤ M := by
  choose ι hι x r hrδ hA hsum using fun n : ℕ =>
    h (1 / (n + 1)) Nat.one_div_pos_of_nat (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (by simp))
  have hlim : Tendsto (fun n : ℕ => M + (n : ℝ≥0∞)⁻¹) atTop (𝓝 M) := by
    simpa using tendsto_const_nhds.add ENNReal.tendsto_inv_nat_nhds_zero
  have hδ : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * (1 / (n + 1)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2)
  rcases le_or_gt 0 d with hd | hd
  swap
  · -- For a negative exponent the sums blow up, so `M = ⊤` unless `A` is empty.
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    have hT : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * (1 / (n + 1))) ^ d) atTop (𝓝 ⊤) := by
      simpa only [ENNReal.zero_rpow_of_neg hd] using hδ.ennrpow_const d
    refine le_top.trans (le_of_tendsto_of_tendsto hT hlim (Eventually.of_forall fun n => ?_))
    obtain ⟨i, _⟩ := mem_iUnion.1 (hA n ha)
    exact (ENNReal.rpow_le_rpow_of_nonpos
      (ENNReal.ofReal_le_ofReal (by linarith [hrδ n i])) hd.le).trans
      ((le_tsum _ i).trans (hsum n))
  -- Instance argument of `hausdorffMeasure_le_liminf_tsum`.
  have : ∀ n, Countable (ι n) := hι
  have hball : ∀ n i, ediam (closedBall (x n i) (r n i)) ≤ ENNReal.ofReal (2 * r n i) :=
    fun n i => ediam_closedBall_le.trans_eq <| by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  calc μH[d] A ≤ liminf (fun n => ∑' i, ediam (closedBall (x n i) (r n i)) ^ d) atTop :=
        hausdorffMeasure_le_liminf_tsum d A _ hδ _
          (Eventually.of_forall fun n i => (hball n i).trans
            (ENNReal.ofReal_le_ofReal (by linarith [hrδ n i])))
          (Eventually.of_forall hA)
    _ ≤ liminf (fun n : ℕ => M + (n : ℝ≥0∞)⁻¹) atTop :=
        liminf_le_liminf (Eventually.of_forall fun n => (_root_.tsum_le_tsum fun i =>
          ENNReal.rpow_le_rpow (hball n i) hd).trans (hsum n))
    _ = M := hlim.liminf_eq

/-- **Covers of any size.** If `μH[d] A ≠ 0` for some `d ≥ 0`, the sums `∑ i, ediam (t i) ^ d`
over the countable covers `t` of `A`, with no restriction on the diameters of the sets, are
bounded below by a positive constant (Bishop and Peres, Proposition 1.2.6: `μH[d] A` vanishes
if and only if the `d`-dimensional Hausdorff content of `A` does). -/
theorem exists_pos_forall_le_tsum_ediam_rpow {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {d : ℝ} (hd : 0 ≤ d) {A : Set X} (h : μH[d] A ≠ 0) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (ι : Type*) [Countable ι] (t : ι → Set X), A ⊆ ⋃ i, t i →
      (c : ℝ≥0∞) ≤ ∑' i, ediam (t i) ^ d := by
  -- For `d = 0`, every set of a cover of the nonempty set `A` contributes `1`. For `d > 0`, a
  -- cover with a small sum consists of sets of small diameter, so small sums would make
  -- `μH[d] A` vanish.
  rcases hd.eq_or_lt with rfl | hd
  · obtain ⟨a, ha⟩ := nonempty_of_measure_ne_zero h
    refine ⟨1, one_pos, fun ι _ t hA => ?_⟩
    obtain ⟨i, -⟩ := mem_iUnion.1 (hA ha)
    simpa using le_tsum (fun i => ediam (t i) ^ (0 : ℝ)) i
  by_contra! hc
  choose ι hι t hA hsum using fun n : ℕ => hc ((n : ℝ≥0) + 1)⁻¹ (by positivity)
  -- Instance argument of `hausdorffMeasure_le_liminf_tsum`.
  have : ∀ n, Countable (ι n) := hι
  have hsum' (n : ℕ) : ∑' i, ediam (t n i) ^ d ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
    simpa [ENNReal.coe_inv (by positivity : (n : ℝ≥0) + 1 ≠ 0)] using (hsum n).le
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  -- Every set of the `n`-th cover has diameter at most `((n + 1)⁻¹) ^ d⁻¹`.
  have hdiam (n : ℕ) (i : ι n) : ediam (t n i) ≤ ((n : ℝ≥0∞) + 1)⁻¹ ^ d⁻¹ := by
    rw [← ENNReal.rpow_rpow_inv hd.ne' (ediam (t n i))]
    exact ENNReal.rpow_le_rpow ((le_tsum (fun i => ediam (t n i) ^ d) i).trans (hsum' n))
      (inv_nonneg.2 hd.le)
  refine h (le_antisymm ?_ zero_le)
  calc μH[d] A ≤ liminf (fun n => ∑' i, ediam (t n i) ^ d) atTop :=
        hausdorffMeasure_le_liminf_tsum d A _
          (by simpa [ENNReal.zero_rpow_of_pos (inv_pos.2 hd)] using hlim.ennrpow_const d⁻¹) t
          (Eventually.of_forall hdiam) (Eventually.of_forall hA)
    _ ≤ liminf (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop :=
        liminf_le_liminf (Eventually.of_forall hsum')
    _ = 0 := hlim.liminf_eq

end TauCeti

section Volume

variable {ι : Type*} [Fintype ι]

/-- A Lipschitz map in max-norm coordinates expands volume by at most
the dimension power of its Lipschitz constant. -/
theorem LipschitzOnWith.volume_image_le {L : ℝ≥0} {f : (ι → ℝ) → ι → ℝ}
    {S : Set (ι → ℝ)} (h : LipschitzOnWith L f S) :
    volume (f '' S) ≤ (L : ℝ≥0∞) ^ Fintype.card ι * volume S := by
  have h' := h.hausdorffMeasure_image_le (Nat.cast_nonneg (Fintype.card ι))
  rwa [hausdorffMeasure_pi_real, ENNReal.rpow_natCast] at h'

/-- An inverse Lipschitz estimate bounds the volume of a preimage within
its domain. The sets need not be measurable. -/
theorem AntilipschitzWith.volume_inter_preimage_le {D : Set (ι → ℝ)}
    {θ : (ι → ℝ) → ι → ℝ} {L : ℝ≥0}
    (h : AntilipschitzWith L (D.domRestrict θ)) (A : Set (ι → ℝ)) :
    volume (D ∩ θ ⁻¹' A) ≤ (L : ℝ≥0∞) ^ Fintype.card ι * volume A := by
  have hi : AntilipschitzWith L ((D ∩ θ ⁻¹' A).domRestrict θ) :=
    h.domRestrict_mono inter_subset_left
  have he := hi.le_hausdorffMeasure_image_of_domRestrict (Nat.cast_nonneg (Fintype.card ι))
  rw [hausdorffMeasure_pi_real, ENNReal.rpow_natCast] at he
  exact he.trans (mul_le_mul_right (measure_mono (image_subset_iff.mpr inter_subset_right)) _)

end Volume
