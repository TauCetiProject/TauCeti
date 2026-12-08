/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Geometry.Euclidean.Volume.Measure
public import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Regular
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Eilenberg's inequality

Let `f : X → Y` be `K`-Lipschitz on a set `A` of an extended metric space, where `Y` is a real
normed space of finite dimension `m` carrying an additive Haar measure `μ`. For every real `t`,
**Eilenberg's inequality** (the coarea inequality) bounds the Hausdorff measures of the fibers
of `f` on average:

`∫* μH[t] (A ∩ f ⁻¹' {y}) dμ(y) ≤ μ (ball 0 1) * K ^ m * μH[m + t] A`.

No measurability of `A`, of the fibers, or of the fiber-measure function is assumed. The
integral on the left is an upper integral: we produce a measurable majorant of
`y ↦ μH[t] (A ∩ f ⁻¹' {y})` with integral bounded by the right-hand side. Consequently, if
`μH[m + t] A = 0` then almost every fiber is `μH[t]`-null, and if `μH[m + t] A < ∞` then almost
every fiber has finite `μH[t]` measure. A `μH[m + t]`-null set `A` is separable, so it is
covered by countably many open pieces on which `f` is Lipschitz; this extends the null-fiber
statement to maps that are only locally Lipschitz on `A`. These are the exceptional-set
statements used in the proof of the coarea formula, where `X` is `n`-dimensional, `t = n - m`,
and `μ` is Lebesgue measure. We also give them for the Euclidean-normalized Hausdorff measures
`μHE[k]`. The almost-everywhere statements hold for any real normed space `Y`, reading `m` as
`finrank ℝ Y`: if `Y` is infinite dimensional then `finrank ℝ Y = 0`, and they follow from
monotonicity of `μH[t]`.

The constant is not sharp: it comes from enclosing a set of diameter `d` in a ball of radius
`d`, whereas the isodiametric inequality would give the optimal constant.

The only property of `μ` the argument uses is a power bound on closed balls,
`μ (closedBall y r) ≤ C * r ^ α` for every center `y` and radius `r`, which an additive Haar
measure satisfies with `α = m` and `C = μ (ball 0 1)`. So the inequality is proved first for any
measure with such a bound on a metric space `Y`, a Frostman measure for instance, in the form
`∫* μH[t] (A ∩ f ⁻¹' {y}) dμ(y) ≤ C * K ^ α * μH[α + t] A`, and the Haar statements are derived
from it. Applied with `t` slightly above `dimH A - α`, it gives **Marstrand's slicing theorem**:
for `μ`-almost every `y` the fiber `A ∩ f ⁻¹' {y}` has Hausdorff dimension at most `dimH A - α`
(truncated at `0`). For the first coordinate of the plane and Lebesgue measure on the line this
bounds the dimension of almost every vertical slice of a plane set by `dimH A - 1`.

## The argument

We describe it for a measure `μ` with `μ (closedBall y r) ≤ C * r ^ α`. Cover `A` by sets `c i`
of diameter at most `δ` whose `(α + t)`-dimensional Hausdorff sum is close to `μH[α + t] A`. For
every `y`, the sets `c i ∩ A ∩ f ⁻¹' {y}` cover the fiber over `y`, so its `δ`-approximate
`t`-dimensional Hausdorff content is at most
`∑ i, ediam (c i ∩ A) ^ t * 1[y ∈ closure (f '' (c i ∩ A))]`. The closure of
`f '' (c i ∩ A)` has diameter at most `K * ediam (c i ∩ A)`, hence lies in a closed ball of that
radius and has measure at most `C * (K * ediam (c i ∩ A)) ^ α`, so the integral of this majorant
is at most `C * K ^ α * ∑ i, ediam (c i) ^ (α + t)`. Letting `δ → 0`, Fatou's lemma bounds the
integral of the lower limit of the majorants.

For `t < 0` the inequality is degenerate: `μH[t]` is infinite on every nonempty set, and either
`μH[α + t] A = ∞` or `μH[α] A = 0`. In the second case the majorant for `t = 0` has integral zero
and is positive on the image of `A`, so `∞` times it is a majorant with integral zero.

## Main declarations

* `MeasureTheory.measure_closure_le_mul_ediam_rpow`: a measure with the power bound
  `μ (closedBall y r) ≤ C * r ^ α` gives the closure of every set of diameter `d` measure at
  most `C * d ^ α`.
* `LipschitzOnWith.exists_measurable_hausdorffMeasure_inter_preimage_le_of_measure_closedBall_le`
  and `LipschitzOnWith.lintegral_hausdorffMeasure_inter_preimage_le_of_measure_closedBall_le`:
  Eilenberg's inequality for a target measure with a power bound on closed balls.
* `LipschitzOnWith.ae_hausdorffMeasure_inter_preimage_eq_zero_of_measure_closedBall_le` and
  `LipschitzOnWith.ae_hausdorffMeasure_inter_preimage_lt_top_of_measure_closedBall_le`: almost every
  fiber is null, respectively of finite measure, for such a target measure.
* `LipschitzOnWith.ae_dimH_inter_preimage_le`: Marstrand's slicing theorem, for a target measure
  with a power bound on closed balls.
* `TauCeti.ae_dimH_inter_preimage_le`: the same for the slices of a set in a Euclidean space by
  the hyperplanes on which one coordinate is constant.
* `LipschitzOnWith.exists_measurable_hausdorffMeasure_inter_preimage_le`: Eilenberg's inequality
  with a measurable majorant of the fiber measures.
* `LipschitzOnWith.lintegral_hausdorffMeasure_inter_preimage_le`: the integral form.
* `LipschitzOnWith.ae_hausdorffMeasure_inter_preimage_eq_zero` and
  `LipschitzOnWith.ae_hausdorffMeasure_inter_preimage_lt_top`: almost every fiber is null,
  respectively of finite measure, under the corresponding hypothesis on `A`.
* `LipschitzOnWith.ae_euclideanHausdorffMeasure_inter_preimage_eq_zero` and
  `LipschitzOnWith.ae_euclideanHausdorffMeasure_inter_preimage_lt_top`: the same for `μHE`.
* `LocallyLipschitzOn.ae_hausdorffMeasure_inter_preimage_eq_zero` and
  `LocallyLipschitzOn.ae_euclideanHausdorffMeasure_inter_preimage_eq_zero`: almost every fiber is
  null for maps locally Lipschitz on `A`.
* `LocallyLipschitzOn.ae_euclideanHausdorffMeasure_inter_preimage_eq_zero_iff_forall_isCompact`:
  for a map locally Lipschitz on a Lebesgue measurable subset `A` of an `n`-dimensional real inner
  product space with `n ≤ m + k`, almost every fiber of `A` is `μHE[k]`-null if and only if almost
  every fiber of every compact subset of `A` is `μHE[k]`-null.
* `TauCeti.ae_finite_preimage_prodMk` and `TauCeti.ae_isDiscrete_preimage_prodMk`: the case
  `t = 0` for the first projection of a product `P × X`. If `S ⊆ P × X` has finite, or locally
  finite, `μH[dim P]` measure, then almost every slice `{x | (w, x) ∈ S}` is finite, respectively
  discrete.

## References

* H. Federer, *Geometric Measure Theory*, 2.10.25.
* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised
  edition, §3.4.1 (the coarea formula, preliminaries).
* C. J. Bishop, Y. Peres, *Fractals in Probability and Analysis*, Theorem 3.3.1 (Marstrand's
  slicing theorem for a measure with a power bound on intervals) and Theorem 1.6.1.
-/

public section

open MeasureTheory Measure Metric Set Filter Module
open scoped ENNReal NNReal

/-! ### Measures with a power bound on closed balls -/

section PowerBound

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] {μ : Measure Y} {C α : ℝ≥0}

/-- If `μ (closedBall y r) ≤ C * r ^ α` for every center `y` and radius `r`, then
`μ (closure s) ≤ C * ediam s ^ α` for every set `s`, bounded or not. -/
theorem MeasureTheory.measure_closure_le_mul_ediam_rpow
    (hμ : ∀ y r, μ (closedBall y r) ≤ C * ENNReal.ofReal r ^ (α : ℝ)) (s : Set Y) :
    μ (closure s) ≤ C * ediam s ^ (α : ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp
  rcases eq_or_ne (ediam s) ∞ with hs | hs
  · -- The whole space is the increasing union of the closed balls of radius `n` about `y`.
    have huniv : μ univ ≤ ⨆ n : ℕ, (C : ℝ≥0∞) * ENNReal.ofReal n ^ (α : ℝ) := by
      rw [← iUnion_closedBall_nat y, Monotone.measure_iUnion fun m n hmn ↦
        closedBall_subset_closedBall (by exact_mod_cast hmn)]
      exact iSup_mono fun n ↦ hμ y n
    rw [hs]
    rcases eq_or_ne α 0 with rfl | hα
    · simpa using (measure_mono (subset_univ _)).trans huniv
    rcases eq_or_ne C 0 with rfl | hC
    · simpa using (measure_mono (subset_univ _)).trans huniv
    rw [ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top (by simpa using hC)]
    exact le_top
  calc μ (closure s) ≤ μ (closedBall y (ediam s).toReal) :=
        measure_mono <| closure_minimal (fun z hz ↦ by
          rw [mem_closedBall, dist_edist]
          exact ENNReal.toReal_mono hs (edist_le_ediam_of_mem hz hy)) isClosed_closedBall
    _ ≤ C * ENNReal.ofReal (ediam s).toReal ^ (α : ℝ) := hμ _ _
    _ = C * ediam s ^ (α : ℝ) := by rw [ENNReal.ofReal_toReal hs]

/-- If `μ (closedBall y r) ≤ C * r ^ α` for every center `y` and radius `r`, then the closure of
the image of a set `A` under a `K`-Lipschitz map into `Y` has measure at most
`C * K ^ α * ediam A ^ α`. -/
theorem LipschitzOnWith.measure_closure_image_le_mul_ediam_rpow {X : Type*}
    [PseudoEMetricSpace X] {K : ℝ≥0} {f : X → Y} {A : Set X}
    (hμ : ∀ y r, μ (closedBall y r) ≤ C * ENNReal.ofReal r ^ (α : ℝ))
    (hf : LipschitzOnWith K f A) :
    μ (closure (f '' A)) ≤ C * K ^ (α : ℝ) * ediam A ^ (α : ℝ) := by
  have hdiam : ediam (f '' A) ≤ K * ediam A :=
    ediam_image_le_iff.2 fun x hx x' hx' ↦
      (hf hx hx').trans (by gcongr; exact edist_le_ediam_of_mem hx hx')
  calc μ (closure (f '' A)) ≤ C * ediam (f '' A) ^ (α : ℝ) :=
        measure_closure_le_mul_ediam_rpow hμ _
    _ ≤ C * (K * ediam A) ^ (α : ℝ) := by gcongr
    _ = C * K ^ (α : ℝ) * ediam A ^ (α : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ α.coe_nonneg, mul_assoc]

variable {X : Type*} [EMetricSpace X] {K : ℝ≥0} {f : X → Y} {A : Set X} {t : ℝ}

namespace LipschitzOnWith

/-- The constant in Eilenberg's inequality is finite. -/
private lemma constant_ne_top (C K α : ℝ≥0) : (C : ℝ≥0∞) * K ^ (α : ℝ) ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg α.coe_nonneg ENNReal.coe_ne_top)

variable [OpensMeasurableSpace Y]

/-- A single countable cover `c` of `A` yields a measurable function dominating, at every `y`,
the approximate `t`-dimensional Hausdorff content of the fiber over `y` at every scale bounding
the diameters of the cover. Its integral is controlled by the `(α + t)`-dimensional sum of the
cover. -/
private lemma exists_measurable_of_cover
    (hμ : ∀ y r, μ (closedBall y r) ≤ C * ENNReal.ofReal r ^ (α : ℝ))
    (hf : LipschitzOnWith K f A) (ht : 0 ≤ t) (c : ℕ → Set X) (hc : A ⊆ ⋃ n, c n) :
    ∃ G : Y → ℝ≥0∞, Measurable G ∧
      (∀ y r, (∀ n, ediam (c n) ≤ r) →
        ⨅ (u : ℕ → Set X) (_ : A ∩ f ⁻¹' {y} ⊆ ⋃ n, u n) (_ : ∀ n, ediam (u n) ≤ r),
          ∑' n, ⨆ _ : (u n).Nonempty, ediam (u n) ^ t ≤ G y) ∧
      ∫⁻ y, G y ∂μ ≤ C * K ^ (α : ℝ) *
        ∑' n, ⨆ _ : (c n).Nonempty, ediam (c n) ^ ((α : ℝ) + t) := by
  have hmeas (n : ℕ) : Measurable ((closure (f '' (c n ∩ A))).indicator
      fun _ ↦ ediam (c n ∩ A) ^ t) :=
    measurable_const.indicator isClosed_closure.measurableSet
  refine ⟨fun y ↦ ∑' n, (closure (f '' (c n ∩ A))).indicator (fun _ ↦ ediam (c n ∩ A) ^ t) y,
    Measurable.tsum hmeas, fun y r hr ↦ ?_, ?_⟩
  · refine iInf₂_le_of_le (fun n ↦ c n ∩ A ∩ f ⁻¹' {y}) (fun x hx ↦ ?_) <| iInf_le_of_le
      (fun n ↦ (ediam_mono (inter_subset_left.trans inter_subset_left)).trans (hr n)) ?_
    · obtain ⟨n, hn⟩ := mem_iUnion.1 (hc hx.1)
      exact mem_iUnion.2 ⟨n, ⟨hn, hx.1⟩, hx.2⟩
    · refine tsum_le_tsum fun n ↦ iSup_le fun hne ↦ ?_
      obtain ⟨x, hx, hfx⟩ := hne
      rw [indicator_of_mem (subset_closure (show y ∈ f '' (c n ∩ A) from ⟨x, hx, hfx⟩))]
      exact ENNReal.rpow_le_rpow (ediam_mono inter_subset_left) ht
  · rw [lintegral_tsum fun n ↦ (hmeas n).aemeasurable, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n ↦ ?_
    rw [lintegral_indicator_const isClosed_closure.measurableSet]
    rcases (c n ∩ A).eq_empty_or_nonempty with h | h
    · simp [h]
    calc ediam (c n ∩ A) ^ t * μ (closure (f '' (c n ∩ A)))
        ≤ ediam (c n ∩ A) ^ t * (C * K ^ (α : ℝ) * ediam (c n ∩ A) ^ (α : ℝ)) := by
          gcongr
          exact (hf.mono inter_subset_right).measure_closure_image_le_mul_ediam_rpow hμ
      _ = C * K ^ (α : ℝ) * ediam (c n ∩ A) ^ ((α : ℝ) + t) := by
          rw [ENNReal.rpow_add_of_nonneg _ _ α.coe_nonneg ht]
          ring
      _ ≤ _ := by
          rw [iSup_pos (h.mono inter_subset_left)]
          gcongr
          exact inter_subset_left

variable [MeasurableSpace X] [BorelSpace X]

/-- Eilenberg's inequality when `μH[α + t] A` is finite: use covers of mesh `1 / k` whose
Hausdorff sums are within `1 / k` of `μH[α + t] A`, and take the lower limit of the
corresponding majorants. -/
private lemma exists_measurable_of_ne_top
    (hμ : ∀ y r, μ (closedBall y r) ≤ C * ENNReal.ofReal r ^ (α : ℝ))
    (hf : LipschitzOnWith K f A) (ht : 0 ≤ t) (hA : μH[α + t] A ≠ ∞) :
    ∃ G : Y → ℝ≥0∞, Measurable G ∧ (∀ y, μH[t] (A ∩ f ⁻¹' {y}) ≤ G y) ∧
      ∫⁻ y, G y ∂μ ≤ C * K ^ (α : ℝ) * μH[α + t] A := by
  have hpos (k : ℕ) : 0 < (k : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k)
  have hcov (k : ℕ) : ∃ c : ℕ → Set X, A ⊆ ⋃ n, c n ∧ (∀ n, ediam (c n) ≤ (k : ℝ≥0∞)⁻¹) ∧
      ∑' n, ⨆ _ : (c n).Nonempty, ediam (c n) ^ ((α : ℝ) + t) <
        μH[α + t] A + (k : ℝ≥0∞)⁻¹ := by
    have h := (le_iSup₂ (f := fun r (_ : 0 < r) ↦
      ⨅ (c : ℕ → Set X) (_ : A ⊆ ⋃ n, c n) (_ : ∀ n, ediam (c n) ≤ r),
        ∑' n, ⨆ _ : (c n).Nonempty, ediam (c n) ^ ((α : ℝ) + t)) _ (hpos k)).trans_eq
      (hausdorffMeasure_apply _ A).symm
    obtain ⟨c, hc⟩ := iInf_lt_iff.1 (h.trans_lt (ENNReal.lt_add_right hA (hpos k).ne'))
    obtain ⟨hcA, hc⟩ := iInf_lt_iff.1 hc
    obtain ⟨hcr, hc⟩ := iInf_lt_iff.1 hc
    exact ⟨c, hcA, hcr, hc⟩
  choose c hcA hcr hcsum using hcov
  choose G hGm hGle hGint using fun k ↦ exists_measurable_of_cover hμ hf ht (c k) (hcA k)
  refine ⟨fun y ↦ liminf (fun k ↦ G k y) atTop, Measurable.liminf hGm, fun y ↦ ?_, ?_⟩
  · rw [hausdorffMeasure_apply]
    refine iSup₂_le fun r hr ↦ le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [(tendsto_order.1 ENNReal.tendsto_inv_nat_nhds_zero).2 r hr] with k hk
    exact hGle k y r fun n ↦ (hcr k n).trans hk.le
  calc ∫⁻ y, liminf (fun k ↦ G k y) atTop ∂μ ≤ liminf (fun k ↦ ∫⁻ y, G k y ∂μ) atTop :=
        lintegral_liminf_le hGm
    _ ≤ liminf (fun k : ℕ ↦ C * K ^ (α : ℝ) * (μH[α + t] A + (k : ℝ≥0∞)⁻¹)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun k ↦
          (hGint k).trans (by gcongr; exact (hcsum k).le))
    _ = C * K ^ (α : ℝ) * μH[α + t] A := by
        refine Tendsto.liminf_eq ?_
        simpa using ENNReal.Tendsto.const_mul
          (tendsto_const_nhds.add ENNReal.tendsto_inv_nat_nhds_zero)
          (Or.inr (constant_ne_top C K α))

/-- Eilenberg's inequality when `t < 0` and `μH[α + t] A` is finite. Then `μH[α] A = 0`, so the
majorant `G` for `t = 0` has integral zero; it is at least `1` on the image of `A`, so `∞ * G`
dominates the fiber measures, which are infinite on nonempty fibers. -/
private lemma exists_measurable_of_neg
    (hμ : ∀ y r, μ (closedBall y r) ≤ C * ENNReal.ofReal r ^ (α : ℝ))
    (hf : LipschitzOnWith K f A) (ht : t < 0) (hA : μH[α + t] A ≠ ∞) :
    ∃ G : Y → ℝ≥0∞, Measurable G ∧ (∀ y, μH[t] (A ∩ f ⁻¹' {y}) ≤ G y) ∧
      ∫⁻ y, G y ∂μ ≤ C * K ^ (α : ℝ) * μH[α + t] A := by
  have h0 : μH[α + 0] A = 0 := by
    rw [add_zero]
    exact (hausdorffMeasure_zero_or_top (by linarith) A).resolve_right hA
  obtain ⟨G, hGm, hle, hint⟩ :=
    exists_measurable_of_ne_top (t := 0) hμ hf le_rfl (h0.trans_ne ENNReal.zero_ne_top)
  rw [h0, mul_zero, nonpos_iff_eq_zero] at hint
  refine ⟨fun y ↦ ∞ * G y, hGm.const_mul _, fun y ↦ ?_, by simp [lintegral_const_mul _ hGm, hint]⟩
  rcases (A ∩ f ⁻¹' {y}).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  have hG : G y ≠ 0 := (zero_lt_one.trans_le <| (hausdorffMeasure_zero_singleton x).symm.le.trans <|
    (measure_mono (singleton_subset_iff.2 hx)).trans (hle y)).ne'
  simp [ENNReal.top_mul hG]

/-- **Eilenberg's inequality** for a target measure with a power bound on closed balls. Let `f` be
`K`-Lipschitz on a set `A` with values in a metric space `Y`, and let `μ` be a measure on `Y` with
`μ (closedBall y r) ≤ C * r ^ α` for every center `y` and radius `r`. For every real `t`, the fiber
measures `y ↦ μH[t] (A ∩ f ⁻¹' {y})` have a measurable majorant whose integral is at most
`C * K ^ α * μH[α + t] A`. Neither `A` nor the fibers need be measurable. -/
theorem exists_measurable_hausdorffMeasure_inter_preimage_le_of_measure_closedBall_le
    (hμ : ∀ y r, μ (closedBall y r) ≤ C * ENNReal.ofReal r ^ (α : ℝ))
    (hf : LipschitzOnWith K f A) :
    ∃ G : Y → ℝ≥0∞, Measurable G ∧ (∀ y, μH[t] (A ∩ f ⁻¹' {y}) ≤ G y) ∧
      ∫⁻ y, G y ∂μ ≤ C * K ^ (α : ℝ) * μH[α + t] A := by
  by_cases hA : μH[α + t] A ≠ ∞
  · rcases le_or_gt 0 t with ht | ht
    · exact exists_measurable_of_ne_top hμ hf ht hA
    · exact exists_measurable_of_neg hμ hf ht hA
  rw [not_ne_iff] at hA
  -- Infinite measure: dominate by `∞` on the closure of the image, which is null when the
  -- constant vanishes, that is, when `C = 0`, or `f` is constant on `A` and `α ≠ 0`.
  refine ⟨(closure (f '' A)).indicator fun _ ↦ ∞,
    measurable_const.indicator isClosed_closure.measurableSet, fun y ↦ ?_, ?_⟩
  · by_cases hy : y ∈ closure (f '' A)
    · simp [indicator_of_mem hy]
    · have : A ∩ f ⁻¹' {y} = ∅ :=
        eq_empty_of_forall_notMem fun x hx ↦
          hy (subset_closure (show y ∈ f '' A from ⟨x, hx.1, hx.2⟩))
      simp [this]
  · rw [lintegral_indicator_const isClosed_closure.measurableSet, hA]
    rcases eq_or_ne ((C : ℝ≥0∞) * K ^ (α : ℝ)) 0 with hC | hC
    · have h0 : μ (closure (f '' A)) = 0 := by
        simpa [hC] using hf.measure_closure_image_le_mul_ediam_rpow hμ
      simp [h0]
    · rw [ENNReal.mul_top hC]
      exact le_top

/-- **Eilenberg's inequality**, integral form, for a target measure `μ` with
`μ (closedBall y r) ≤ C * r ^ α`: for `f` `K`-Lipschitz on `A` and `t` real,
`∫⁻ y, μH[t] (A ∩ f ⁻¹' {y}) ∂μ ≤ C * K ^ α * μH[α + t] A`. For a non-measurable integrand `∫⁻` is
the lower Lebesgue integral; the upper-integral form is
`LipschitzOnWith.exists_measurable_hausdorffMeasure_inter_preimage_le_of_measure_closedBall_le`. -/
theorem lintegral_hausdorffMeasure_inter_preimage_le_of_measure_closedBall_le
    (hμ : ∀ y r, μ (closedBall y r) ≤ C * ENNReal.ofReal r ^ (α : ℝ))
    (hf : LipschitzOnWith K f A) :
    ∫⁻ y, μH[t] (A ∩ f ⁻¹' {y}) ∂μ ≤ C * K ^ (α : ℝ) * μH[α + t] A := by
  obtain ⟨G, -, hle, hint⟩ :=
    hf.exists_measurable_hausdorffMeasure_inter_preimage_le_of_measure_closedBall_le hμ
  exact (lintegral_mono hle).trans hint

/-- If `f` is Lipschitz on `A` with values in a metric space carrying a measure `μ` with
`μ (closedBall y r) ≤ C * r ^ α`, and `μH[α + t] A = 0`, then for `μ`-almost every `y` the fiber
`A ∩ f ⁻¹' {y}` is `μH[t]`-null. -/
theorem ae_hausdorffMeasure_inter_preimage_eq_zero_of_measure_closedBall_le
    (hμ : ∀ y r, μ (closedBall y r) ≤ C * ENNReal.ofReal r ^ (α : ℝ))
    (hf : LipschitzOnWith K f A) (hA : μH[α + t] A = 0) :
    ∀ᵐ y ∂μ, μH[t] (A ∩ f ⁻¹' {y}) = 0 := by
  obtain ⟨G, hGm, hle, hint⟩ :=
    hf.exists_measurable_hausdorffMeasure_inter_preimage_le_of_measure_closedBall_le (t := t) hμ
  rw [hA, mul_zero, nonpos_iff_eq_zero, lintegral_eq_zero_iff hGm] at hint
  filter_upwards [hint] with y hy
  exact nonpos_iff_eq_zero.1 ((hle y).trans_eq hy)

/-- If `f` is Lipschitz on `A` with values in a metric space carrying a measure `μ` with
`μ (closedBall y r) ≤ C * r ^ α`, and `μH[α + t] A < ∞`, then for `μ`-almost every `y` the fiber
`A ∩ f ⁻¹' {y}` has finite `μH[t]` measure. -/
theorem ae_hausdorffMeasure_inter_preimage_lt_top_of_measure_closedBall_le
    (hμ : ∀ y r, μ (closedBall y r) ≤ C * ENNReal.ofReal r ^ (α : ℝ))
    (hf : LipschitzOnWith K f A) (hA : μH[α + t] A ≠ ∞) :
    ∀ᵐ y ∂μ, μH[t] (A ∩ f ⁻¹' {y}) < ∞ := by
  obtain ⟨G, hGm, hle, hint⟩ :=
    hf.exists_measurable_hausdorffMeasure_inter_preimage_le_of_measure_closedBall_le (t := t) hμ
  filter_upwards [ae_lt_top hGm
    (hint.trans_lt (ENNReal.mul_lt_top (constant_ne_top C K α).lt_top hA.lt_top)).ne]
    with y hy
  exact (hle y).trans_lt hy

/-- **Marstrand's slicing theorem.** Let `f` be Lipschitz on a set `A` of an extended metric
space, with values in a metric space carrying a measure `μ` with `μ (closedBall y r) ≤ C * r ^ α`
for every center `y` and radius `r`. Then for `μ`-almost every `y` the fiber `A ∩ f ⁻¹' {y}` has
Hausdorff dimension at most `dimH A - α`, the difference being truncated at `0`. No measurability
of `A` or of the fibers is assumed. For the first coordinate of the plane and Lebesgue measure on
the line (`α = 1`) this says that almost every vertical slice of a plane set `A` has dimension at
most `dimH A - 1`. -/
theorem ae_dimH_inter_preimage_le
    (hμ : ∀ y r, μ (closedBall y r) ≤ C * ENNReal.ofReal r ^ (α : ℝ))
    (hf : LipschitzOnWith K f A) :
    ∀ᵐ y ∂μ, dimH (A ∩ f ⁻¹' {y}) ≤ dimH A - α := by
  rcases eq_or_ne (dimH A) ∞ with hA | hA
  · simp [hA]
  set D := (dimH A).toNNReal
  -- For each `n`, the exponent `d = D + 1 / (n + 1)` exceeds `dimH A`, so `μH[d] A = 0` and
  -- almost every fiber is `μH[d - α]`-null.
  have hn (n : ℕ) : ∀ᵐ y ∂μ, dimH (A ∩ f ⁻¹' {y}) ≤ ((D + (n + 1 : ℝ≥0)⁻¹ - α : ℝ≥0) : ℝ≥0∞) := by
    set d : ℝ≥0 := D + (n + 1 : ℝ≥0)⁻¹
    have hd : dimH A < (α + (d - α) : ℝ≥0) := by
      rw [← ENNReal.coe_toNNReal hA, ENNReal.coe_lt_coe]
      exact (lt_add_of_pos_right D (inv_pos.2 n.cast_add_one_pos)).trans_le le_add_tsub
    have h0 : μH[α + (d - α : ℝ≥0)] A = 0 := by
      simpa using hausdorffMeasure_of_dimH_lt hd
    filter_upwards [hf.ae_hausdorffMeasure_inter_preimage_eq_zero_of_measure_closedBall_le hμ h0]
      with y hy
    exact dimH_le_of_hausdorffMeasure_ne_top (hy.trans_ne ENNReal.zero_ne_top)
  filter_upwards [ae_all_iff.2 hn] with y hy
  rw [← ENNReal.coe_toNNReal hA, ← ENNReal.coe_sub]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨n, hn0, hnε⟩ := NNReal.exists_nat_pos_inv_lt hε
  refine (hy n).trans ?_
  rw [← ENNReal.coe_add, ENNReal.coe_le_coe, tsub_le_iff_right]
  calc D + (n + 1 : ℝ≥0)⁻¹ ≤ D - α + α + ε := by
        gcongr
        · exact le_tsub_add
        · exact (inv_anti₀ (by exact_mod_cast hn0) (by simp)).trans hnε.le
    _ = D - α + ε + α := add_right_comm _ _ _

end LipschitzOnWith

end PowerBound

/-! ### Additive Haar measures -/

variable {X Y : Type*} [EMetricSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y]
  [BorelSpace Y] (μ : Measure Y) [μ.IsAddHaarMeasure] {K : ℝ≥0} {f : X → Y} {A : Set X} {t : ℝ}

namespace LipschitzOnWith

/-- An additive Haar measure on an `m`-dimensional real normed space has a power bound on closed
balls: `μ (closedBall y r) ≤ μ (ball 0 1) * r ^ m`. -/
private lemma addHaar_closedBall_le (y : Y) (r : ℝ) :
    μ (closedBall y r) ≤
      (μ (ball 0 1)).toNNReal * ENNReal.ofReal r ^ ((finrank ℝ Y : ℝ≥0) : ℝ) := by
  rcases lt_or_ge r 0 with hr | hr
  · simp [closedBall_eq_empty.2 hr]
  rw [addHaar_closedBall μ y hr, ENNReal.coe_toNNReal measure_ball_lt_top.ne,
    NNReal.coe_natCast, ENNReal.rpow_natCast, ENNReal.ofReal_pow hr, mul_comm]

variable [MeasurableSpace X] [BorelSpace X]

/-- **Eilenberg's inequality**, in its strong form. If `f` is `K`-Lipschitz on a set `A` with
values in an `m`-dimensional real normed space with additive Haar measure `μ`, and `t` is real,
then the fiber measures `y ↦ μH[t] (A ∩ f ⁻¹' {y})` have a measurable majorant whose integral is at
most `μ (ball 0 1) * K ^ m * μH[m + t] A`. In other words, the upper integral of the fiber
measures obeys this bound. Neither `A` nor the fibers need be measurable. -/
theorem exists_measurable_hausdorffMeasure_inter_preimage_le (hf : LipschitzOnWith K f A) :
    ∃ G : Y → ℝ≥0∞, Measurable G ∧ (∀ y, μH[t] (A ∩ f ⁻¹' {y}) ≤ G y) ∧
      ∫⁻ y, G y ∂μ ≤ μ (ball 0 1) * K ^ finrank ℝ Y * μH[finrank ℝ Y + t] A := by
  simpa [ENNReal.coe_toNNReal measure_ball_lt_top.ne] using
    hf.exists_measurable_hausdorffMeasure_inter_preimage_le_of_measure_closedBall_le (t := t)
      (addHaar_closedBall_le μ)

/-- **Eilenberg's inequality**, integral form: for `f` `K`-Lipschitz on `A` with values in an
`m`-dimensional real normed space with additive Haar measure `μ`, and `t` real,
`∫⁻ y, μH[t] (A ∩ f ⁻¹' {y}) ∂μ ≤ μ (ball 0 1) * K ^ m * μH[m + t] A`.

The fiber-measure function `y ↦ μH[t] (A ∩ f ⁻¹' {y})` need not be measurable, and for a
non-measurable integrand `∫⁻` is the *lower* Lebesgue integral (the supremum of the integrals of
the measurable functions below it). So this bounds the lower integral of the fiber measures. The
upper-integral form is `LipschitzOnWith.exists_measurable_hausdorffMeasure_inter_preimage_le`: a
measurable `G` dominating the fiber measures with
`∫⁻ y, G y ∂μ ≤ μ (ball 0 1) * K ^ m * μH[m + t] A`. -/
theorem lintegral_hausdorffMeasure_inter_preimage_le (hf : LipschitzOnWith K f A) :
    ∫⁻ y, μH[t] (A ∩ f ⁻¹' {y}) ∂μ ≤
      μ (ball 0 1) * K ^ finrank ℝ Y * μH[finrank ℝ Y + t] A := by
  obtain ⟨G, -, hle, hint⟩ := hf.exists_measurable_hausdorffMeasure_inter_preimage_le μ
  exact (lintegral_mono hle).trans hint

omit [FiniteDimensional ℝ Y] in
/-- If `f` is Lipschitz on `A` with values in a real normed space `Y` and
`μH[finrank ℝ Y + t] A = 0`, then for almost every `y` the fiber `A ∩ f ⁻¹' {y}` is
`μH[t]`-null. -/
theorem ae_hausdorffMeasure_inter_preimage_eq_zero (hf : LipschitzOnWith K f A)
    (hA : μH[finrank ℝ Y + t] A = 0) : ∀ᵐ y ∂μ, μH[t] (A ∩ f ⁻¹' {y}) = 0 := by
  by_cases hY : FiniteDimensional ℝ Y
  swap
  · rw [Module.finrank_of_not_finite hY, Nat.cast_zero, zero_add] at hA
    exact Filter.Eventually.of_forall fun y ↦ measure_mono_null inter_subset_left hA
  exact hf.ae_hausdorffMeasure_inter_preimage_eq_zero_of_measure_closedBall_le
    (addHaar_closedBall_le μ) (by simpa using hA)

omit [FiniteDimensional ℝ Y] in
/-- If `f` is Lipschitz on `A` with values in a real normed space `Y` and
`μH[finrank ℝ Y + t] A < ∞`, then for almost every `y` the fiber `A ∩ f ⁻¹' {y}` has finite
`μH[t]` measure. -/
theorem ae_hausdorffMeasure_inter_preimage_lt_top (hf : LipschitzOnWith K f A)
    (hA : μH[finrank ℝ Y + t] A ≠ ∞) : ∀ᵐ y ∂μ, μH[t] (A ∩ f ⁻¹' {y}) < ∞ := by
  by_cases hY : FiniteDimensional ℝ Y
  swap
  · rw [Module.finrank_of_not_finite hY, Nat.cast_zero, zero_add] at hA
    exact Filter.Eventually.of_forall fun y ↦ (measure_mono inter_subset_left).trans_lt hA.lt_top
  exact hf.ae_hausdorffMeasure_inter_preimage_lt_top_of_measure_closedBall_le
    (addHaar_closedBall_le μ) (by simpa using hA)

omit [FiniteDimensional ℝ Y] in
/-- If `f` is Lipschitz on `A` with values in a real normed space `Y` and
`μHE[finrank ℝ Y + k] A = 0`, then for almost every `y` the fiber `A ∩ f ⁻¹' {y}` is
`μHE[k]`-null. -/
theorem ae_euclideanHausdorffMeasure_inter_preimage_eq_zero (hf : LipschitzOnWith K f A)
    {k : ℕ} (hA : μHE[finrank ℝ Y + k] A = 0) : ∀ᵐ y ∂μ, μHE[k] (A ∩ f ⁻¹' {y}) = 0 := by
  rw [euclideanHausdorffMeasure_eq_zero_iff, Nat.cast_add] at hA
  filter_upwards [hf.ae_hausdorffMeasure_inter_preimage_eq_zero μ hA] with y hy
  exact euclideanHausdorffMeasure_eq_zero_iff.2 hy

omit [FiniteDimensional ℝ Y] in
/-- If `f` is Lipschitz on `A` with values in a real normed space `Y` and
`μHE[finrank ℝ Y + k] A < ∞`, then for almost every `y` the fiber `A ∩ f ⁻¹' {y}` has finite
`μHE[k]` measure. -/
theorem ae_euclideanHausdorffMeasure_inter_preimage_lt_top (hf : LipschitzOnWith K f A)
    {k : ℕ} (hA : μHE[finrank ℝ Y + k] A ≠ ∞) : ∀ᵐ y ∂μ, μHE[k] (A ∩ f ⁻¹' {y}) < ∞ := by
  rw [← lt_top_iff_ne_top, euclideanHausdorffMeasure_lt_top_iff, Nat.cast_add,
    lt_top_iff_ne_top] at hA
  filter_upwards [hf.ae_hausdorffMeasure_inter_preimage_lt_top μ hA] with y hy
  exact euclideanHausdorffMeasure_lt_top_iff.2 hy

end LipschitzOnWith

namespace LocallyLipschitzOn

variable [MeasurableSpace X] [BorelSpace X]

omit [FiniteDimensional ℝ Y] in
/-- If `f` is locally Lipschitz on `A` with values in a real normed space `Y` and
`μH[finrank ℝ Y + t] A = 0`, then for almost every `y` the fiber `A ∩ f ⁻¹' {y}` is
`μH[t]`-null. -/
theorem ae_hausdorffMeasure_inter_preimage_eq_zero (hf : LocallyLipschitzOn A f)
    (hA : μH[finrank ℝ Y + t] A = 0) : ∀ᵐ y ∂μ, μH[t] (A ∩ f ⁻¹' {y}) = 0 := by
  -- A set of finite Hausdorff measure is separable, so countably many Lipschitz pieces cover it.
  obtain ⟨U, K, -, hcov, hK⟩ := hf.exists_open_cover_lipschitzOnWith
    (isSeparable_of_hausdorffMeasure_ne_top (hA.trans_ne ENNReal.zero_ne_top))
  have hpiece : ∀ᵐ y ∂μ, ∀ n, μH[t] ((A ∩ U n) ∩ f ⁻¹' {y}) = 0 :=
    ae_all_iff.2 fun n ↦ (hK n).ae_hausdorffMeasure_inter_preimage_eq_zero μ
      (measure_mono_null inter_subset_left hA)
  filter_upwards [hpiece] with y hy
  rw [← inter_eq_left.2 hcov, inter_iUnion, iUnion_inter]
  exact measure_iUnion_null hy

omit [FiniteDimensional ℝ Y] in
/-- If `f` is locally Lipschitz on `A` with values in a real normed space `Y` and
`μHE[finrank ℝ Y + k] A = 0`, then for almost every `y` the fiber `A ∩ f ⁻¹' {y}` is
`μHE[k]`-null. -/
theorem ae_euclideanHausdorffMeasure_inter_preimage_eq_zero (hf : LocallyLipschitzOn A f)
    {k : ℕ} (hA : μHE[finrank ℝ Y + k] A = 0) : ∀ᵐ y ∂μ, μHE[k] (A ∩ f ⁻¹' {y}) = 0 := by
  rw [euclideanHausdorffMeasure_eq_zero_iff, Nat.cast_add] at hA
  filter_upwards [hf.ae_hausdorffMeasure_inter_preimage_eq_zero μ hA] with y hy
  exact euclideanHausdorffMeasure_eq_zero_iff.2 hy

omit [FiniteDimensional ℝ Y] in
/-- For a map `f` locally Lipschitz on a Lebesgue measurable subset `A` of an `n`-dimensional real
inner product space with values in a real normed space `Y` carrying an additive Haar measure `μ`,
if `n ≤ finrank ℝ Y + k`, then `μ`-almost every fiber `A ∩ f ⁻¹' {y}` is `μHE[k]`-null if and
only if `μ`-almost every fiber `K ∩ f ⁻¹' {y}` is `μHE[k]`-null for every compact `K ⊆ A`. -/
theorem ae_euclideanHausdorffMeasure_inter_preimage_eq_zero_iff_forall_isCompact {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → Y} {A : Set E}
    (hf : LocallyLipschitzOn A f) (hA : NullMeasurableSet A) {k : ℕ}
    (hk : finrank ℝ E ≤ finrank ℝ Y + k) :
    (∀ᵐ y ∂μ, μHE[k] (A ∩ f ⁻¹' {y}) = 0) ↔
      ∀ K ⊆ A, IsCompact K → ∀ᵐ y ∂μ, μHE[k] (K ∩ f ⁻¹' {y}) = 0 := by
  refine ⟨fun h K hKA _ ↦ h.mono fun _ ↦ measure_mono_null (inter_subset_inter_left _ hKA),
    fun hK ↦ ?_⟩
  obtain ⟨S, hSA, ⟨K, hKc, rfl⟩, hSA'⟩ := hA.exists_isSigmaCompact_subset_ae_eq
  have hvol : μHE[finrank ℝ Y + k] (A \ ⋃ m, K m) = 0 :=
    TauCeti.euclideanHausdorffMeasure_eq_zero_of_volume_eq_zero (ae_eq_set.1 hSA').2 hk
  have hrem := (hf.mono sdiff_subset).ae_euclideanHausdorffMeasure_inter_preimage_eq_zero μ hvol
  have hcomp := ae_all_iff.2 fun m ↦ hK (K m) ((subset_iUnion K m).trans hSA) (hKc m)
  filter_upwards [hrem, hcomp] with y hy_rem hy_comp
  refine measure_mono_null (fun x ⟨hxA, hxy⟩ ↦ ?_)
    (measure_union_null hy_rem (measure_iUnion_null hy_comp))
  by_cases hxK : x ∈ ⋃ m, K m
  · obtain ⟨m, hxm⟩ := mem_iUnion.1 hxK
    exact Or.inr (mem_iUnion.2 ⟨m, hxm, hxy⟩)
  · exact Or.inl ⟨⟨hxA, hxK⟩, hxy⟩

end LocallyLipschitzOn

/-! ### Finite and discrete slices

For `t = 0` Eilenberg's inequality counts points: `μH[0]` is counting measure. Applied to the
first projection of a product, which is `1`-Lipschitz, it says that the slices of a set
`S ⊆ P × X` of finite `μH[dim P]` measure are almost all finite, and those of a set of locally
finite `μH[dim P]` measure are almost all discrete. -/

open scoped Topology

namespace TauCeti

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] (ν : Measure P) [ν.IsAddHaarMeasure]
  [MeasurableSpace X] [BorelSpace X] {S : Set (P × X)}

/-- If `S ⊆ P × X` has finite `μH[dim P]` measure, where `P` is a finite-dimensional real normed
space with an additive Haar measure `ν`, then for `ν`-almost every `w` the slice
`{x | (w, x) ∈ S}` is finite. -/
theorem ae_finite_preimage_prodMk (hS : μH[finrank ℝ P] S ≠ ∞) :
    ∀ᵐ w ∂ν, (Prod.mk w ⁻¹' S).Finite := by
  have hf : LipschitzOnWith 1 (Prod.fst : P × X → P) S := LipschitzWith.prod_fst.lipschitzOnWith
  filter_upwards [hf.ae_hausdorffMeasure_inter_preimage_lt_top ν (t := 0) (by simpa using hS)]
    with w hw
  rw [hausdorffMeasure_zero_eq_count, count_apply_lt_top] at hw
  exact (hw.preimage (Prod.mk_right_injective w).injOn).subset fun x hx ↦ ⟨hx, rfl⟩

/-- If every point of `S ⊆ P × X` has a neighborhood meeting `S` in a set of finite `μH[dim P]`
measure, where `P` is a finite-dimensional real normed space with an additive Haar measure `ν` and
`X` is second countable, then for `ν`-almost every `w` the slice `{x | (w, x) ∈ S}` is discrete. In
particular its compact subsets are finite (`IsCompact.finite`). -/
theorem ae_isDiscrete_preimage_prodMk [SecondCountableTopology X]
    (hS : ∀ p ∈ S, ∃ U ∈ 𝓝 p, μH[finrank ℝ P] (S ∩ U) ≠ ∞) :
    ∀ᵐ w ∂ν, IsDiscrete (Prod.mk w ⁻¹' S) := by
  -- Countably many of the open sets `interior (U p)` cover `S`, and almost every slice of each
  -- piece `S ∩ interior (U p)` is finite.
  choose! U hU hUS using hS
  obtain ⟨t, htS, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun p ↦ interior (U p)) fun p hp ↦
      mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 (hU p hp))
  have ht : ∀ᵐ w ∂ν, ∀ p ∈ t, (Prod.mk w ⁻¹' (S ∩ interior (U p))).Finite :=
    (ae_ball_iff htc).2 fun p hp ↦ ae_finite_preimage_prodMk ν <|
      ne_top_of_le_ne_top (hUS p (htS hp))
        (measure_mono (inter_subset_inter_right _ interior_subset))
  filter_upwards [ht] with w hw
  refine IsDiscrete.of_nhdsWithin fun x hx ↦ ?_
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hcov hx)
  have hV : Prod.mk w ⁻¹' interior (U p) ∈ 𝓝 x :=
    (isOpen_interior.preimage (Continuous.prodMk_right w)).mem_nhds hxp
  rw [nhdsWithin_restrict' _ hV, ← preimage_inter]
  exact (isDiscrete_iff_nhdsWithin.1 (hw p hp).isDiscrete x ⟨hx, hxp⟩).le

end TauCeti

/-! ### Slices by a coordinate hyperplane -/

namespace TauCeti

/-- **Marstrand's slicing theorem** for the slices of a set `F` in a Euclidean space by the
hyperplanes `{p | p i = x}`: if `μ` is a measure on `ℝ` with `μ (closedBall x r) ≤ C * r ^ α`
for every center `x` and radius `r`, then for `μ`-almost every `x` the slice
`F ∩ {p | p i = x}` has Hausdorff dimension at most `dimH F - α`, truncated at `0`. In the
plane, with `i = 0`, these are the vertical slices. -/
theorem ae_dimH_inter_preimage_le {ι : Type*} [Fintype ι] (i : ι) {μ : Measure ℝ} {C α : ℝ≥0}
    (hμ : ∀ x r, μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ (α : ℝ))
    (F : Set (EuclideanSpace ℝ ι)) :
    ∀ᵐ x ∂μ, dimH (F ∩ (fun p : EuclideanSpace ℝ ι ↦ p i) ⁻¹' {x}) ≤ dimH F - α :=
  ((LipschitzWith.eval i).comp (PiLp.lipschitzWith_ofLp 2 _)).lipschitzOnWith
    |>.ae_dimH_inter_preimage_le hμ

end TauCeti
