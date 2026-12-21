/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Doubling
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import TauCeti.MeasureTheory.Covering.Vitali

/-!
# Doubling measures

A measure `μ` on a pseudometric space is **doubling** with constant `D` (`TauCeti.IsDoubling`) if
`μ(B(x, 2r)) ≤ D μ(B(x, r))` for every open ball. Together with local finiteness and positivity on
open sets, this is the defining property of a space of homogeneous type.

## Main results

* `TauCeti.IsDoubling.measure_ball_two_pow_mul_le`: `μ(B(x, 2ᵏ r)) ≤ Dᵏ μ(B(x, r))`.
* `TauCeti.IsDoubling.measure_ball_le_of_le`: the quantitative growth bound
  `μ(B(x, R)) ≤ D (R / r) ^ (log₂ D) μ(B(x, r))` for `0 < r ≤ R`, for any doubling measure.
* `TauCeti.IsDoubling.measure_ball_le_of_mem_closedBall`: the shifted growth bound
  `μ(B(x, R)) ≤ D² (R / r) ^ (log₂ D) μ(B(y, r))` for `0 < r ≤ R` and `y ∈ closedBall x R`.
* `TauCeti.IsDoubling.measure_ball_ne_top`: a locally finite doubling measure is finite on balls.
* `TauCeti.IsDoubling.card_le_of_pairwise_le_dist`,
  `TauCeti.IsDoubling.finite_of_pairwise_le_dist`, and
  `TauCeti.IsDoubling.ncard_le_of_pairwise_le_dist`: metric doubling on a space of homogeneous
  type (locally finite, open-positive doubling measure with measurable open sets): a subset of
  `B(x, R)` whose points are at mutual distance at least `r > 0` is finite and has cardinality at
  most `D (1 + 4 R / r) ^ (log₂ D)`.
* `TauCeti.isUnifLocDoublingMeasure_of_isDoubling`: a doubling measure is uniformly locally
  doubling in Mathlib's sense (`IsUnifLocDoublingMeasure`).
* `TauCeti.secondCountableTopology_of_isDoubling`: a space of homogeneous type is second
  countable, by `TauCeti.secondCountableTopology_of_measure_ball_ne_top`.
* `TauCeti.measure_univ_lt_top_iff_isBounded`: on a space of homogeneous type, `μ(X) < ∞` exactly
  when `X` is bounded. If `X` is unbounded, a point `y` far from `x` has a ball `B(y, d(x, y)/2)`
  outside `B(x, R)` whose measure is at least `D⁻² μ(B(x, 1))`.

## References

* R. R. Coifman and G. Weiss, *Analyse harmonique non-commutative sur certains espaces
  homogènes*, Lecture Notes in Math. 242, Springer, 1971, Chapter III.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Springer GTM 250, 2014, §1.4.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {D : ℝ≥0}

/-- A measure `μ` is **doubling** with constant `D` if `μ(B(x, 2r)) ≤ D μ(B(x, r))` for every open
ball `B(x, r)`. -/
def IsDoubling (μ : Measure X) (D : ℝ≥0) : Prop :=
  ∀ (x : X) (r : ℝ), μ (ball x (2 * r)) ≤ D * μ (ball x r)

/-- The defining property of `TauCeti.IsDoubling`. -/
theorem isDoubling_iff :
    IsDoubling μ D ↔ ∀ (x : X) (r : ℝ), μ (ball x (2 * r)) ≤ D * μ (ball x r) :=
  Iff.rfl

namespace IsDoubling

/-- The doubling inequality `μ(B(x, 2r)) ≤ D μ(B(x, r))`. -/
theorem measure_ball_two_mul_le (hD : IsDoubling μ D) (x : X) (r : ℝ) :
    μ (ball x (2 * r)) ≤ D * μ (ball x r) :=
  hD x r

/-- A doubling measure is doubling with every larger constant. -/
theorem mono (hD : IsDoubling μ D) {D' : ℝ≥0} (h : D ≤ D') : IsDoubling μ D' := fun x r ↦
  (hD x r).trans (by gcongr)

/-- Iterated doubling: `μ(B(x, 2ᵏ r)) ≤ Dᵏ μ(B(x, r))`. -/
theorem measure_ball_two_pow_mul_le (hD : IsDoubling μ D) (x : X) (r : ℝ) (k : ℕ) :
    μ (ball x (2 ^ k * r)) ≤ D ^ k * μ (ball x r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc μ (ball x (2 ^ (k + 1) * r)) = μ (ball x (2 * (2 ^ k * r))) := by rw [pow_succ']; ring_nf
      _ ≤ D * μ (ball x (2 ^ k * r)) := hD x _
      _ ≤ D * (D ^ k * μ (ball x r)) := by gcongr
      _ = D ^ (k + 1) * μ (ball x r) := by rw [pow_succ']; ring

/-- For `1 ≤ D` and `1 ≤ q`, `D ^ ⌈log₂ q⌉₊ ≤ D * q ^ (log₂ D)`. -/
private lemma pow_ceil_logb_le {D : ℝ} (hD : 1 ≤ D) {q : ℝ} (hq : 1 ≤ q) :
    D ^ ⌈Real.logb 2 q⌉₊ ≤ D * q ^ Real.logb 2 D := by
  have hD_pos : 0 < D := zero_lt_one.trans_le hD
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hlog_nn : 0 ≤ Real.logb 2 q := Real.logb_nonneg one_lt_two hq
  have hk_lt : (⌈Real.logb 2 q⌉₊ : ℝ) ≤ Real.logb 2 q + 1 := (Nat.ceil_lt_add_one hlog_nn).le
  have h2D : (2 : ℝ) ^ Real.logb 2 D = D := Real.rpow_logb two_pos one_lt_two.ne' hD_pos
  have h2q : (2 : ℝ) ^ Real.logb 2 q = q := Real.rpow_logb two_pos one_lt_two.ne' hq_pos
  calc D ^ ⌈Real.logb 2 q⌉₊ = D ^ (⌈Real.logb 2 q⌉₊ : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ D ^ (Real.logb 2 q + 1) := Real.rpow_le_rpow_of_exponent_le hD hk_lt
    _ = D * D ^ Real.logb 2 q := by rw [Real.rpow_add hD_pos, Real.rpow_one, mul_comm]
    _ = D * q ^ Real.logb 2 D := by
        congr 1
        calc D ^ Real.logb 2 q = ((2 : ℝ) ^ Real.logb 2 D) ^ Real.logb 2 q := by rw [h2D]
          _ = (2 : ℝ) ^ (Real.logb 2 D * Real.logb 2 q) := by rw [← Real.rpow_mul two_pos.le]
          _ = (2 : ℝ) ^ (Real.logb 2 q * Real.logb 2 D) := by rw [mul_comm]
          _ = ((2 : ℝ) ^ Real.logb 2 q) ^ Real.logb 2 D := by rw [Real.rpow_mul two_pos.le]
          _ = q ^ Real.logb 2 D := by rw [h2q]

/-- **Quantitative growth bound.** For a doubling measure with constant `D` and `0 < r ≤ R`,

`μ(B(x, R)) ≤ D (R / r) ^ (log₂ D) μ(B(x, r))`.

No finiteness, positivity, or `1 ≤ D` hypothesis is needed. -/
theorem measure_ball_le_of_le (hD : IsDoubling μ D) (x : X) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    μ (ball x R) ≤ ENNReal.ofReal ((D : ℝ) * (R / r) ^ Real.logb 2 D) * μ (ball x r) := by
  rcases eq_or_ne D 0 with rfl | hD0
  · have hzero : μ (ball x R) = 0 := by
      have h := hD x (R / 2)
      rw [mul_div_cancel₀ R two_ne_zero] at h
      simpa using h
    simp [hzero]
  have hD_pos : (0 : ℝ) < D := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hD0)
  have hratio : 1 ≤ R / r := (one_le_div hr).2 hR
  rcases lt_or_ge D 1 with hDlt | hD1
  · -- When `0 < D < 1`, either `μ(B(x, r)) = ∞` or `μ(B(x, r)) = 0`.
    rcases eq_or_ne (μ (ball x r)) ∞ with htop | hfin
    · have hpos : (0 : ℝ) < (D : ℝ) * (R / r) ^ Real.logb 2 D :=
        mul_pos hD_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hratio) _)
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne']
      exact le_top
    · have hle : μ (ball x r) ≤ D * μ (ball x r) :=
        (measure_mono (ball_subset_ball (by linarith))).trans (hD x r)
      have hzero : μ (ball x r) = 0 := by
        by_contra hne
        have hlt : (D : ℝ≥0∞) * μ (ball x r) < 1 * μ (ball x r) :=
          by simpa only [mul_comm] using
            ENNReal.mul_lt_mul_right hne hfin (ENNReal.coe_lt_one_iff.2 hDlt)
        rw [one_mul] at hlt
        exact hlt.not_ge hle
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (R / r) one_lt_two
      have hRk : R ≤ 2 ^ k * r := by rw [div_lt_iff₀ hr] at hk; exact hk.le
      have hR0 : μ (ball x R) = 0 :=
        le_antisymm (((measure_mono (ball_subset_ball hRk)).trans
          (hD.measure_ball_two_pow_mul_le x r k)).trans (by simp [hzero])) zero_le
      simp [hR0]
  · -- Main case `1 ≤ D`: cover `[r, R]` by `k = ⌈log₂(R / r)⌉₊` doublings.
    set k : ℕ := ⌈Real.logb 2 (R / r)⌉₊
    have hRk : R ≤ 2 ^ k * r := by
      have h2k : R / r ≤ (2 : ℝ) ^ (k : ℝ) :=
        (Real.logb_le_iff_le_rpow one_lt_two (zero_lt_one.trans_le hratio)).1 (Nat.le_ceil _)
      rw [Real.rpow_natCast, div_le_iff₀ hr] at h2k
      exact h2k
    calc μ (ball x R) ≤ μ (ball x (2 ^ k * r)) := measure_mono (ball_subset_ball hRk)
      _ ≤ (D : ℝ≥0∞) ^ k * μ (ball x r) := hD.measure_ball_two_pow_mul_le x r k
      _ ≤ ENNReal.ofReal ((D : ℝ) * (R / r) ^ Real.logb 2 D) * μ (ball x r) := by
          gcongr
          rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow]
          exact ENNReal.ofReal_le_ofReal (pow_ceil_logb_le (by exact_mod_cast hD1) hratio)

/-- **Shifted quantitative growth bound.** For a doubling measure with constant `D`, `0 < r ≤ R`,
and `y ∈ closedBall x R`,

`μ(B(x, R)) ≤ D² (R / r) ^ (log₂ D) μ(B(y, r))`.

This uses `B(x, R) ⊆ B(y, 2R)`, one doubling step, and
`TauCeti.IsDoubling.measure_ball_le_of_le`. -/
theorem measure_ball_le_of_mem_closedBall (hD : IsDoubling μ D) {x y : X} {r R : ℝ}
    (hr : 0 < r) (hR : r ≤ R) (hy : y ∈ closedBall x R) :
    μ (ball x R) ≤ ENNReal.ofReal ((D : ℝ) ^ 2 * (R / r) ^ Real.logb 2 D) * μ (ball y r) := by
  have hsub : ball x R ⊆ ball y (2 * R) := fun z hz ↦ by
    rw [mem_ball] at hz ⊢
    rw [mem_closedBall] at hy
    linarith [dist_triangle z x y, dist_comm x y]
  calc μ (ball x R) ≤ μ (ball y (2 * R)) := measure_mono hsub
    _ ≤ D * μ (ball y R) := hD y R
    _ ≤ D * (ENNReal.ofReal ((D : ℝ) * (R / r) ^ Real.logb 2 D) * μ (ball y r)) := by
        gcongr
        exact hD.measure_ball_le_of_le y hr hR
    _ = ENNReal.ofReal ((D : ℝ) ^ 2 * (R / r) ^ Real.logb 2 D) * μ (ball y r) := by
        rw [← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul D.coe_nonneg]
        ring_nf

/-- A locally finite doubling measure is finite on every ball. -/
theorem measure_ball_ne_top [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D) (x : X) (r : ℝ) :
    μ (ball x r) ≠ ∞ := by
  obtain ⟨s, hs, hμs⟩ := μ.finiteAt_nhds x
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r / ε) one_lt_two
  have hr : r ≤ 2 ^ k * ε := by rw [div_lt_iff₀ hε] at hk; exact hk.le
  refine ne_top_of_le_ne_top ?_ ((measure_mono (ball_subset_ball hr)).trans
    (hD.measure_ball_two_pow_mul_le x ε k))
  exact ENNReal.mul_ne_top (by simp) (measure_mono hεs |>.trans_lt hμs).ne

/-- **Metric doubling (finite subsets).** On a space of homogeneous type, any finite subset `t` of
`ball x R` whose points are at mutual distance at least `r > 0` has cardinality at most
`D (1 + 4 R / r) ^ (log₂ D)`. -/
theorem card_le_of_pairwise_le_dist [OpensMeasurableSpace X] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) {x : X} {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    {t : Finset X} (ht : (t : Set X) ⊆ ball x R)
    (hsep : (t : Set X).Pairwise fun a b ↦ r ≤ dist a b) :
    (t.card : ℝ) ≤ (D : ℝ) * (1 + 4 * R / r) ^ Real.logb 2 D := by
  set C : ℝ := (D : ℝ) * (1 + 4 * R / r) ^ Real.logb 2 D
  have hC_nn : 0 ≤ C := mul_nonneg D.coe_nonneg (Real.rpow_nonneg (by positivity) _)
  -- The balls `B(y, r / 2)` for `y ∈ t` are pairwise disjoint and lie inside `B(x, R + r / 2)`.
  have hdisj : (t : Set X).PairwiseDisjoint fun y ↦ ball y (r / 2) := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_left]
    intro z hza hzb
    rw [mem_ball] at hza hzb
    have := hsep ha hb hab
    linarith [dist_triangle a z b, dist_comm z a]
  have hsub_big : (⋃ y ∈ t, ball y (r / 2)) ⊆ ball x (R + r / 2) := by
    intro z hz
    simp only [mem_iUnion, exists_prop] at hz
    obtain ⟨y, hy, hzy⟩ := hz
    have hyx : y ∈ ball x R := ht hy
    rw [mem_ball] at hzy hyx ⊢
    linarith [dist_triangle z y x]
  have hsum_le : ∑ y ∈ t, μ (ball y (r / 2)) ≤ μ (ball x (R + r / 2)) := by
    rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)]
    exact measure_mono hsub_big
  -- By the growth bound at each `y ∈ t`, `μ(B(x, R + r / 2)) ≤ C μ(B(y, r / 2))`.
  have hball_lb : ∀ y ∈ t, μ (ball x (R + r / 2)) ≤ ENNReal.ofReal C * μ (ball y (r / 2)) := by
    intro y hy
    have hyx : y ∈ ball x R := ht hy
    have hsub_y : ball x (R + r / 2) ⊆ ball y (2 * R + r / 2) := fun z hz ↦ by
      rw [mem_ball] at hz hyx ⊢
      linarith [dist_triangle z x y, dist_comm x y]
    have hratio : (2 * R + r / 2) / (r / 2) = 1 + 4 * R / r := by field_simp; ring
    have hle := hD.measure_ball_le_of_le y (half_pos hr) (by linarith : r / 2 ≤ 2 * R + r / 2)
    rw [hratio] at hle
    exact (measure_mono hsub_y).trans hle
  have hmul : (t.card : ℝ≥0∞) * μ (ball x (R + r / 2)) ≤
      ENNReal.ofReal C * μ (ball x (R + r / 2)) := by
    calc (t.card : ℝ≥0∞) * μ (ball x (R + r / 2))
        = ∑ _y ∈ t, μ (ball x (R + r / 2)) := by simp
      _ ≤ ∑ y ∈ t, ENNReal.ofReal C * μ (ball y (r / 2)) := Finset.sum_le_sum hball_lb
      _ = ENNReal.ofReal C * ∑ y ∈ t, μ (ball y (r / 2)) := by rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal C * μ (ball x (R + r / 2)) := by gcongr
  have hpos : μ (ball x (R + r / 2)) ≠ 0 := (measure_ball_pos μ x (by linarith)).ne'
  have hfin : μ (ball x (R + r / 2)) ≠ ∞ := hD.measure_ball_ne_top x (R + r / 2)
  -- Cancel the positive finite measure `μ(B(x, R + r / 2))`.
  have hcard_le : (t.card : ℝ≥0∞) ≤ ENNReal.ofReal C := by
    calc (t.card : ℝ≥0∞) = (t.card : ℝ≥0∞) * μ (ball x (R + r / 2)) / μ (ball x (R + r / 2)) :=
          (ENNReal.mul_div_cancel_right hpos hfin).symm
      _ ≤ ENNReal.ofReal C * μ (ball x (R + r / 2)) / μ (ball x (R + r / 2)) := by gcongr
      _ = ENNReal.ofReal C := ENNReal.mul_div_cancel_right hpos hfin
  rw [← ENNReal.ofReal_natCast] at hcard_le
  exact (ENNReal.ofReal_le_ofReal_iff hC_nn).1 hcard_le

/-- **Metric doubling (finiteness).** On a space of homogeneous type, any subset of `ball x R`
whose points are at mutual distance at least `r > 0` is finite. -/
theorem finite_of_pairwise_le_dist [OpensMeasurableSpace X] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) {x : X} {r R : ℝ} (hr : 0 < r)
    {s : Set X} (hs : s ⊆ ball x R) (hsep : s.Pairwise fun a b ↦ r ≤ dist a b) :
    s.Finite := by
  rcases le_or_gt 0 R with hR | hR
  · by_contra hinf
    set C : ℝ := (D : ℝ) * (1 + 4 * R / r) ^ Real.logb 2 D
    obtain ⟨t, hts, hcard⟩ :=
      Set.Infinite.exists_subset_card_eq hinf (⌊C⌋₊ + 1)
    have hle := hD.card_le_of_pairwise_le_dist hr hR (hts.trans hs) (hsep.mono hts)
    have hgt : C < t.card := by
      rw [hcard]
      exact_mod_cast Nat.lt_floor_add_one C
    linarith
  · exact Set.finite_empty.subset (hs.trans (by rw [ball_eq_empty.2 hR.le]))

/-- **Metric doubling.** On a space of homogeneous type, any subset `s` of `ball x R` whose points
are at mutual distance at least `r > 0` satisfies
`s.ncard ≤ D (1 + 4 R / r) ^ (log₂ D)`. -/
theorem ncard_le_of_pairwise_le_dist [OpensMeasurableSpace X] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) {x : X} {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    {s : Set X} (hs : s ⊆ ball x R) (hsep : s.Pairwise fun a b ↦ r ≤ dist a b) :
    (s.ncard : ℝ) ≤ (D : ℝ) * (1 + 4 * R / r) ^ Real.logb 2 D := by
  have hfin := hD.finite_of_pairwise_le_dist hr hs hsep
  rw [Set.ncard_eq_toFinset_card s hfin]
  exact hD.card_le_of_pairwise_le_dist hr hR (by simpa using hs) (by simpa using hsep)

end IsDoubling

/-- **Local doubling.** A doubling measure is uniformly locally doubling
(`IsUnifLocDoublingMeasure`). -/
theorem isUnifLocDoublingMeasure_of_isDoubling (hD : IsDoubling μ D) :
    IsUnifLocDoublingMeasure μ := by
  refine ⟨⟨D ^ 2, eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) x ↦ ?_⟩⟩
  calc μ (closedBall x (2 * ε)) ≤ μ (ball x (2 ^ 2 * ε)) :=
        measure_mono (closedBall_subset_ball (by nlinarith))
    _ ≤ D ^ 2 * μ (ball x ε) := by
        simpa using hD.measure_ball_two_pow_mul_le x ε 2
    _ ≤ D ^ 2 * μ (closedBall x ε) := by gcongr; exact ball_subset_closedBall

/-- **Separability.** A space of homogeneous type is second countable. -/
theorem secondCountableTopology_of_isDoubling [OpensMeasurableSpace X] (hD : IsDoubling μ D)
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] : SecondCountableTopology X :=
  secondCountableTopology_of_measure_ball_ne_top (μ := μ) hD.measure_ball_ne_top

/-- **Bounded and unbounded spaces.** On a space of homogeneous type, `μ(X) < ∞` exactly when `X`
is bounded. -/
theorem measure_univ_lt_top_iff_isBounded [OpensMeasurableSpace X] (hD : IsDoubling μ D)
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    μ univ < ⊤ ↔ Bornology.IsBounded (univ : Set X) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · simp [univ_eq_empty_iff.2 hX]
  constructor
  · intro hfin
    by_contra hunb
    -- every complement of a ball carries at least `D⁻² μ(B(x, 1))`
    have key (R : ℝ) : μ (ball x 1) ≤ D ^ 2 * μ (ball x R)ᶜ := by
      obtain ⟨y, hy⟩ : ∃ y, max (2 * R) 1 < dist y x := by
        by_contra! hle
        exact hunb ((isBounded_iff_subset_closedBall x).2 ⟨_, fun y _ ↦ hle y⟩)
      set ρ := dist y x
      have h1 : 1 < ρ := (le_max_right _ _).trans_lt hy
      have h2 : 2 * R < ρ := (le_max_left _ _).trans_lt hy
      calc μ (ball x 1) ≤ μ (ball y (2 ^ 2 * (ρ / 2))) := measure_mono fun z hz ↦ by
            rw [mem_ball] at hz ⊢
            linarith [dist_triangle z x y, dist_comm x y]
        _ ≤ D ^ 2 * μ (ball y (ρ / 2)) := by simpa using hD.measure_ball_two_pow_mul_le y _ 2
        _ ≤ D ^ 2 * μ (ball x R)ᶜ := by
            gcongr
            intro z hz hzx
            rw [mem_ball] at hz hzx
            linarith [dist_triangle y z x, dist_comm y z]
    have hlim : Tendsto (fun n : ℕ ↦ μ (ball x n)ᶜ) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ ↦ (ball x n)ᶜ)
        (fun _ ↦ measurableSet_ball.compl.nullMeasurableSet)
        (fun m n hmn ↦ compl_subset_compl.2 (ball_subset_ball (by exact_mod_cast hmn)))
        ⟨0, ne_top_of_le_ne_top hfin.ne (measure_mono (subset_univ _))⟩
      rwa [← compl_iUnion, iUnion_ball_nat, compl_univ, measure_empty] at h
    have hlim' := ENNReal.Tendsto.const_mul (a := (D : ℝ≥0∞) ^ 2) hlim
      (Or.inr (ENNReal.pow_ne_top ENNReal.coe_ne_top))
    rw [mul_zero] at hlim'
    exact (measure_ball_pos μ x one_pos).ne'
      (le_antisymm (ge_of_tendsto' hlim' fun n ↦ key n) zero_le)
  · intro hb
    obtain ⟨R, hR⟩ := (isBounded_iff_subset_ball x).1 hb
    exact (measure_mono hR).trans_lt (hD.measure_ball_ne_top x R).lt_top

end TauCeti
