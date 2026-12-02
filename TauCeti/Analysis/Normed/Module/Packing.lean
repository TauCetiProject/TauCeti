/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Integral.Lebesgue.SublevelGrowth

/-!
# Packing cardinality and decay sums for separated point families

In a finite-dimensional real seminormed space `V` of dimension `d`, any family of points
`f : I → V` with pairwise separation at least `m > 0` has at most `(1 + 2 * R / m) ^ d` points
in any closed ball of radius `R` (lifting `TauCeti.card_le_of_le_dist_of_subset_closedBall` from
finite sets to arbitrary indexed families). Combining this volumetric packing bound with
`TauCeti.lintegral_ofReal_rpow_neg_le_of_measure_le_rpow` and
`TauCeti.integrable_rpow_neg_of_measure_le_rpow` for the counting measure yields summability and
explicit `tsum` bounds for negative powers of distance-controlling weights and of inverse
distances.

## Main results

* `TauCeti.encard_le_of_separated`: any subset `S : Set I` whose image lies in the closed ball
  `Metric.closedBall x₀ R` and is pairwise `m`-separated has `S.encard` at most
  `ENNReal.ofReal ((1 + 2 * R / m) ^ Module.finrank ℝ V)`.
* `TauCeti.count_sublevel_le_of_separated`: counting-measure sublevel bound for an `m`-separated
  family with `dist (f i) x₀ ≤ R * u i`.
* `TauCeti.summable_rpow_neg_of_separated` and `TauCeti.tsum_rpow_neg_le_of_separated`: if
  `dist (f i) x₀ ≤ R * u i` and `Module.finrank ℝ V < A`, then `u i ^ (-A)` is summable, and when
  `0 ≤ R` and `1 ≤ u i` its sum is at most `(1 + 2 * R / m) ^ d * (A / (A - d))`.
* `TauCeti.summable_inv_pow_of_separated` and `TauCeti.tsum_inv_pow_le_of_separated`: for any
  `m`-separated family and `Module.finrank ℝ V < n`, `(dist (f i) x₀)⁻¹ ^ n` is summable, and
  when `m ≤ dist (f i) x₀` its sum is at most `(5 / m) ^ n`.

## Provenance

Adapted from `New.encard_le_of_separated`, `New.tsum_le_of_separated`, and
`New.tsum_inv_pow_le_of_separated` in `src/Lib/General/Analysis/PackingAndSobolev.lean` of
grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC).
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti

section Packing

variable {I V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : I → V} {x₀ : V} {m R : ℝ}

/-- **Volumetric packing bound for indexed families.** In a finite-dimensional real seminormed
space `V`, any subset `S : Set I` whose image under `f : I → V` lies in `Metric.closedBall x₀ R`
and is pairwise `m`-separated (`m > 0`) has extended cardinality at most
`ENNReal.ofReal ((1 + 2 * R / m) ^ Module.finrank ℝ V)`. -/
theorem encard_le_of_separated (hm : 0 < m) {S : Set I}
    (hf : S.Pairwise fun i j ↦ m ≤ dist (f i) (f j))
    (hball : ∀ i ∈ S, f i ∈ closedBall x₀ R) :
    S.encard ≤ ENNReal.ofReal ((1 + 2 * R / m) ^ Module.finrank ℝ V) := by
  classical
  by_cases hR : R < 0
  · have hS : S = ∅ := eq_empty_of_forall_notMem fun i hi ↦
      hR.not_ge (dist_nonneg.trans (mem_closedBall.1 (hball i hi)))
    simp [hS]
  push Not at hR
  have hfinset (t : Finset I) (ht : (t : Set I) ⊆ S) :
      (t.card : ℝ) ≤ (1 + 2 * R / m) ^ Module.finrank ℝ V := by
    have hinj : Set.InjOn f t := fun i hi j hj hij ↦ by
      by_contra hne
      have hdist : m ≤ dist (f i) (f j) := hf (ht hi) (ht hj) hne
      rw [hij, dist_self] at hdist
      linarith
    rw [← Finset.card_image_of_injOn hinj]
    refine card_le_of_le_dist_of_subset_closedBall (x := x₀) hR hm ?_ ?_
    · rintro _ hy _ hz hyz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
      exact hf (ht hi) (ht hj) fun h ↦ hyz (congrArg f h)
    · rintro _ hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      exact hball i (ht hi)
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf
      (⌊(1 + 2 * R / m) ^ Module.finrank ℝ V⌋₊ + 1)
    have h1 := hfinset t ht
    rw [hcard, Nat.cast_add, Nat.cast_one] at h1
    exact (Nat.lt_floor_add_one _).not_ge h1
  rw [← hfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (hfinset hfin.toFinset (by simp))

/-- **Counting-measure sublevel bound for separated families.** If `f : I → V` is pairwise
`m`-separated (`m > 0`) and `dist (f i) x₀ ≤ R * u i` with `0 ≤ R`, then for every `r ≥ 1` the
counting measure of `{i | u i ≤ r}` is at most
`ENNReal.ofReal (r ^ d) * ENNReal.ofReal ((1 + 2 * R / m) ^ d)`, where `d = finrank ℝ V`. -/
theorem count_sublevel_le_of_separated [MeasurableSpace I] [DiscreteMeasurableSpace I]
    (hm : 0 < m) (hR : 0 ≤ R) (hf : Pairwise fun i j ↦ m ≤ dist (f i) (f j)) {u : I → ℝ}
    (hf_le : ∀ i, dist (f i) x₀ ≤ R * u i) {r : ℝ} (hr : 1 ≤ r) :
    Measure.count {i : I | u i ≤ r} ≤
      ENNReal.ofReal (r ^ (Module.finrank ℝ V : ℝ)) *
        ENNReal.ofReal ((1 + 2 * R / m) ^ Module.finrank ℝ V) := by
  have hball : ∀ i ∈ {i : I | u i ≤ r}, f i ∈ closedBall x₀ (R * r) := fun i hi ↦
    mem_closedBall.2 ((hf_le i).trans (mul_le_mul_of_nonneg_left hi hR))
  have hmul : 1 + 2 * (R * r) / m ≤ r * (1 + 2 * R / m) := by
    have h2 : 2 * (R * r) / m = r * (2 * R / m) := by ring
    linarith
  calc Measure.count {i : I | u i ≤ r}
      = ({i : I | u i ≤ r}).encard := Measure.count_apply .of_discrete
    _ ≤ ENNReal.ofReal ((1 + 2 * (R * r) / m) ^ Module.finrank ℝ V) :=
        encard_le_of_separated hm (hf.set_pairwise _) hball
    _ ≤ ENNReal.ofReal ((r * (1 + 2 * R / m)) ^ Module.finrank ℝ V) :=
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hmul _)
    _ = ENNReal.ofReal (r ^ (Module.finrank ℝ V : ℝ)) *
          ENNReal.ofReal ((1 + 2 * R / m) ^ Module.finrank ℝ V) := by
        rw [mul_pow, ENNReal.ofReal_mul (by positivity), Real.rpow_natCast]

/-- **Summability of negative powers over separated families.** If `f : I → V` is pairwise
`m`-separated (`m > 0`), `dist (f i) x₀ ≤ R * u i`, and `Module.finrank ℝ V < A`, then
`fun i ↦ u i ^ (-A)` is summable. -/
theorem summable_rpow_neg_of_separated (hm : 0 < m)
    (hf : Pairwise fun i j ↦ m ≤ dist (f i) (f j)) {u : I → ℝ}
    (hf_le : ∀ i, dist (f i) x₀ ≤ R * u i) {A : ℝ} (hA : (Module.finrank ℝ V : ℝ) < A) :
    Summable fun i ↦ u i ^ (-A) := by
  let _ : MeasurableSpace I := ⊤
  have hApos : 0 < A := lt_of_le_of_lt (Nat.cast_nonneg _) hA
  set v : I → ℝ := fun i ↦ max |u i| 1
  have hv_le : ∀ i, dist (f i) x₀ ≤ |R| * v i := fun i ↦
    (hf_le i).trans ((le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg R)))
  have hsub : ∀ r ≥ 1, Measure.count {i : I | v i ≤ r} ≤
      ENNReal.ofReal (r ^ (Module.finrank ℝ V : ℝ)) *
        ENNReal.ofReal ((1 + 2 * |R| / m) ^ Module.finrank ℝ V) := fun r hr ↦
    count_sublevel_le_of_separated hm (abs_nonneg R) hf hv_le hr
  have hint : Integrable (fun i ↦ v i ^ (-A)) Measure.count :=
    integrable_rpow_neg_of_measure_le_rpow measurable_from_top.aemeasurable
      (Filter.Eventually.of_forall fun i ↦ le_max_right _ _) hApos hA ENNReal.ofReal_ne_top hsub
  have hsumm_v : Summable fun i ↦ v i ^ (-A) := (integrable_count_iff.1 hint).of_norm
  have hfin : {i : I | 1 ≤ |u i|}ᶜ.Finite := by
    have hball : ∀ i ∈ {i : I | 1 ≤ |u i|}ᶜ, f i ∈ closedBall x₀ |R| := fun i hi ↦ by
      have hi' : |u i| < 1 := not_le.1 hi
      rw [mem_closedBall]
      exact (hf_le i).trans ((le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg R) hi'.le))
    have hne : ({i : I | 1 ≤ |u i|}ᶜ.encard : ℝ≥0∞) ≠ ⊤ :=
      ((encard_le_of_separated hm (hf.set_pairwise _) hball).trans_lt ENNReal.ofReal_lt_top).ne
    exact Set.encard_ne_top_iff.1 (by simpa using hne)
  have hdom : ∀ᶠ i in Filter.cofinite, ‖u i ^ (-A)‖ ≤ v i ^ (-A) := by
    filter_upwards [Filter.mem_cofinite.2 hfin] with i hi
    have hi1 : 1 ≤ |u i| := hi
    have hv : v i = |u i| := max_eq_left hi1
    rw [hv, Real.norm_eq_abs]
    rcases lt_trichotomy (u i) 0 with hneg | hzero | hpos
    · rw [Real.rpow_def_of_neg hneg, Real.rpow_def_of_pos (zero_lt_one.trans_le hi1),
        abs_mul, abs_of_pos (Real.exp_pos _), ← Real.log_abs]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    · simp [hzero] at hi1
      linarith
    · rw [abs_of_pos hpos, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
  exact Summable.of_norm_bounded_eventually hsumm_v hdom

/-- **Quantitative `tsum` bound for negative powers over separated families.** If `f : I → V` is
pairwise `m`-separated (`m > 0`), `1 ≤ u i`, `dist (f i) x₀ ≤ R * u i` (`0 ≤ R`), and
`Module.finrank ℝ V < A`, then
`∑' i, u i ^ (-A) ≤ (1 + 2 * R / m) ^ d * (A / (A - d))`, where `d = finrank ℝ V`. -/
theorem tsum_rpow_neg_le_of_separated (hm : 0 < m) (hR : 0 ≤ R)
    (hf : Pairwise fun i j ↦ m ≤ dist (f i) (f j)) {u : I → ℝ}
    (hu_one : ∀ i, 1 ≤ u i) (hf_le : ∀ i, dist (f i) x₀ ≤ R * u i) {A : ℝ}
    (hA : (Module.finrank ℝ V : ℝ) < A) :
    ∑' i, u i ^ (-A) ≤
      (1 + 2 * R / m) ^ Module.finrank ℝ V * (A / (A - Module.finrank ℝ V)) := by
  let _ : MeasurableSpace I := ⊤
  have hApos : 0 < A := lt_of_le_of_lt (Nat.cast_nonneg _) hA
  have hsumm : Summable fun i ↦ u i ^ (-A) := summable_rpow_neg_of_separated hm hf hf_le hA
  have hsub : ∀ r ≥ 1, Measure.count {i : I | u i ≤ r} ≤
      ENNReal.ofReal (r ^ (Module.finrank ℝ V : ℝ)) *
        ENNReal.ofReal ((1 + 2 * R / m) ^ Module.finrank ℝ V) := fun r hr ↦
    count_sublevel_le_of_separated hm hR hf hf_le hr
  have hlint := lintegral_ofReal_rpow_neg_le_of_measure_le_rpow
    (Filter.Eventually.of_forall hu_one) hApos hA hsub
  rw [lintegral_count, ← ENNReal.ofReal_tsum_of_nonneg
    (fun i ↦ Real.rpow_nonneg (zero_le_one.trans (hu_one i)) _) hsumm,
    ← ENNReal.ofReal_mul (div_nonneg hApos.le (sub_nonneg.2 hA.le)), mul_comm] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hlint

/-- **Summability of inverse powers of distance over separated families.** If `f : I → V` is
pairwise `m`-separated (`m > 0`) and `Module.finrank ℝ V < n`, then
`fun i ↦ (dist (f i) x₀)⁻¹ ^ n` is summable. -/
theorem summable_inv_pow_of_separated (hm : 0 < m)
    (hf : Pairwise fun i j ↦ m ≤ dist (f i) (f j)) {n : ℕ} (hn : Module.finrank ℝ V < n) :
    Summable fun i ↦ (dist (f i) x₀)⁻¹ ^ n := by
  have hsumm := summable_rpow_neg_of_separated (u := fun i ↦ m⁻¹ * dist (f i) x₀)
    (R := m) hm hf (fun i ↦ by rw [mul_inv_cancel_left₀ hm.ne']) (A := n) (by exact_mod_cast hn)
  have hscale (i : I) : (m⁻¹ * dist (f i) x₀) ^ (-(n : ℝ)) = m ^ n * (dist (f i) x₀)⁻¹ ^ n := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow, mul_inv]
    rw [inv_pow, inv_inv, inv_pow]
  simp_rw [hscale] at hsumm
  exact (summable_mul_left_iff (pow_ne_zero n hm.ne')).1 hsumm

/-- **Quantitative `tsum` bound for inverse powers of distance over separated families.** If
`f : I → V` is pairwise `m`-separated (`m > 0`), `m ≤ dist (f i) x₀` for all `i`, and
`Module.finrank ℝ V < n`, then `∑' i, (dist (f i) x₀)⁻¹ ^ n ≤ (5 / m) ^ n`. -/
theorem tsum_inv_pow_le_of_separated (hm : 0 < m)
    (hf : Pairwise fun i j ↦ m ≤ dist (f i) (f j))
    (hf_ge : ∀ i, m ≤ dist (f i) x₀) {n : ℕ} (hn : Module.finrank ℝ V < n) :
    ∑' i, (dist (f i) x₀)⁻¹ ^ n ≤ (5 / m) ^ n := by
  have hle := tsum_rpow_neg_le_of_separated (u := fun i ↦ m⁻¹ * dist (f i) x₀) hm hm.le hf
    (fun i ↦ (one_le_inv_mul₀ hm).2 (hf_ge i))
    (fun i ↦ by rw [mul_inv_cancel_left₀ hm.ne']) (A := n) (by exact_mod_cast hn)
  have hscale (i : I) : (m⁻¹ * dist (f i) x₀) ^ (-(n : ℝ)) = m ^ n * (dist (f i) x₀)⁻¹ ^ n := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow, mul_inv]
    rw [inv_pow, inv_inv, inv_pow]
  simp_rw [hscale, tsum_mul_left] at hle
  have hbound : ∑' i, (dist (f i) x₀)⁻¹ ^ n ≤
      m⁻¹ ^ n * ((1 + 2 * m / m) ^ Module.finrank ℝ V * (n / (n - Module.finrank ℝ V))) := by
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀' (by positivity)]
    exact hle
  rw [div_eq_mul_inv, mul_pow, mul_comm (5 ^ n)]
  refine hbound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h3 : 1 + 2 * m / m = 3 := by field_simp; ring
  rw [h3]
  set d := Module.finrank ℝ V
  have hd_le : (d : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hdiv : (n : ℝ) / ((n : ℝ) - d) ≤ n := div_le_self (Nat.cast_nonneg n) (by linarith)
  have hn_pow : (n : ℝ) ≤ (5 / 3 : ℝ) ^ n := by
    rcases le_or_gt n 2 with hn2 | hn2
    · interval_cases n <;> norm_num
    · have hn3 : 3 ≤ n := hn2
      have h3n : (5 / 3 : ℝ) ^ n = (5 / 3 : ℝ) ^ 3 * (5 / 3 : ℝ) ^ (n - 3) := by
        rw [← pow_add, add_tsub_cancel_of_le hn3]
      have h53 : (1 + 2 / 3 : ℝ) = 5 / 3 := by norm_num
      have htail : 1 + ((n - 3 : ℕ) : ℝ) * (2 / 3) ≤ (5 / 3 : ℝ) ^ (n - 3) := by
        simpa [h53] using one_add_mul_le_pow (a := (2 / 3 : ℝ)) (by norm_num) (n - 3)
      rw [Nat.cast_sub hn3, Nat.cast_ofNat] at htail
      have h3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      rw [h3n]
      nlinarith
  calc (3 : ℝ) ^ d * ((n : ℝ) / ((n : ℝ) - d))
      ≤ (3 : ℝ) ^ n * (n : ℝ) := by
        gcongr
        · exact div_nonneg (Nat.cast_nonneg _) (by linarith)
        · norm_num
    _ ≤ (3 : ℝ) ^ n * (5 / 3 : ℝ) ^ n := by gcongr
    _ = (5 : ℝ) ^ n := by rw [← mul_pow]; norm_num

end Packing

end TauCeti
