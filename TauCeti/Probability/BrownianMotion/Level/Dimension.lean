/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import TauCeti.Topology.MetricSpace.BoxCountingDimension
import TauCeti.Analysis.Real.Sum.InvSqrt
import TauCeti.Probability.BrownianMotion.Level.Hit
import TauCeti.Probability.BrownianMotion.Level.Window
import TauCeti.Topology.MetricSpace.CoveringNumbers

/-!
# Level sets of Brownian motion have dimension at most one half

For a real Brownian motion `B` and a level `c`, the level set `{t | B t = c}` almost surely has
upper box-counting dimension at most `1 / 2` on every bounded set of times, and hence Hausdorff
dimension at most `1 / 2`.

Cut the time line into consecutive intervals of a common length. The level is hit in the interval
of index `k ≥ 1` with probability at most `(2 / π) / √k`
(`ProbabilityTheory.IsBrownianReal.measure_exists_mem_Icc_eq_le`), so on average at most `3 √M` of
the first `M` intervals meet the level set. Taking `M = 2 ^ m` intervals in a fixed window bounds
the mean covering numbers of the level set, and the first-moment method
(`TauCeti.ae_upperBoxDim_le_of_lintegral_le_mul`) turns this into the dimension bound.

The bounded window cannot be omitted in the box-counting statement: almost surely, every level set
is unbounded, because the path takes every value at arbitrarily large times, and an unbounded set
has infinite box-counting dimensions. The Hausdorff dimension is countably stable and needs no
window. The exceptional null set of the upper bounds may depend on the level `c`; that of the
unboundedness statements does not.

## Main results

* `ProbabilityTheory.IsBrownianReal.sum_measure_exists_mem_Icc_eq_le`: the mean number of the first
  `M` consecutive intervals of length `δ ≠ 0` that meet the level set is at most `3 √M`.
* `ProbabilityTheory.IsBrownianReal.ae_forall_isBounded_upperBoxDim_levelSet_inter_le`:
  almost surely, the intersection of the level set with every bounded set of times has upper
  box-counting dimension at most `1 / 2`.
* `ProbabilityTheory.IsBrownianReal.ae_dimH_levelSet_le`: almost surely, the level set has Hausdorff
  dimension at most `1 / 2`.
* `ProbabilityTheory.IsBrownianReal.ae_forall_not_isBounded_levelSet`: almost surely, every level
  set is unbounded.
* `ProbabilityTheory.IsBrownianReal.ae_forall_lowerBoxDim_levelSet_eq_top` and
  `ProbabilityTheory.IsBrownianReal.ae_forall_upperBoxDim_levelSet_eq_top`: almost surely, every
  level set has infinite lower and upper box-counting dimension.

## References

* C. J. Bishop, Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Lemma 6.10.5 (p. 186).
-/

public section

open Filter MeasureTheory Metric Real Set TauCeti
open scoped NNReal ENNReal

namespace ProbabilityTheory.IsBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **Mean number of intervals met by a level set.** Among the first `M` consecutive intervals of
length `δ ≠ 0`, the mean number of those in which a real Brownian motion takes the value `c` is at
most `3 √M`. -/
theorem sum_measure_exists_mem_Icc_eq_le (hB : IsBrownianReal B P) (c : ℝ) {δ : ℝ≥0} (hδ : δ ≠ 0)
    (M : ℕ) :
    ∑ k ∈ Finset.range M, P {ω | ∃ t ∈ Icc (k * δ) (k * δ + δ), B t ω = c} ≤
      ENNReal.ofReal (3 * √M) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain _ | m := M
  · simp
  have hterm (k : ℕ) : P {ω | ∃ t ∈ Icc ((k + 1 : ℕ) * δ) ((k + 1 : ℕ) * δ + δ), B t ω = c} ≤
      ENNReal.ofReal (2 / π * (√((k : ℝ) + 1))⁻¹) := by
    refine (hB.measure_exists_mem_Icc_eq_le c (mul_ne_zero (Nat.cast_ne_zero.2 k.succ_ne_zero) hδ)
      δ).trans_eq ?_
    have : (δ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hδ
    rw [← sqrt_inv]
    congr 3
    push_cast
    field_simp
  rw [Finset.sum_range_succ']
  calc _ ≤ ∑ k ∈ Finset.range m, ENNReal.ofReal (2 / π * (√((k : ℝ) + 1))⁻¹) + 1 :=
        add_le_add (Finset.sum_le_sum fun k _ ↦ hterm k) prob_le_one
    _ = ENNReal.ofReal (2 / π * ∑ k ∈ Finset.range m, (√((k : ℝ) + 1))⁻¹ + 1) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity, ← Finset.mul_sum,
          ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one]
    _ ≤ ENNReal.ofReal (3 * √(m + 1 : ℕ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hπ : 2 / π ≤ 1 := (div_le_one pi_pos).2 two_le_pi
        have hm : √(m : ℝ) ≤ √(m + 1 : ℕ) := sqrt_le_sqrt (by simp)
        have h1 : 1 ≤ √((m + 1 : ℕ) : ℝ) := one_le_sqrt.2 (by simp)
        have hsum := sum_range_inv_sqrt_succ_le m
        calc 2 / π * ∑ k ∈ Finset.range m, (√((k : ℝ) + 1))⁻¹ + 1
            ≤ 1 * (2 * √(m : ℝ)) + 1 := by gcongr
          _ ≤ 3 * √(m + 1 : ℕ) := by linarith

/-- The part before time `T` of a level set of Brownian motion almost surely has upper box-counting
dimension at most `1 / 2`. -/
private theorem ae_upperBoxDim_levelSet_inter_Iio_le (hB : IsBrownianReal B P) (c : ℝ) {T : ℝ≥0}
    (hT : T ≠ 0) : ∀ᵐ ω ∂P, upperBoxDim ({t | B t ω = c} ∩ Iio T) ≤ 2⁻¹ := by
  -- At stage `m`, cut `[0, T)` into `2 ^ m` intervals of length `δ m`; `E m k` is the event that
  -- the level is hit in the interval of index `k`, and `N m` counts these events.
  let δ (m : ℕ) : ℝ≥0 := T * 2⁻¹ ^ m
  have hδ (m : ℕ) : δ m ≠ 0 := mul_ne_zero hT (pow_ne_zero _ (inv_ne_zero two_ne_zero))
  have hTδ (m : ℕ) : T = (2 ^ m : ℕ) * δ m := by
    simp only [δ, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
    field_simp
  let E (m k : ℕ) : Set Ω := {ω | ∃ t ∈ Icc (k * δ m) (k * δ m + δ m), B t ω = c}
  let N (m : ℕ) (ω : Ω) : ℝ≥0∞ :=
    ∑ k ∈ Finset.range (2 ^ m), (toMeasurable P (E m k)).indicator 1 ω
  have hmeas (m k : ℕ) : Measurable ((toMeasurable P (E m k)).indicator (1 : Ω → ℝ≥0∞)) :=
    measurable_one.indicator (measurableSet_toMeasurable _ _)
  have hN (m : ℕ) : Measurable (N m) := Finset.measurable_fun_sum _ fun k _ ↦ hmeas m k
  -- The intervals that meet the level set cover it.
  have hcov (ω : Ω) (m : ℕ) :
      (coveringNumber (δ m) ({t | B t ω = c} ∩ Iio T) : ℝ≥0∞) ≤ N m ω := by
    classical
    have hcount : {k : ℕ | k < 2 ^ m ∧
        ({t | B t ω = c} ∩ Icc (k * δ m) (k * δ m + δ m)).Nonempty} =
          (({k ∈ Finset.range (2 ^ m) | ω ∈ E m k} : Finset ℕ) : Set ℕ) := by
      ext k
      simp [E, Set.Nonempty, and_comm]
    have h := coveringNumber_inter_Iio_mul_le_encard {t | B t ω = c} (δ m) (2 ^ m)
    rw [← hTδ m, hcount, encard_coe_eq_coe_finsetCard] at h
    refine (ENat.toENNReal_le.2 h).trans ?_
    rw [ENat.toENNReal_coe, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs with hk
    · simp [subset_toMeasurable P (E m k) hk]
    · simp
  -- The mean number of these intervals is at most `3 √(2 ^ m) = 3 √T · (δ m) ^ (-1 / 2)`.
  have hmean (m : ℕ) : ∫⁻ ω, N m ω ∂P ≤
      ENNReal.ofReal (3 * √T) * (δ m : ℝ≥0∞)⁻¹ ^ ((2⁻¹ : ℝ≥0) : ℝ) := by
    have hpos : 0 < (δ m : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hδ m))
    have h2 : ((2 ^ m : ℕ) : ℝ) = T * (δ m : ℝ)⁻¹ :=
      (eq_mul_inv_iff_mul_eq₀ hpos.ne').2 (mod_cast (hTδ m).symm)
    have hroot : (δ m : ℝ≥0∞)⁻¹ ^ ((2⁻¹ : ℝ≥0) : ℝ) = ENNReal.ofReal √(δ m : ℝ)⁻¹ := by
      rw [sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_pos (inv_pos.2 hpos),
        ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_coe_nnreal]
      norm_num
    rw [lintegral_finsetSum _ fun k _ ↦ hmeas m k, hroot, ← ENNReal.ofReal_mul (by positivity),
      mul_assoc, ← sqrt_mul T.coe_nonneg, ← h2]
    simp_rw [lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]
    exact hB.sum_measure_exists_mem_Icc_eq_le c (hδ m) (2 ^ m)
  simpa using ae_upperBoxDim_le_of_lintegral_le_mul (pos_iff_ne_zero.2 hT) (r := 2⁻¹)
    (by positivity) (inv_lt_one_of_one_lt₀ one_lt_two) (fun m ↦ (hN m).aemeasurable)
    (.of_forall fun ω ↦ .of_forall (hcov ω)) ENNReal.ofReal_ne_top (.of_forall hmean)

/-- **Level sets of Brownian motion, box-counting dimension.** For every level `c`, almost surely
the intersection of the level set `{t | B t = c}` of a real Brownian motion with every bounded set
of times has upper box-counting dimension at most `1 / 2`. -/
theorem ae_forall_isBounded_upperBoxDim_levelSet_inter_le (hB : IsBrownianReal B P) (c : ℝ) :
    ∀ᵐ ω ∂P, ∀ I : Set ℝ≥0, Bornology.IsBounded I → upperBoxDim ({t | B t ω = c} ∩ I) ≤ 2⁻¹ := by
  filter_upwards [ae_all_iff.2 fun n : ℕ ↦ hB.ae_upperBoxDim_levelSet_inter_Iio_le c
    (T := n + 1) (by positivity)] with ω hω I hI
  obtain ⟨b, hb⟩ := (isBounded_iff_bddBelow_bddAbove.1 hI).2
  obtain ⟨n, hn⟩ := exists_nat_gt b
  exact (upperBoxDim_mono (inter_subset_inter_right _ fun t ht ↦
    (hb ht).trans_lt (hn.trans (lt_add_one _)))).trans (hω n)

/-- **Level sets of Brownian motion, Hausdorff dimension.** For every level `c`, almost surely the
level set `{t | B t = c}` of a real Brownian motion has Hausdorff dimension at most `1 / 2`. -/
theorem ae_dimH_levelSet_le (hB : IsBrownianReal B P) (c : ℝ) :
    ∀ᵐ ω ∂P, dimH {t | B t ω = c} ≤ 2⁻¹ := by
  filter_upwards [hB.ae_forall_isBounded_upperBoxDim_levelSet_inter_le c] with ω hω
  have hcover : {t | B t ω = c} = ⋃ n : ℕ, {t | B t ω = c} ∩ Iic (n : ℝ≥0) := by
    rw [← inter_iUnion, iUnion_eq_univ_iff.2 fun t ↦ exists_nat_ge t, inter_univ]
  rw [hcover, dimH_iUnion]
  exact iSup_le fun n ↦ (dimH_le_upperBoxDim _).trans
    (hω _ (Icc_bot (a := (n : ℝ≥0)) ▸ isBounded_Icc _ _))

/-- **Level sets of Brownian motion are unbounded.** Almost surely, for every level `c`, the level
set `{t | B t = c}` of a real Brownian motion is unbounded. -/
theorem ae_forall_not_isBounded_levelSet (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, ¬Bornology.IsBounded {t | B t ω = c} := by
  filter_upwards [hB.ae_forall_frequently_eq_atTop] with ω hω c hbdd
  obtain ⟨b, hb⟩ := (isBounded_iff_bddBelow_bddAbove.1 hbdd).2
  obtain ⟨t, htc, hbt⟩ := ((hω c).and_eventually (eventually_gt_atTop b)).exists
  exact (hb htc).not_gt hbt

/-- Almost surely, every level set of a real Brownian motion has infinite lower box-counting
dimension. -/
theorem ae_forall_lowerBoxDim_levelSet_eq_top (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, lowerBoxDim {t | B t ω = c} = ∞ :=
  hB.ae_forall_not_isBounded_levelSet.mono fun _ hω c ↦
    lowerBoxDim_eq_top_of_not_totallyBounded fun h ↦ hω c h.isBounded

/-- Almost surely, every level set of a real Brownian motion has infinite upper box-counting
dimension. The bound `1 / 2` of `ae_forall_isBounded_upperBoxDim_levelSet_inter_le` therefore needs
a bounded set of times. -/
theorem ae_forall_upperBoxDim_levelSet_eq_top (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, upperBoxDim {t | B t ω = c} = ∞ :=
  hB.ae_forall_not_isBounded_levelSet.mono fun _ hω c ↦
    upperBoxDim_eq_top_of_not_totallyBounded fun h ↦ hω c h.isBounded

end ProbabilityTheory.IsBrownianReal
