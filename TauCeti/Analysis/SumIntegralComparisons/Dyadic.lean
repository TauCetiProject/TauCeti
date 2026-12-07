/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling

/-!
# Dyadic sums and integrals

For a monotone `ω : ℝ → ℝ≥0∞`, `ρ ≥ 0` and `t > 0`, the weighted dyadic sum
`∑_{m < N} 2 ^ (-m k ρ) ω(2^m t) ^ ρ` is controlled by
`2 · 2 ^ (k ρ) t ^ (k ρ) ∫_t^{2^N t} (u ^ (-k) ω(u)) ^ ρ du / u`: on each dyadic interval
`(2^m t, 2^(m+1) t]` the integrand is at least its value with `ω` at the left end and the power of
`u` at the right end, and the dyadic intervals are disjoint. This turns discrete bounds over
dyadic radii, such as the discrete form of Marchaud's inequality for moduli of smoothness, into
integral ones.

In the same way, for every `s : ℝ` and every exponent `q`, the `Lᵠ(dt / t)` norm of
`t ↦ t ^ (-s) ω(t)` on `(0, 1]` is comparable with the `ℓ^q` norm of the dyadic samples
`(2 ^ (k s) ω(2 ^ (-k)))_k`, up to the factors `2 ^ |s|` and `(log 2) ^ (1 / q)` and the sample at
`1`, which the integral does not see. This identifies the dyadic and the continuous forms of
Besov-type quasi-norms built from a monotone modulus, in the whole range `0 < q ≤ ∞`.

## Main declarations

* `ENNReal.inv_two_rpow_pow_mul`: the dyadic weights `2 ^ (-m k ρ)` as powers of `2 ^ (-m)`.
* `Monotone.sum_rpow_le_lintegral_Ioc`: the comparison of the dyadic sum with the integral.
* `Monotone.eLpNorm_rpow_neg_mul_multHaar_le`,
  `Monotone.ofReal_rpow_mul_eLpNorm_count_le_eLpNorm_rpow_neg_mul_multHaar`: the two comparisons
  of dyadic samples in `ℓ^q` with `Lᵠ(dt / t)` norms on `(0, 1]`.
-/

public section

open Finset
open scoped ENNReal

open MeasureTheory

/-- The dyadic weights `2 ^ (-m k ρ)` as powers of `2 ^ (-m)`:
`(2 ^ (-ρ)) ^ (m k) = ((2 ^ m)⁻¹ ^ k) ^ ρ`. -/
theorem ENNReal.inv_two_rpow_pow_mul (ρ : ℝ) (m k : ℕ) :
    ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (m * k) = ((2 ^ m)⁻¹ ^ k) ^ ρ := by
  rw [ENNReal.inv_pow (a := 2) (n := m), ← pow_mul, ← ENNReal.rpow_mul_natCast,
    ← ENNReal.rpow_natCast_mul, mul_comm]

/-- On a dyadic interval `(b, 2 b]`, `b > 0`, a monotone `ω ≥ 0` and `ρ ≥ 0` give
`(b ^ (-k) ω(b)) ^ ρ ≤ 2 · 2 ^ (k ρ) ∫_b^{2b} (u ^ (-k) ω(u)) ^ ρ du / u`. -/
private theorem rpow_le_lintegral_Ioc_two_mul {ω : ℝ → ℝ≥0∞} (hω : Monotone ω) (k : ℕ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {b : ℝ} (hb : 0 < b) :
    ((ENNReal.ofReal b)⁻¹ ^ k * ω b) ^ ρ ≤
      2 * (2 ^ k) ^ ρ * ∫⁻ u in Set.Ioc b (2 * b),
        ((ENNReal.ofReal u)⁻¹ ^ k * ω u) ^ ρ / ENNReal.ofReal u := by
  set B := ENNReal.ofReal b
  have hB0 : B ≠ 0 := (ENNReal.ofReal_pos.2 hb).ne'
  have hBt : B ≠ ∞ := ENNReal.ofReal_ne_top
  have h2B : ENNReal.ofReal (2 * b) = 2 * B := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  -- the integrand is at least its value at the right end of the interval, with `ω` at the left
  have hlow : ((2 * B)⁻¹ ^ k * ω b) ^ ρ / (2 * B) * B ≤ ∫⁻ u in Set.Ioc b (2 * b),
      ((ENNReal.ofReal u)⁻¹ ^ k * ω u) ^ ρ / ENNReal.ofReal u := by
    calc ((2 * B)⁻¹ ^ k * ω b) ^ ρ / (2 * B) * B
        = ∫⁻ _ in Set.Ioc b (2 * b), ((2 * B)⁻¹ ^ k * ω b) ^ ρ / (2 * B) := by
          rw [setLIntegral_const, Real.volume_Ioc, show 2 * b - b = b by ring]
      _ ≤ _ := by
          refine setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ?_
          have hu' : ENNReal.ofReal u ≤ 2 * B := h2B ▸ ENNReal.ofReal_le_ofReal hu.2
          gcongr
          · exact hω hu.1.le
  have hhalf : 2 * (2 * B)⁻¹ * B = 1 := by
    rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul,
      ENNReal.inv_mul_cancel hB0 hBt]
  have htwo : 2 ^ k * (2 * B)⁻¹ ^ k = B⁻¹ ^ k := by
    rw [← mul_pow, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  calc (B⁻¹ ^ k * ω b) ^ ρ
      = 2 * (2 * B)⁻¹ * B * ((2 ^ k) ^ ρ * ((2 * B)⁻¹ ^ k * ω b) ^ ρ) := by
        rw [hhalf, one_mul, ← ENNReal.mul_rpow_of_nonneg _ _ hρ, ← mul_assoc, htwo]
    _ = 2 * (2 ^ k) ^ ρ * (((2 * B)⁻¹ ^ k * ω b) ^ ρ / (2 * B) * B) := by
        rw [div_eq_mul_inv]
        ring
    _ ≤ _ := by gcongr

/-- **Dyadic sums and integrals**: for a monotone `ω : ℝ → ℝ≥0∞`, `ρ ≥ 0` and `t > 0`,
`∑_{m < N} 2 ^ (-m k ρ) ω(2^m t) ^ ρ ≤ C t ^ (k ρ) ∫_t^{2^N t} (u ^ (-k) ω(u)) ^ ρ du / u` with
`C = 2 · 2 ^ (k ρ)`. -/
theorem Monotone.sum_rpow_le_lintegral_Ioc {ω : ℝ → ℝ≥0∞} (hω : Monotone ω) (k : ℕ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {t : ℝ} (ht : 0 < t) (N : ℕ) :
    ∑ m ∈ range N, ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (m * k) * ω (2 ^ m * t) ^ ρ ≤
      2 * (2 ^ k) ^ ρ * (ENNReal.ofReal t ^ k) ^ ρ *
        ∫⁻ u in Set.Ioc t (2 ^ N * t), ((ENNReal.ofReal u)⁻¹ ^ k * ω u) ^ ρ / ENNReal.ofReal u := by
  set T := ENNReal.ofReal t
  set I : ℕ → Set ℝ := fun m ↦ Set.Ioc (2 ^ m * t) (2 ^ (m + 1) * t)
  have hmono : Monotone fun m : ℕ ↦ (2 : ℝ) ^ m * t := fun _ _ h ↦
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two h) ht.le
  have hdisj : Set.PairwiseDisjoint (↑(range N)) I := fun i _ j _ hij ↦ by
    simpa [I, Function.onFun, Order.succ_eq_add_one] using hmono.pairwise_disjoint_on_Ioc_succ hij
  have hsub : (⋃ m ∈ range N, I m) ⊆ Set.Ioc t (2 ^ N * t) := by
    refine Set.iUnion₂_subset fun m hm ↦ Set.Ioc_subset_Ioc ?_ ?_
    · simpa using hmono (Nat.zero_le m)
    · exact hmono (mem_range.1 hm)
  -- each term is bounded by the integral over its own dyadic interval
  have hterm (m : ℕ) : ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (m * k) * ω (2 ^ m * t) ^ ρ ≤
      2 * (2 ^ k) ^ ρ * (T ^ k) ^ ρ * ∫⁻ u in I m,
        ((ENNReal.ofReal u)⁻¹ ^ k * ω u) ^ ρ / ENNReal.ofReal u := by
    have hb : (0 : ℝ) < 2 ^ m * t := by positivity
    have hofReal : ENNReal.ofReal (2 ^ m * t) = 2 ^ m * T := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    have hT0 : T ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
    have hweight : ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (m * k) =
        (T ^ k) ^ ρ * ((ENNReal.ofReal (2 ^ m * t))⁻¹ ^ k) ^ ρ := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hρ, ← mul_pow, hofReal,
        ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inr hT0), mul_left_comm,
        ENNReal.mul_inv_cancel hT0 ENNReal.ofReal_ne_top, mul_one, ENNReal.inv_two_rpow_pow_mul]
    have hI : I m = Set.Ioc (2 ^ m * t) (2 * (2 ^ m * t)) := by
      simp only [I, pow_succ]
      ring_nf
    calc ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (m * k) * ω (2 ^ m * t) ^ ρ
        = (T ^ k) ^ ρ * ((ENNReal.ofReal (2 ^ m * t))⁻¹ ^ k * ω (2 ^ m * t)) ^ ρ := by
          rw [hweight, ENNReal.mul_rpow_of_nonneg _ _ hρ, mul_assoc]
      _ ≤ (T ^ k) ^ ρ * (2 * (2 ^ k) ^ ρ * ∫⁻ u in I m,
            ((ENNReal.ofReal u)⁻¹ ^ k * ω u) ^ ρ / ENNReal.ofReal u) := by
          rw [hI]
          gcongr
          exact rpow_le_lintegral_Ioc_two_mul hω k hρ hb
      _ = _ := by ring
  calc ∑ m ∈ range N, ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (m * k) * ω (2 ^ m * t) ^ ρ
      ≤ ∑ m ∈ range N, 2 * (2 ^ k) ^ ρ * (T ^ k) ^ ρ * ∫⁻ u in I m,
          ((ENNReal.ofReal u)⁻¹ ^ k * ω u) ^ ρ / ENNReal.ofReal u := sum_le_sum fun m _ ↦ hterm m
    _ = 2 * (2 ^ k) ^ ρ * (T ^ k) ^ ρ * ∫⁻ u in ⋃ m ∈ range N, I m,
          ((ENNReal.ofReal u)⁻¹ ^ k * ω u) ^ ρ / ENNReal.ofReal u := by
        rw [← mul_sum, lintegral_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioc]
    _ ≤ _ := by gcongr

/-! ### Dyadic sequences and `Lᵠ(dt / t)` norms on `(0, 1]` -/

section MultHaar

open TauCeti Measure

/-- On the dyadic interval `[2 ^ (-(k + 1)), 2 ^ (-k)]` the weight `t ^ (-s)` is within a factor
`2 ^ |s|` of `2 ^ (k s)` from above and of `2 ^ ((k + 1) s)` from below. -/
private theorem rpow_neg_le_two_rpow_abs_mul_and_le {k : ℕ} {t : ℝ}
    (ht : ((2 : ℝ) ^ (k + 1))⁻¹ ≤ t) (ht' : t ≤ ((2 : ℝ) ^ k)⁻¹) (s : ℝ) :
    t ^ (-s) ≤ 2 ^ |s| * 2 ^ ((k : ℝ) * s) ∧
      (2 : ℝ) ^ (((k : ℝ) + 1) * s) ≤ 2 ^ |s| * t ^ (-s) := by
  have hinv (m : ℕ) : (((2 : ℝ) ^ m)⁻¹) ^ (-s) = 2 ^ ((m : ℝ) * s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg zero_le_two, ← Real.rpow_mul zero_le_two]
    ring_nf
  have hhalf : ((2 : ℝ) ^ (k + 1))⁻¹ = ((2 : ℝ) ^ k)⁻¹ / 2 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ (k + 1))⁻¹ := by positivity
  constructor
  · rw [← abs_neg s, ← hinv k]
    exact rpow_le_two_rpow_abs_mul (hhalf ▸ ht) (by linarith)
  · have h := rpow_le_two_rpow_abs_mul (x := t) (y := ((2 : ℝ) ^ (k + 1))⁻¹) (p := -s)
      (by linarith) (by linarith)
    rwa [hinv, abs_neg, Nat.cast_succ] at h

/-- The real powers of `2` in `ℝ≥0∞` are those in `ℝ`. -/
private theorem two_rpow_eq_ofReal (x : ℝ) : (2 : ℝ≥0∞) ^ x = ENNReal.ofReal ((2 : ℝ) ^ x) := by
  rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- The intervals `[c b ^ (μ j), c b ^ (μ j + |μ|))` with `b = 2`, `c = 1 / 2` and `μ = -1` are the
dyadic intervals `[2 ^ (-(j + 1)), 2 ^ (-j))`. -/
private theorem Ico_inv_two_mul_two_rpow (j : ℕ) :
    Set.Ico ((2 : ℝ)⁻¹ * 2 ^ (-1 * (j : ℝ))) (2⁻¹ * 2 ^ (-1 * (j : ℝ) + |(-1 : ℝ)|)) =
      Set.Ico ((2 ^ (j + 1))⁻¹) ((2 ^ j)⁻¹) := by
  rw [abs_neg, abs_one, Real.rpow_add two_pos, neg_one_mul, Real.rpow_neg zero_le_two,
    Real.rpow_natCast, Real.rpow_one, pow_succ, mul_inv]
  congr 1
  · ring
  · field_simp

/-- Up to the null set `{1}`, the interval `(0, 1]` is covered by the dyadic intervals
`[2 ^ (-(j + 1)), 2 ^ (-j))`. -/
private theorem Ioc_zero_one_ae_le_iUnion_Ico :
    Set.Ioc (0 : ℝ) 1 ≤ᵐ[multHaar] ⋃ j : ℕ, Set.Ico (((2 : ℝ) ^ (j + 1))⁻¹) ((2 ^ j)⁻¹) := by
  have h1 : multHaar {1} = 0 := by
    rw [← Set.Icc_self, multHaar_Icc one_pos le_rfl, sub_self, ENNReal.ofReal_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with t ht1 ht
  have ht' : t < 1 := lt_of_le_of_ne ht.2 ht1
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one ht.1 ht.2 (by norm_num : (0 : ℝ) < 2⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  rw [inv_pow] at hn1 hn2
  refine Set.mem_iUnion.2 ?_
  rcases hn2.lt_or_eq with hn2 | rfl
  · exact ⟨n, hn1.le, hn2⟩
  · -- `t = 2 ^ (-n)` with `n ≠ 0` lies at the left end of the `(n - 1)`-th interval
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := n) (by rintro rfl; simp at ht')
    refine ⟨m, le_rfl, ?_⟩
    gcongr
    · norm_num
    · exact Nat.lt_succ_self m

/-- **Dyadic samples bound `Lᵠ(dt / t)` norms**: for a monotone `ω : ℝ → ℝ≥0∞`, `s : ℝ` and every
exponent `q`, the `Lᵠ(dt / t)` norm of `t ↦ t ^ (-s) ω(t)` on `(0, 1]` is at most
`2 ^ |s| (log 2) ^ (1 / q)` times the `ℓ^q` norm of the dyadic samples `(2 ^ (k s) ω(2 ^ (-k)))_k`,
written as an `Lᵠ` seminorm for the counting measure. -/
theorem Monotone.eLpNorm_rpow_neg_mul_multHaar_le {ω : ℝ → ℝ≥0∞} (hω : Monotone ω) (s : ℝ)
    (q : ℝ≥0∞) :
    eLpNorm (fun t ↦ ENNReal.ofReal (t ^ (-s)) * ω t) q (multHaar.restrict (Set.Ioc 0 1)) ≤
      2 ^ |s| * ENNReal.ofReal (Real.log 2) ^ q.toReal⁻¹ *
        eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ ((k : ℝ) * s) * ω ((2 ^ k)⁻¹)) q count := by
  have hg : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (-s)) * ω t :=
    (measurable_id.pow_const _).ennreal_ofReal.mul hω.measurable
  have hcover := Ioc_zero_one_ae_le_iUnion_Ico
  simp_rw [← Ico_inv_two_mul_two_rpow] at hcover
  calc eLpNorm (fun t ↦ ENNReal.ofReal (t ^ (-s)) * ω t) q (multHaar.restrict (Set.Ioc 0 1))
      ≤ eLpNorm (fun t ↦ ENNReal.ofReal (t ^ (-s)) * ω t) q (multHaar.restrict (⋃ j : ℕ,
          Set.Ico ((2 : ℝ)⁻¹ * 2 ^ (-1 * (j : ℝ))) (2⁻¹ * 2 ^ (-1 * (j : ℝ) + |(-1 : ℝ)|)))) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono_ae hcover)
    _ ≤ ENNReal.ofReal (|(-1 : ℝ)| * Real.log 2) ^ q.toReal⁻¹ * eLpNorm (fun k : ℕ ↦
          2 ^ |s| * ((2 : ℝ≥0∞) ^ ((k : ℝ) * s) * ω ((2 ^ k)⁻¹))) q count := by
        refine eLpNorm_multHaar_restrict_iUnion_le_ofReal_rpow_mul_eLpNorm_count one_le_two
          (by norm_num) hg.aestronglyMeasurable fun j t ht ↦ ?_
        rw [Ico_inv_two_mul_two_rpow] at ht
        rw [eNorm_eq_self, ← mul_assoc, two_rpow_eq_ofReal, two_rpow_eq_ofReal,
          ← ENNReal.ofReal_mul (by positivity)]
        gcongr
        · exact (rpow_neg_le_two_rpow_abs_mul_and_le ht.1 ht.2.le s).1
        · exact hω ht.2.le
    _ = _ := by
        rw [eLpNorm_const_mul_ennreal .of_discrete, abs_neg, abs_one, one_mul]
        ring

/-- **`Lᵠ(dt / t)` norms bound dyadic samples**: for a monotone `ω : ℝ → ℝ≥0∞`, `s : ℝ` and every
exponent `q`, the `ℓ^q` norm of the dyadic samples `(2 ^ ((k + 1) s) ω(2 ^ (-(k + 1))))_k`, written
as an `Lᵠ` seminorm for the counting measure, is at most `2 ^ |s| (log 2) ^ (-1 / q)` times the
`Lᵠ(dt / t)` norm of `t ↦ t ^ (-s) ω(t)` on `(0, 1]`. The sample at `1` is not controlled by the
integral. -/
theorem Monotone.ofReal_rpow_mul_eLpNorm_count_le_eLpNorm_rpow_neg_mul_multHaar
    {ω : ℝ → ℝ≥0∞} (hω : Monotone ω) (s : ℝ) (q : ℝ≥0∞) :
    ENNReal.ofReal (Real.log 2) ^ q.toReal⁻¹ *
        eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (((k : ℝ) + 1) * s) * ω ((2 ^ (k + 1))⁻¹)) q count ≤
      2 ^ |s| *
        eLpNorm (fun t ↦ ENNReal.ofReal (t ^ (-s)) * ω t) q (multHaar.restrict (Set.Ioc 0 1)) := by
  set g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (-s)) * ω t
  have hg : Measurable g := (measurable_id.pow_const _).ennreal_ofReal.mul hω.measurable
  have hgI : Measurable ((Set.Ioc (0 : ℝ) 1).indicator g) := hg.indicator measurableSet_Ioc
  have h := ofReal_rpow_mul_eLpNorm_count_le_eLpNorm_multHaar (b := 2) (c := 2⁻¹) (μ := -1)
    (q := q) one_lt_two (by norm_num) (by norm_num)
    (hgI.const_mul (2 ^ |s|)).aestronglyMeasurable
    (g := fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (((k : ℝ) + 1) * s) * ω ((2 ^ (k + 1))⁻¹)) fun j t ht ↦ by
      rw [Ico_inv_two_mul_two_rpow] at ht
      have htI : t ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le (by positivity) ht.1, ht.2.le.trans (inv_le_one_of_one_le₀
          (one_le_pow₀ one_le_two))⟩
      rw [eNorm_eq_self, Set.indicator_of_mem htI, ← mul_assoc, two_rpow_eq_ofReal,
        two_rpow_eq_ofReal, ← ENNReal.ofReal_mul (by positivity)]
      gcongr
      · exact (rpow_neg_le_two_rpow_abs_mul_and_le ht.1 ht.2.le s).2
      · exact hω ht.1
  rwa [abs_neg, abs_one, one_mul, eLpNorm_const_mul_ennreal hgI.aestronglyMeasurable,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet] at h

end MultHaar
