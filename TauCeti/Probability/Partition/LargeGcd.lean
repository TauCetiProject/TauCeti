/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Partition.Anatomy
public import TauCeti.Probability.Partition.Law
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Analysis.PSeries

/-!
# Large common divisors of two small parts

A pair with a large gcd contributes to the union over common divisors. For each divisor
the pair bound gives two harmonic sums, including the diagonal where a part occurs twice.
Summing the reciprocal squares gives a bound uniform in the exponent once the gcd cutoff
is at least two.

This follows Bary-Soroker, Koukoulopoulos and Kozma, *Irreducibility of random polynomials:
general measures*, [Lemma 12.2](https://arxiv.org/abs/2007.14567v3), pp. 59–60.
-/

public section

open MeasureTheory Finset Filter

namespace TauCeti

variable {n : ℕ} {ν : Measure (Nat.Partition n)} {C t κ δ α : ℝ}

private noncomputable def smallMultipliers (n d : ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun i ↦ ((d * i : ℕ) : ℝ) ≤ n / 4

private theorem exists_smallMultiplier {ρ : Nat.Partition n} {d k : ℕ} (hk : k ∈ ρ.parts)
    (hkn : (k : ℝ) ≤ n / 4) (hd : d ∣ k) : ∃ i ∈ smallMultipliers n d, d * i = k := by
  obtain ⟨i, rfl⟩ := hd
  have hpos := ρ.parts_pos hk
  have hi := Nat.pos_of_mul_pos_left hpos
  have hd := Nat.pos_of_mul_pos_right hpos
  exact ⟨i, mem_filter.mpr ⟨mem_Icc.mpr ⟨hi, (Nat.le_mul_of_pos_left i hd).trans
    (Nat.Partition.le_of_mem_parts hk)⟩, hkn⟩, rfl⟩

private theorem compl_goodEvent_zero_subset :
    (goodEvent 0 n t κ δ α)ᶜ ⊆
      ⋃ d ∈ Icc ⌈(n : ℝ) ^ (κ * α)⌉₊ n, ⋃ i ∈ smallMultipliers n d,
        ⋃ j ∈ smallMultipliers n d, {ρ : Nat.Partition n | {d * i, d * j} ≤ ρ.parts} := by
  intro ρ h
  rw [Set.mem_compl_iff, mem_goodEvent_zero] at h
  push Not at h
  obtain ⟨k, l, hkn, hln, hpair, hlarge⟩ := h
  have hk : k ∈ ρ.parts := Multiset.mem_of_le hpair (by simp)
  have hl : l ∈ ρ.parts := Multiset.mem_of_le hpair (by simp)
  have hd := (Nat.gcd_le_left l (ρ.parts_pos hk)).trans (Nat.Partition.le_of_mem_parts hk)
  obtain ⟨i, hi, hki⟩ := exists_smallMultiplier hk hkn (Nat.gcd_dvd_left k l)
  obtain ⟨j, hj, hlj⟩ := exists_smallMultiplier hl hln (Nat.gcd_dvd_right k l)
  refine Set.mem_iUnion₂.mpr ⟨k.gcd l, mem_Icc.mpr ⟨Nat.ceil_le.mpr hlarge, hd⟩,
    Set.mem_iUnion₂.mpr ⟨i, hi, Set.mem_iUnion₂.mpr ⟨j, hj, ?_⟩⟩⟩
  simpa [hki, hlj] using hpair

private theorem PartitionLaw.measureReal_pairs_le (h : PartitionLaw n ν C t κ δ)
    {d : ℕ} (hd : 2 ≤ d) :
    ν.real (⋃ i ∈ smallMultipliers n d, ⋃ j ∈ smallMultipliers n d,
      {ρ : Nat.Partition n | {d * i, d * j} ≤ ρ.parts}) ≤
      C * (1 + Real.log n) ^ 2 * ((d : ℝ) ^ 2)⁻¹ := by
  let s := smallMultipliers n d
  have hC := zero_le_one.trans h.constant
  have hlo (i : ℕ) (hi : i ∈ s) : 2 ≤ d * i :=
    hd.trans (Nat.le_mul_of_pos_right d (mem_Icc.mp (mem_filter.mp hi).1).1)
  have hsum : ∑ i ∈ s, (i : ℝ)⁻¹ ≤ 1 + Real.log n := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ ↦ by positivity)).trans ?_
    simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log n
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, C * ((d : ℝ) ^ 2)⁻¹ * (i : ℝ)⁻¹ * (j : ℝ)⁻¹ := by
      refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun i hi ↦
        (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun j hj ↦ ?_))
      refine (h.pair _ _ (hlo i hi) (hlo j hj) (mem_filter.mp hi).2
        (mem_filter.mp hj).2).trans_eq ?_
      simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv]
      ring
    _ = C * (∑ i ∈ s, (i : ℝ)⁻¹) ^ 2 * ((d : ℝ) ^ 2)⁻¹ := by
      simp only [← mul_sum, ← sum_mul]
      ring
    _ ≤ _ := by
      gcongr
      exact sum_nonneg fun _ _ ↦ by positivity

/-- Finite-degree large-gcd bound with the exact cutoff. Only finiteness of the measure
is needed for the real-valued union bound. -/
theorem PartitionLaw.measureReal_compl_goodEvent_zero_le [IsFiniteMeasure ν]
    (h : PartitionLaw n ν C t κ δ) (hcut : 2 ≤ (n : ℝ) ^ (κ * α)) :
    ν.real (goodEvent 0 n t κ δ α)ᶜ ≤
      C * (1 + Real.log n) ^ 2 * (2 / (n : ℝ) ^ (κ * α)) := by
  let m := ⌈(n : ℝ) ^ (κ * α)⌉₊
  have hm : 2 ≤ m := by exact_mod_cast hcut.trans (Nat.le_ceil _)
  have hC := zero_le_one.trans h.constant
  refine (measureReal_mono compl_goodEvent_zero_subset (measure_ne_top ν _)).trans <|
    (measureReal_biUnion_finset_le _ _).trans ?_
  refine (sum_le_sum fun d hd ↦ h.measureReal_pairs_le (hm.trans (mem_Icc.mp hd).1)).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have htail := sum_inv_sq_le_two_div_of_forall_lt (α := ℝ) (s := Icc m n) (m := m - 1)
    fun d hd ↦ lt_of_lt_of_le (by omega : m - 1 < m) (mem_Icc.mp hd).1
  rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ m)] at htail
  exact htail.trans (div_le_div_of_nonneg_left (by norm_num) (by linarith) (Nat.le_ceil _))

/-- Uniform large-gcd failure estimate. The threshold depends only on a positive lower
bound for `κ * α`. In particular one can take `b = κ * ε / 2` for every
`α = δ / 4 - θ / 2` with `θ ≤ δ / 2 - ε`. -/
theorem exists_large_gcd_failure_bound {b : ℝ} (hb : 0 < b) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, ∀ (ν : Measure (Nat.Partition n)) [IsFiniteMeasure ν]
      {C t κ δ α : ℝ}, PartitionLaw n ν C t κ δ → b ≤ κ * α →
        ν.real (goodEvent 0 n t κ δ α)ᶜ ≤
          8 * C * (Real.log n) ^ 2 * (n : ℝ) ^ (-(κ * α)) := by
  have hpow := (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 <|
    (eventually_ge_atTop (3 : ℕ)).and ((hpow.eventually (eventually_ge_atTop 2)).and
      (hlog.eventually (eventually_ge_atTop 1)))
  refine ⟨N, (hN N le_rfl).1, ?_⟩
  intro n hn ν _ C t κ δ α h hα
  obtain ⟨hn3, hp, hl⟩ := hN n hn
  have hlogn : 1 ≤ Real.log n := hl
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hcut : 2 ≤ (n : ℝ) ^ (κ * α) :=
    le_trans hp (Real.rpow_le_rpow_of_exponent_le hn1 hα)
  have hC := zero_le_one.trans h.constant
  refine (h.measureReal_compl_goodEvent_zero_le hcut).trans ?_
  calc
    _ ≤ C * (2 * Real.log n) ^ 2 * (2 / (n : ℝ) ^ (κ * α)) := by
      have := zero_le_one.trans hlogn
      gcongr
      linarith
    _ = _ := by rw [Real.rpow_neg (by positivity)]; ring

end TauCeti
