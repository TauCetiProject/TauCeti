/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Partition.Anatomy
public import TauCeti.Probability.Partition.Law
import TauCeti.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.NumberTheory.Harmonic.Bounds

/-!
# Large common divisors of two small parts

The first of the five exceptional probabilities in the generalized Łuczak–Pyber criterion
is the measure of the complement of `goodEvent 0`. For a finite measure satisfying the
pair estimate with `C ≥ 0`, we give two bounds.

* `measureReal_compl_goodEvent_zero_le` bounds this measure by
  `C (1 + log n)² · 2 / n^(κ α)` when `n^(κ α) > 1`.
* `measureReal_compl_goodEvent_zero_le_log_sq` gives the bound
  `8 C (log n)² n^(-(κ α))` for every `n ≥ 3` and `κ α > 0`.

This follows Bary-Soroker, Koukoulopoulos and Kozma, *Irreducibility of random polynomials:
general measures*, [Lemma 12.2](https://arxiv.org/abs/2007.14567v3), pp. 59–60.
-/

public section

open MeasureTheory Finset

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

private theorem measureReal_pairs_le (hC : 0 ≤ C)
    (hpair : ∀ k l : ℕ, 2 ≤ k → 2 ≤ l → (k : ℝ) ≤ n / 4 → (l : ℝ) ≤ n / 4 →
      ν.real {ρ | ({k, l} : Multiset ℕ) ≤ ρ.parts} ≤ C / ((k : ℝ) * l))
    {d : ℕ} (hd : 2 ≤ d) :
    ν.real (⋃ i ∈ smallMultipliers n d, ⋃ j ∈ smallMultipliers n d,
      {ρ : Nat.Partition n | {d * i, d * j} ≤ ρ.parts}) ≤
      C * (1 + Real.log n) ^ 2 * ((d : ℝ) ^ 2)⁻¹ := by
  let s := smallMultipliers n d
  have hlo (i : ℕ) (hi : i ∈ s) : 2 ≤ d * i :=
    hd.trans (Nat.le_mul_of_pos_right d (mem_Icc.mp (mem_filter.mp hi).1).1)
  have hsum : ∑ i ∈ s, (i : ℝ)⁻¹ ≤ 1 + Real.log n :=
    sum_inv_le_one_add_log_of_injOn s n id
      (fun _ hi ↦ (mem_Icc.mp (mem_filter.mp hi).1).2) (Set.injOn_id _)
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, C * ((d : ℝ) ^ 2)⁻¹ * (i : ℝ)⁻¹ * (j : ℝ)⁻¹ := by
      refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun i hi ↦
        (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun j hj ↦ ?_))
      refine (hpair _ _ (hlo i hi) (hlo j hj) (mem_filter.mp hi).2
        (mem_filter.mp hj).2).trans_eq ?_
      simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv]
      ring
    _ = C * (∑ i ∈ s, (i : ℝ)⁻¹) ^ 2 * ((d : ℝ) ^ 2)⁻¹ := by
      simp only [← mul_sum, ← sum_mul]
      ring
    _ ≤ _ := by
      gcongr
      exact sum_nonneg fun _ _ ↦ by positivity

/-- Large-gcd bound for a finite measure satisfying the pair estimate with `0 ≤ C`.
The cutoff need only exceed one, since the common divisor is integral. -/
theorem measureReal_compl_goodEvent_zero_le [IsFiniteMeasure ν]
    (hC : 0 ≤ C)
    (hpair : ∀ k l : ℕ, 2 ≤ k → 2 ≤ l → (k : ℝ) ≤ n / 4 → (l : ℝ) ≤ n / 4 →
      ν.real {ρ | ({k, l} : Multiset ℕ) ≤ ρ.parts} ≤ C / ((k : ℝ) * l))
    (hcut : 1 < (n : ℝ) ^ (κ * α)) :
    ν.real (goodEvent 0 n t κ δ α)ᶜ ≤
      C * (1 + Real.log n) ^ 2 * (2 / (n : ℝ) ^ (κ * α)) := by
  let m := ⌈(n : ℝ) ^ (κ * α)⌉₊
  have hm : 2 ≤ m :=
    Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by simpa using hcut))
  refine (measureReal_mono compl_goodEvent_zero_subset (measure_ne_top ν _)).trans <|
    (measureReal_biUnion_finset_le _ _).trans ?_
  refine (sum_le_sum fun d hd ↦
    measureReal_pairs_le hC hpair (hm.trans (mem_Icc.mp hd).1)).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have htail := sum_inv_sq_le_two_div_of_forall_lt (α := ℝ) (s := Icc m n) (m := m - 1)
    fun d hd ↦ lt_of_lt_of_le (by omega : m - 1 < m) (mem_Icc.mp hd).1
  rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ m)] at htail
  exact htail.trans (div_le_div_of_nonneg_left (by norm_num) (by linarith) (Nat.le_ceil _))

/-- For `n ≥ 3` and `κ α > 0`, the large-gcd failure measure is at most
`8 C (log n)² n^(-(κ α))`. For a partition law `h`, use `zero_le_one.trans h.constant`
and `h.pair`. -/
theorem measureReal_compl_goodEvent_zero_le_log_sq [IsFiniteMeasure ν] (hn : 3 ≤ n)
    (hC : 0 ≤ C)
    (hpair : ∀ k l : ℕ, 2 ≤ k → 2 ≤ l → (k : ℝ) ≤ n / 4 → (l : ℝ) ≤ n / 4 →
      ν.real {ρ | ({k, l} : Multiset ℕ) ≤ ρ.parts} ≤ C / ((k : ℝ) * l))
    (hα : 0 < κ * α) :
    ν.real (goodEvent 0 n t κ δ α)ᶜ ≤
      8 * C * (Real.log n) ^ 2 * (n : ℝ) ^ (-(κ * α)) := by
  have hlogn : 1 ≤ Real.log n := (Real.one_lt_log_of_three_le (by exact_mod_cast hn)).le
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hcut := Real.one_lt_rpow hn1 hα
  refine (measureReal_compl_goodEvent_zero_le (t := t) (δ := δ) hC hpair hcut).trans ?_
  calc
    _ ≤ C * (2 * Real.log n) ^ 2 * (2 / (n : ℝ) ^ (κ * α)) := by
      have := zero_le_one.trans hlogn
      gcongr
      linarith
    _ = _ := by rw [Real.rpow_neg (by positivity)]; ring

end TauCeti
