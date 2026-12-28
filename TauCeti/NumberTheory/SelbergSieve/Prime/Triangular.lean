/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.PrimeCounting
import TauCeti.NumberTheory.SelbergSieve.BrunTitchmarsh

/-!
# Brun–Titchmarsh for triangular weights

To bound the contribution of the two edges of a smoothed prime interval,
sum the sieve bound over all the prime endpoints. The ranks of the primes
sum to at least half the square of their number. Completing the square
eliminates that number and gives the factor one half from the area of
a triangle. The same argument handles rising and falling weights.
Choosing `z = √y / log² y` gives an explicit estimate with leading term
`y² / log y`, uniformly in the left endpoint.

This allows a common sieving level even for very short subintervals, as
needed at the edges in Carneiro, Milinovich and Soundararajan,
*Fourier optimization and prime gaps*, §6.
-/

public section

open Finset Real

namespace TauCeti

private theorem sum_rank_ge (s : Finset ℕ) (f : ℕ → ℝ) :
    (#s : ℝ) ^ 2 ≤ 2 * ∑ p ∈ s, (#{q ∈ s | f p ≤ f q} : ℝ) := by
  have h (p q : ℕ) :
      1 ≤ (if f p ≤ f q then (1 : ℝ) else 0) + (if f q ≤ f p then 1 else 0) := by
    rcases le_total (f p) (f q) with he | he <;> simp [he] <;> split <;> norm_num
  have hs := sum_le_sum (s := s) fun p _ ↦ sum_le_sum (s := s) fun q _ ↦ h p q
  rw [show (#s : ℝ) ^ 2 = ∑ _p ∈ s, ∑ _q ∈ s, (1 : ℝ) by simp [sq]]
  refine hs.trans_eq ?_
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun p q ↦ if f q ≤ f p then (1 : ℝ) else 0), two_mul]
  simp only [sum_boole]

private theorem sum_le_of_rank_bound (s : Finset ℕ) (f : ℕ → ℝ) {y l E : ℝ}
    (hl : 0 < l)
    (h : ∀ p ∈ s, (#{q ∈ s | f p ≤ f q} : ℝ) ≤ (y - f p) / l + E) :
    ∑ p ∈ s, f p ≤ (y + E * l) ^ 2 / (2 * l) := by
  have he (p : ℕ) (hp : p ∈ s) :
      (#{q ∈ s | f p ≤ f q} : ℝ) * l ≤ y + E * l - f p := by
    have hh := (le_div_iff₀ hl).mp (sub_le_iff_le_add.mpr (h p hp))
    linarith
  have ht := sum_le_sum he
  rw [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul] at ht
  have hr := mul_le_mul_of_nonneg_right (sum_rank_ge s f) hl.le
  have hu : (#s : ℝ) ^ 2 * l ≤ 2 * (#s * (y + E * l) - ∑ p ∈ s, f p) := by
    linarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hu hl.le, sq_nonneg (#s * l - (y + E * l))]

private theorem count_window_le {u v z : ℝ} (huv : u ≤ v) (hz : 1 < z) :
    (#{p ∈ Ioc ⌊u⌋₊ ⌊v⌋₊ | p.Prime} : ℝ) ≤
      (v - u) / log z + (z ^ 2 * (1 + 2 * log z) ^ 2 + z + 1) := by
  have he := primeCounting_floor_add_sub_le_div_log_add u (v - u) (sub_nonneg.mpr huv) hz
  rw [add_sub_cancel] at he
  rw [← Icc_add_one_left_eq_Ioc, Nat.card_filter_Icc_prime,
    ← Nat.primeCounting_eq_primeCounting'_succ,
    Nat.cast_sub (Nat.monotone_primeCounting (Nat.floor_mono huv))]
  linarith

private theorem falling_rank {x y z : ℝ} (hz : 1 < z) :
    let s := (Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime
    ∀ p ∈ s, (#(s.filter fun q : ℕ ↦ x + y - p ≤ x + y - q) : ℝ) ≤
      (y - (x + y - p)) / log z + (z ^ 2 * (1 + 2 * log z) ^ 2 + z + 2) := by
  intro s p hp
  have hx : x ≤ p := by
    have ht := (mem_Ioc.mp (mem_filter.mp hp).1).1
    exact le_of_not_gt fun h ↦ ht.not_ge (Nat.le_floor h.le)
  have hsub : (s.filter fun q : ℕ ↦ x + y - p ≤ x + y - q) ⊆ (Ioc ⌊x⌋₊ p).filter Nat.Prime := by
    intro q hq
    obtain ⟨hm, h⟩ := mem_filter.mp hq
    obtain ⟨hi, hq⟩ := mem_filter.mp hm
    have hqp : q ≤ p := by exact_mod_cast (show (q : ℝ) ≤ p by linarith)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1, hqp⟩, hq⟩
  have he := count_window_le hx hz
  rw [Nat.floor_natCast] at he
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans (he.trans ?_)
  rw [show y - (x + y - p) = (p : ℝ) - x by ring]
  linarith

private theorem rising_rank {x y z : ℝ} (hz : 1 < z) :
    let s := (Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime
    ∀ p ∈ s, (#(s.filter fun q : ℕ ↦ p - x ≤ q - x) : ℝ) ≤
      (y - (p - x)) / log z + (z ^ 2 * (1 + 2 * log z) ^ 2 + z + 2) := by
  intro s p hp
  obtain ⟨hi, hpp⟩ := mem_filter.mp hp
  have hy : (p : ℝ) ≤ x + y := (Nat.le_floor_iff' hpp.ne_zero).mp (mem_Ioc.mp hi).2
  have hsub : (s.filter fun q : ℕ ↦ p - x ≤ q - x) ⊆
      insert p ((Ioc p ⌊x + y⌋₊).filter Nat.Prime) := by
    intro q hq
    obtain ⟨hm, h⟩ := mem_filter.mp hq
    obtain ⟨hi, hq⟩ := mem_filter.mp hm
    have hpq : p ≤ q := by exact_mod_cast (show (p : ℝ) ≤ q by linarith)
    rcases hpq.eq_or_lt with rfl | ht
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Ioc.mpr ⟨ht, (mem_Ioc.mp hi).2⟩, hq⟩)
  have he := count_window_le hy hz
  rw [Nat.floor_natCast] at he
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans (card_insert_le ..))).trans ?_
  rw [Nat.cast_add, Nat.cast_one, show y - (p - x) = x + y - p by ring]
  linarith

/-- A pair of uniform sieve bounds for sums over the primes in `(x, x+y]`
weighted by the distance to either endpoint. -/
theorem sum_prime_endpoint_distances_le {z : ℝ} (x y : ℝ) (hz : 1 < z) :
    let s := (Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime
    let E := z ^ 2 * (1 + 2 * log z) ^ 2 + z + 2
    let B := (y + E * log z) ^ 2 / (2 * log z)
    (∑ p ∈ s, (x + y - p)) ≤ B ∧ (∑ p ∈ s, (p - x)) ≤ B := by
  intro s E B
  exact ⟨sum_le_of_rank_bound s (fun p ↦ x + y - p) (log_pos hz) (falling_rank hz),
    sum_le_of_rank_bound s (fun p ↦ p - x) (log_pos hz) (rising_rank hz)⟩


private theorem log_level_bounds {L : ℝ} (hL : 32 ≤ L) :
    1 ≤ log L ∧ 4 * log L + 1 < L := by
  have h₀ : 0 < L := by linarith
  have h₁ : log 32 = 5 * log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, log_pow]
    norm_num
  have h₂ := log_le_sub_one_of_pos (show 0 < L / 32 by positivity)
  rw [log_div h₀.ne' (by norm_num), h₁] at h₂
  constructor
  · have hl := log_le_log (by norm_num) hL
    linarith only [hl, h₁, log_two_gt_d9]
  · linarith only [h₂, hL, log_two_lt_d9]

private theorem sieve_error_le {L z l : ℝ} (hz : 1 < z) (hl : 0 < l)
    (hu : 2 * l + 4 ≤ L) :
    4 * l ^ 2 * (z ^ 2 * (1 + 2 * l) ^ 2 + z + 2) ≤ z ^ 2 * L ^ 4 := by
  have h₁ : (1 + 2 * l) ^ 2 + 3 ≤ L ^ 2 := by
    nlinarith only [hl, hu, sq_nonneg (L - (2 * l + 4)),
      mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 * l + 4)]
  have h₂ : z + 2 ≤ z ^ 2 * 3 := by nlinarith
  have h₃ : 4 * l ^ 2 ≤ L ^ 2 := by linarith only [h₁, hl]
  calc
    _ ≤ L ^ 2 * (z ^ 2 * ((1 + 2 * l) ^ 2 + 3)) := by
      gcongr
      linarith only [h₂]
    _ ≤ L ^ 2 * (z ^ 2 * L ^ 2) := by gcongr
    _ = _ := by ring

private theorem absorb_sieve_error {l y E : ℝ} (hl : 1 < 2 * l)
    (he : 0 ≤ E) (h : 4 * l ^ 2 * E ≤ y) :
    (y + E * l) ^ 2 / (2 * l) ≤ y ^ 2 / (2 * l - 1) := by
  have hl₀ : 0 < l := by linarith
  have hy : 0 ≤ y := le_trans (by positivity : 0 ≤ 4 * l ^ 2 * E) h
  have he' : l ^ 2 * E ≤ y := by linarith only [h, hy]
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith only [mul_le_mul_of_nonneg_right h hy,
    mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ 2 * l * E), sq_nonneg (E * l)]

/-- Brun–Titchmarsh with triangular weights in either direction. The explicit
denominator has leading term `log y`, uniformly in the position of the interval. -/
theorem sum_prime_endpoint_distances_le_div_log (x : ℝ) {y : ℝ}
    (hL : 32 ≤ log y) :
    let s := (Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime
    let B := y ^ 2 / (log y - 4 * log (log y) - 1)
    (∑ p ∈ s, (x + y - p)) ≤ B ∧ (∑ p ∈ s, (p - x)) ≤ B := by
  have h₀ : 0 < log y := by linarith
  obtain ⟨ha, hb⟩ := log_level_bounds hL
  rcases le_or_gt y 0 with hy | hy
  · have hu : ⌊x + y⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
    have h : 0 ≤ y ^ 2 / (log y - 4 * log (log y) - 1) :=
      div_nonneg (sq_nonneg y) (by linarith)
    simpa only [Ioc_eq_empty_of_le hu, filter_empty, sum_empty] using And.intro h h
  let z := √y / log y ^ 2
  have heq : 2 * log z = log y - 4 * log (log y) := by
    rw [show z = √y / log y ^ 2 from rfl,
      log_div (by positivity) (pow_ne_zero 2 h₀.ne'), log_sqrt hy.le, log_pow]
    push_cast
    ring
  have hl : 1 < 2 * log z := by linarith
  have hz : 1 < z := by
    have h : 1 < exp (log z) := one_lt_exp_iff.mpr (by linarith)
    rwa [exp_log (by unfold z; positivity : 0 < z)] at h
  have herr := sieve_error_le hz (log_pos hz) (show 2 * log z + 4 ≤ log y by linarith)
  rw [show z ^ 2 * log y ^ 4 = y by
    unfold z
    rw [div_pow, sq_sqrt hy.le]
    field_simp] at herr
  have h := absorb_sieve_error hl (E := z ^ 2 * (1 + 2 * log z) ^ 2 + z + 2)
    (by positivity) herr
  rw [← heq]
  have ht := sum_prime_endpoint_distances_le x y hz
  exact ⟨ht.1.trans h, ht.2.trans h⟩

end TauCeti
