/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Padics.PadicNumbers
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.NumberTheory.Bernoulli.PadicIntegral
import TauCeti.NumberTheory.Padics.FermatLittle
import TauCeti.NumberTheory.Padics.Measure.Norm
import TauCeti.NumberTheory.Padics.Measure.Smoothing.UnitRestriction
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.PadicNorm
import TauCeti.NumberTheory.Padics.PrimitiveRootModEq

/-!
# Kummer's congruences for the Bernoulli numbers

Let `p` be a prime and let `m` be a natural number that is not divisible by `p - 1`. If
`m ≡ n` modulo `p ^ N (p - 1)`, then

`(1 - p ^ (m - 1)) B_m / m ≡ (1 - p ^ (n - 1)) B_n / n` modulo `p ^ (N + 1)`.

For `m` and `n` greater than `N + 1` the Euler factors can be omitted. In particular the residue of
`B_m / m` modulo `p` depends only on `m` modulo `p - 1`, for `m > 1`. There are no conditions on the
divisibility of `m`, `n`, `m + 1` or `n + 1` by `p`, and no bound on `m` and `n`.

For the proof, let `u` be a unit of `ℤ_p`. The smoothed Bernoulli measure `μ_u` is a `ℤ_p`-valued
measure on `ℤ_p`, and its restriction to `ℤ_pˣ` has the moments
`∫ x ^ (m - 1) = (1 - p ^ (m - 1)) (1 - u ^ m) B_m / m`. By Euler's theorem the functions
`x ^ (m - 1)` and `x ^ (n - 1)` are congruent modulo `p ^ (N + 1)` on `ℤ_pˣ`, and so are `u ^ m` and
`u ^ n`. The factor `1 - u ^ m` is a unit when `u` reduces to a primitive root modulo `p`.

As an application, whether `p` divides the numerator of some `B_{2k} / k` with `k ≥ 1` is decided by
the finitely many numbers `B_2, B_4, …, B_{p-3}`. For odd `p`, Kummer's criterion says that `p`
divides the numerator of one of these exactly when `p` is irregular.

## Main results

* `TauCeti.norm_one_sub_pow_mul_bernoulli_div_sub_le`: Kummer's congruence modulo `p ^ (N + 1)`,
  with Euler factors.
* `TauCeti.norm_bernoulli_div_sub_le`: the congruence without Euler factors, for `m, n > N + 1`.
* `TauCeti.dvd_num_bernoulli_div_iff_of_modEq`: for `m ≡ n` modulo `p - 1`, the prime `p` divides
  the numerator of `B_m / m` if and only if it divides that of `B_n / n`.
* `TauCeti.forall_not_dvd_num_bernoulli_two_mul_div_iff`: the prime `p` divides no numerator of
  `B_{2k} / k`, `k ≥ 1`, if and only if it divides no numerator of `B_n` for even `2 ≤ n ≤ p - 3`.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Corollary 5.14 and Theorem 5.16.
* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Essential Number
  Theory 4 (2025), §4.
-/

public section

open AbstractMeasure

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

/-- **Kummer's congruences.** If `p - 1` does not divide `m` and `m ≡ n` modulo `p ^ N (p - 1)`,
then `(1 - p ^ (m - 1)) B_m / m` and `(1 - p ^ (n - 1)) B_n / n` are congruent modulo
`p ^ (N + 1)`. -/
theorem norm_one_sub_pow_mul_bernoulli_div_sub_le {m n N : ℕ} (hm : ¬ p - 1 ∣ m)
    (h : m ≡ n [MOD p ^ N * (p - 1)]) :
    ‖(((1 - (p : ℚ) ^ (m - 1)) * (bernoulli m / m) -
      (1 - (p : ℚ) ^ (n - 1)) * (bernoulli n / n) : ℚ) : ℚ_[p])‖ ≤
        (p : ℝ) ^ (-(N + 1 : ℕ) : ℤ) := by
  have hn : ¬ p - 1 ∣ n := (h.dvd_iff (dvd_mul_left _ _)).not.1 hm
  obtain ⟨u, hu⟩ := PadicInt.exists_unit_forall_isUnit_pow_sub_one p
  obtain _ | m := m
  · simp at hm
  obtain _ | n := n
  · simp at hn
  have hu : ‖((u : ℤ_[p]) : ℚ_[p]) ^ (m + 1) - 1‖ = 1 := by
    exact_mod_cast PadicInt.isUnit_iff.1 (hu _ hm)
  -- The moments of the restriction of `μ_u` to the units are congruent, by Euler's theorem.
  have hμ : ‖unitRestriction (Units.padicSmoothedMeasure u) (ContinuousMap.id ℤ_[p] ^ m) -
      unitRestriction (Units.padicSmoothedMeasure u) (ContinuousMap.id ℤ_[p] ^ n)‖ ≤
        (p : ℝ) ^ (-(N + 1 : ℕ) : ℤ) := by
    rw [← map_sub, unitRestriction_apply]
    refine norm_apply_le_of_forall_norm_le _ fun x ↦ ?_
    by_cases hx : (p : ℤ_[p]) ∣ x
    · simpa [pMultiplesIndicator_eq_one hx] using zpow_nonneg p.cast_nonneg _
    · obtain ⟨v, rfl⟩ := not_not.1 (PadicInt.not_isUnit_iff_dvd.not.2 hx)
      simpa [pMultiplesIndicator_eq_zero hx] using
        PadicInt.norm_units_pow_sub_pow_le v (Nat.ModEq.add_right_cancel' 1 h)
  -- The factor `1 - u ^ n` can be replaced by `1 - u ^ m`, as `B_n / n` is `p`-integral.
  have hb : ‖(1 - (p : ℚ_[p]) ^ n) * ((bernoulli (n + 1) / (n + 1) : ℚ) : ℚ_[p])‖ ≤ 1 := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
      (by simpa using norm_bernoulli_div_le_one hn)
    have h1 := PadicInt.norm_le_one (1 - (p : ℤ_[p]) ^ n)
    rwa [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_one, PadicInt.coe_pow,
      PadicInt.coe_natCast] at h1
  have hu' := PadicInt.norm_units_pow_sub_pow_le u h
  rw [PadicInt.norm_def, PadicInt.coe_sub] at hμ hu'
  rw [Units.ordinaryMoment_unitRestriction_padicSmoothedMeasure,
    Units.ordinaryMoment_unitRestriction_padicSmoothedMeasure] at hμ
  have key := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hμ
    (((norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) hb)).trans hu'))
  rw [← norm_neg] at key
  rw [← one_mul ‖_‖, ← hu, ← norm_mul]
  convert key using 2
  push_cast
  ring

/-- **Kummer's congruences without Euler factors.** If `p - 1` does not divide `m` and `m ≡ n`
modulo `p ^ N (p - 1)`, where `m` and `n` are greater than `N + 1`, then `B_m / m` and `B_n / n` are
congruent modulo `p ^ (N + 1)`. For `N = 0` the residue of `B_m / m` modulo `p` depends only on
`m > 1` modulo `p - 1`. -/
theorem norm_bernoulli_div_sub_le {m n N : ℕ} (hm : ¬ p - 1 ∣ m)
    (h : m ≡ n [MOD p ^ N * (p - 1)]) (hNm : N + 1 < m) (hNn : N + 1 < n) :
    ‖((bernoulli m / m - bernoulli n / n : ℚ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(N + 1 : ℕ) : ℤ) := by
  have hn : ¬ p - 1 ∣ n := (h.dvd_iff (dvd_mul_left _ _)).not.1 hm
  -- The term `p ^ (k - 1) B_k / k` vanishes modulo `p ^ (N + 1)` for `k > N + 1`.
  have hE {k : ℕ} (hk : ¬ p - 1 ∣ k) (hNk : N + 1 < k) :
      ‖(p : ℚ_[p]) ^ (k - 1) * ((bernoulli k / k : ℚ) : ℚ_[p])‖ ≤
        (p : ℝ) ^ (-(N + 1 : ℕ) : ℤ) := by
    rw [norm_mul, Padic.norm_p_pow]
    refine (mul_le_of_le_one_right (zpow_nonneg p.cast_nonneg _)
      (norm_bernoulli_div_le_one hk)).trans ?_
    exact zpow_le_zpow_right₀ (mod_cast (Fact.out : p.Prime).one_le) (by omega)
  have key := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    (norm_one_sub_pow_mul_bernoulli_div_sub_le hm h)
    ((IsUltrametricDist.norm_sub_le_max _ _).trans (max_le (hE hm hNm) (hE hn hNn))))
  convert key using 2
  push_cast
  ring

/-- For `m ≡ n` modulo `p - 1`, both different from `1` and not divisible by `p - 1`, the prime `p`
divides the numerator of `B_m / m` if and only if it divides the numerator of `B_n / n`. -/
theorem dvd_num_bernoulli_div_iff_of_modEq {m n : ℕ} (hm : ¬ p - 1 ∣ m) (h : m ≡ n [MOD p - 1])
    (hm1 : m ≠ 1) (hn1 : n ≠ 1) :
    (p : ℤ) ∣ (bernoulli m / m).num ↔ (p : ℤ) ∣ (bernoulli n / n).num := by
  have hn : ¬ p - 1 ∣ n := (h.dvd_iff dvd_rfl).not.1 hm
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hlt : ‖((bernoulli m / m : ℚ) : ℚ_[p]) - ((bernoulli n / n : ℚ) : ℚ_[p])‖ < 1 := by
    rw [← Rat.cast_sub]
    refine (norm_bernoulli_div_sub_le (N := 0) hm (by simpa using h) (by omega)
      (by omega)).trans_lt ?_
    exact zpow_lt_one_of_neg₀ (mod_cast (Fact.out : p.Prime).one_lt) (by simp)
  rw [← not_iff_not, ← Padic.one_le_norm_ratCast_iff_not_dvd_num,
    ← Padic.one_le_norm_ratCast_iff_not_dvd_num]
  have key {a b : ℚ_[p]} (hab : ‖a - b‖ < 1) (ha : 1 ≤ ‖a‖) : 1 ≤ ‖b‖ := by
    by_contra! hb
    exact ha.not_gt <| by
      simpa using (IsUltrametricDist.norm_add_le_max (a - b) b).trans_lt (max_lt hab hb)
  exact ⟨key hlt, key (by rwa [norm_sub_rev])⟩

/-- **The numerators of all divided Bernoulli numbers.** The prime `p` divides the numerator of
`B_{2k} / k` for no `k ≥ 1` if and only if it divides the numerator of `B_n` for no even `n` with
`2 ≤ n ≤ p - 3`. By Kummer's criterion the second condition says, for odd `p`, that `p` is a regular
prime. For `p = 2` and `p = 3` both conditions hold. -/
theorem forall_not_dvd_num_bernoulli_two_mul_div_iff :
    (∀ k : ℕ, k ≠ 0 → ¬ (p : ℤ) ∣ (bernoulli (2 * k) / k).num) ↔
      ∀ n : ℕ, Even n → 2 ≤ n → n + 3 ≤ p → ¬ (p : ℤ) ∣ (bernoulli n).num := by
  have hp : p.Prime := Fact.out
  simp only [← Padic.one_le_norm_ratCast_iff_not_dvd_num]
  refine ⟨fun h n hn h2 hnp ↦ ?_, fun h k hk ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := hn
    have hj : ‖(j : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2
      (Nat.coprime_of_lt_prime (by omega) (by omega) hp)
    simpa [hj, two_mul] using h j (by omega)
  by_cases hpk : p - 1 ∣ 2 * k
  · exact Padic.one_le_norm_div_natCast
      (Bernoulli.not_dvd_num_bernoulli (Nat.pos_of_ne_zero hk) hpk) hk
  have hp2 : p ≠ 2 := by rintro rfl; simp at hpk
  -- Replace `2k` by its remainder `r` modulo the even number `p - 1`.
  obtain ⟨c, hc⟩ := hp.even_sub_one hp2
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * k % (p - 1) := ⟨_, rfl⟩
  have hr0 : r ≠ 0 := fun h0 ↦ hpk (Nat.dvd_of_mod_eq_zero (hr ▸ h0))
  have hrlt : r < p - 1 := hr ▸ Nat.mod_lt _ (Nat.sub_pos_of_lt hp.one_lt)
  have hre : Even r := by
    rw [hr, Nat.even_iff, Nat.mod_mod_of_dvd _ ⟨c, by omega⟩]
    omega
  obtain ⟨s, hs⟩ := hre
  have h1 := Padic.one_le_norm_div_natCast (Padic.one_le_norm_ratCast_iff_not_dvd_num.1
    (h r ⟨s, hs⟩ (by omega) (by omega))) hr0
  rw [Padic.one_le_norm_ratCast_iff_not_dvd_num, ← dvd_num_bernoulli_div_iff_of_modEq hpk
    (hr ▸ (Nat.mod_modEq _ _).symm) (by omega) (by omega),
    ← Padic.one_le_norm_ratCast_iff_not_dvd_num] at h1
  have h2 : ‖(2 : ℚ_[p])‖ = 1 := Padic.norm_two_eq_one hp2
  have hq : bernoulli (2 * k) / k = 2 * (bernoulli (2 * k) / (2 * k : ℕ)) := by
    push_cast
    field_simp
  rwa [hq, Rat.cast_mul, norm_mul, Rat.cast_ofNat, h2, one_mul]

end TauCeti
