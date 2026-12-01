/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.RealSubfield
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import TauCeti.NumberTheory.Chebyshev.SignProgressions

/-!
# The logarithmic cost of short signed Frobenius orbits

Small order on a host containing a real dyadic cyclotomic layer forces the underlying prime
into two residue classes at a reduced dyadic level. Summing `log p / p` over these classes gives
an estimate uniform in the host, the set of discarded primes, and the upper search cutoff.

This is the short-orbit part of the loss bound of Levent Alpöge's
`Formalism.RankGapBounds.WeightedMeanData.Data.LoP` in
[`MeanBoundSecondForm.lean`][alpoege].

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/RankGapBounds/MeanBoundSecondForm.lean
-/

public section

open Filter Real
open IsCyclotomicExtension.Rat (galEquivZMod)
open TauCeti.IsCyclotomicExtension.Rat (realCyclotomicSubfield)

namespace TauCeti.FrobeniusRiesz

/-- The logarithmic weight of integers whose signed Artin lifts have short or odd order
on `E` is at most `T * log X * (1 + log X) / 2^n`, where `T` is the order cutoff and
`X` bounds the integers. Only the dyadic cyclotomic exponent of each lift is prescribed,
so the estimate can also be used for lifts at primes ramified in the odd part. -/
theorem sum_log_div_short_signed_frobenius_le {N n : ℕ} [NeZero N] {L : Type*}
    [Field L] [NumberField L] [IsCyclotomicExtension {N} ℚ L]
    (h : 2 ^ (n + 2) ∣ N) (E : IntermediateField ℚ L) [Normal ℚ E]
    (hE : realCyclotomicSubfield h ≤ E) {s : Finset ℕ} {T X : ℝ}
    (hT : 1 ≤ T) (hX : 1 ≤ X) (hhi : ∀ p ∈ s, (p : ℝ) ≤ X)
    (hs : ∀ p ∈ s, ∃ σ : Gal(L/ℚ),
      (ZMod.unitsMap h (galEquivZMod N L σ) : ZMod (2 ^ (n + 2))) = -(p : ZMod _) ∧
      ((orderOf (σ.restrictNormal E) : ℝ) < T ∨ Odd (orderOf (σ.restrictNormal E)))) :
    ∑ p ∈ s, log p / p ≤ T * log X * (1 + log X) / (2 : ℝ) ^ n := by
  have : 0 ≤ log X := log_nonneg hX
  by_cases hTn : T ≤ (2 : ℝ) ^ n
  swap
  · refine (sum_log_div_le_log_mul_one_add_log hX hhi).trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = (2 : ℝ) ^ n * log X * (1 + log X) := by ring
      _ ≤ _ := by gcongr; exact le_of_not_ge hTn
  let k := Nat.log 2 ⌊T⌋₊
  have hk : 2 ^ k ≤ ⌊T⌋₊ := Nat.pow_log_le_self 2
    (Nat.ne_of_gt (Nat.floor_pos.mpr hT))
  have hkT : (2 : ℝ) ^ k ≤ T := (by exact_mod_cast hk : (2 : ℝ) ^ k ≤ ⌊T⌋₊).trans
    (Nat.floor_le (by linarith))
  have hkn := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (by exact_mod_cast hkT.trans hTn : 2 ^ k ≤ 2 ^ n)
  have hTk : T < (2 : ℝ) ^ (k + 1) := (Nat.lt_floor_add_one T).trans_le (by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊T⌋₊)
  let t := n + 2 - k
  have ht : t + k = n + 2 := by dsimp [t]; omega
  have hsign (p : ℕ) (hp : p ∈ s) : (p : ZMod (2 ^ t)) = 1 ∨ (p : ZMod (2 ^ t)) = -1 := by
    obtain ⟨σ, hσ, horder⟩ := hs p hp
    have hexponent {m : ℕ} (hm : m = n + 2) (hd : 2 ^ m ∣ N) :
        (ZMod.unitsMap hd (galEquivZMod N L σ) : ZMod (2 ^ m)) = -(p : ZMod _) := by
      subst m
      exact hσ
    refine IsCyclotomicExtension.Rat.natCast_eq_one_or_neg_one_of_orderOf_restrictNormal_lt_or_odd
      (ht ▸ h) E (by simpa only [ht] using hE) σ (hexponent ht _) ?_
    exact horder.imp (fun hp' ↦ by exact_mod_cast hp'.trans hTk) id
  have hpow : (2 : ℝ) ^ t * 2 ^ k = 4 * 2 ^ n := by rw [← pow_add, ht, pow_add]; ring
  calc
    _ ≤ 4 * log X * (1 + log X) / (2 : ℝ) ^ t := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        sum_log_div_le_of_natCast_eq_one_or_eq_neg_one hX hhi hsign
    _ = (2 : ℝ) ^ k * log X * (1 + log X) / 2 ^ n := by
      apply (div_eq_div_iff (by positivity) (by positivity)).mpr
      linear_combination -(log X * (1 + log X)) * hpow
    _ ≤ _ := by gcongr

/-- If the real dyadic layer has degree at least `x²`, the logarithmic weight of the
short and odd-order signed Frobenius exceptions is at most `1/x` for all large `x`.
Here short means order less than `x^δ`, and the search cutoff has logarithm at most
`A * x^β`. For nonnegative exponents the condition is `δ + 2 * β < 1`.
The threshold is independent of the host and the cutoff. -/
theorem eventually_sum_log_div_short_signed_frobenius_le (A : ℝ) {δ β : ℝ}
    (hexp : max δ 0 + 2 * max β 0 < 1) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {N n : ℕ} [NeZero N] {L : Type*} [Field L] [NumberField L]
        [IsCyclotomicExtension {N} ℚ L] (h : 2 ^ (n + 2) ∣ N)
        (E : IntermediateField ℚ L) [Normal ℚ E], realCyclotomicSubfield h ≤ E →
        x ^ 2 ≤ (2 : ℝ) ^ n → ∀ {s : Finset ℕ} {X : ℝ},
        1 ≤ X → log X ≤ A * x ^ β → (∀ p ∈ s, (p : ℝ) ≤ X) →
        (∀ p ∈ s, ∃ σ : Gal(L/ℚ),
          (ZMod.unitsMap h (galEquivZMod N L σ) : ZMod (2 ^ (n + 2))) = -(p : ZMod _) ∧
          ((orderOf (σ.restrictNormal E) : ℝ) < x ^ δ ∨ Odd (orderOf (σ.restrictNormal E)))) →
        ∑ p ∈ s, log p / p ≤ 1 / x := by
  let d := max δ 0
  let b := max β 0
  let C := max A 0
  have hpos : 0 < 1 - (d + 2 * b) := sub_pos.mpr hexp
  have hscale := (tendsto_rpow_atTop hpos).eventually_ge_atTop (C * (1 + C))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hscale] with x hx hlarge
  intro N n _ L _ _ _ h E _ hE hn s X hX hlog hhi hs
  have hx₀ : 0 < x := by positivity
  have : 0 ≤ log X := log_nonneg hX
  have hδ : x ^ δ ≤ x ^ d := rpow_le_rpow_of_exponent_le hx (le_max_left ..)
  have hlog' : log X ≤ C * x ^ b :=
    (hlog.trans (mul_le_mul_of_nonneg_right (le_max_left A 0) (by positivity))).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx (le_max_left β 0))
        (le_max_right A 0))
  have hlog'' : 1 + log X ≤ (1 + C) * x ^ b := by
    rw [add_mul, one_mul]
    exact add_le_add (one_le_rpow hx (le_max_right ..)) hlog'
  calc
    _ ≤ x ^ d * log X * (1 + log X) / (2 : ℝ) ^ n := by
      have hT : 1 ≤ x ^ d := one_le_rpow hx (le_max_right δ 0)
      refine sum_log_div_short_signed_frobenius_le h E hE hT hX hhi ?_
      intro p hp
      obtain ⟨σ, hσ, hr⟩ := hs p hp
      exact ⟨σ, hσ, hr.imp (fun hlt ↦ hlt.trans_le hδ) id⟩
    _ ≤ x ^ d * (C * x ^ b) * ((1 + C) * x ^ b) / x ^ 2 := by gcongr
    _ = C * (1 + C) * x ^ (d + 2 * b) / x ^ 2 := by
      calc
        _ = C * (1 + C) * (x ^ d * x ^ b * x ^ b) / x ^ 2 := by ring
        _ = _ := by rw [← rpow_add hx₀, ← rpow_add hx₀]; ring_nf
    _ ≤ x ^ (1 - (d + 2 * b)) * x ^ (d + 2 * b) / x ^ 2 := by gcongr
    _ = 1 / x := by
      rw [← rpow_add hx₀, sub_add_cancel, rpow_one, pow_two]
      field_simp

end TauCeti.FrobeniusRiesz
