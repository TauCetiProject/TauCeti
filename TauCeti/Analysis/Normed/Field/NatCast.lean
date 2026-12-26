/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Ostrowski
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Inverses of natural numbers in a normed field

In a normed field `K` of characteristic zero the norm restricts to an absolute value on `ℚ`. By
Ostrowski's theorem it is trivial, a power of the real absolute value, or a power `|·|_p ^ s` of a
`p`-adic absolute value. In each case the inverse of a positive integer has at most polynomial
size: `‖n⁻¹‖ ≤ n ^ c` for a constant `c ≥ 0`. In the `p`-adic case `c = s` (`|n|_p ≥ 1 / n`), in
the other two cases `c = 0`. In positive characteristic the natural numbers lie in a finite field,
so every nonzero one has norm `1` and again `c = 0`.

Together with `‖n‖ ≤ n`, in characteristic zero this bounds every integer power `‖n ^ k‖` above
and below by powers of `n`, so the polylogarithm series `∑ zⁿ / nᵏ` has radius of convergence
exactly `1` over every normed field of characteristic zero.

Consequently `‖n⁻¹‖ qⁿ → 0` for every `0 ≤ q < 1`. In characteristic zero this is the estimate
that makes termwise integration of power series lose only an arbitrarily small amount of
convergence radius; the norm estimates themselves hold in every characteristic.

## Main results

* `NormedField.charZero_of_norm_natCast_ne_one`: a nonzero natural-number cast whose norm
  differs from one forces characteristic zero, even in a normed division ring.
* `NormedField.exists_norm_inv_natCast_le_rpow`: `‖(n : K)⁻¹‖ ≤ n ^ c` for some `c ≥ 0`.
* `NormedField.exists_norm_natCast_zpow_mem_Icc`: in characteristic zero,
  `(n ^ N)⁻¹ ≤ ‖(n : K) ^ k‖ ≤ n ^ N` for some `N`, for each integer `k`.
* `NormedField.tendsto_norm_inv_natCast_mul_pow`: `‖(n : K)⁻¹‖ * q ^ n → 0` for `0 ≤ q < 1`.
* `NormedField.tendsto_norm_inv_intCast_mul_zpow_atTop`,
  `NormedField.tendsto_norm_inv_intCast_mul_zpow_atBot`: the same along the integers, as `n → ∞`
  for `0 ≤ q < 1` and as `n → -∞` for `1 < q`.
-/

public section

namespace NormedField

/-- A nonzero natural-number cast whose norm differs from one forces characteristic zero. -/
theorem charZero_of_norm_natCast_ne_one {C : Type*} [NormedDivisionRing C] {n : ℕ}
    (hnC : ‖(n : C)‖ ≠ 1) (hn0 : (n : C) ≠ 0) : CharZero C := by
  rcases CharP.exists' C with h | ⟨p, hp, hchar⟩
  · exact h
  · let := hp
    let := hchar
    let f := ZMod.castHom (dvd_refl p) C
    have hn : (n : ZMod p) ≠ 0 := fun h ↦ hn0 (by simpa using congrArg f h)
    have hunit : IsUnit (n : ZMod p) := isUnit_iff_ne_zero.mpr hn
    have horder := f.toMonoidHom.isOfFinOrder hunit.isOfFinOrder
    exact (hnC (by simpa using horder.norm_eq_one)).elim

open Filter Topology

variable (K : Type*) [NormedField K]

/-- **Inverses of natural numbers have polynomial size.** In a normed field there is `c ≥ 0`
with `‖(n : K)⁻¹‖ ≤ n ^ c` for every natural number `n`. -/
theorem exists_norm_inv_natCast_le_rpow :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, ‖(n : K)⁻¹‖ ≤ (n : ℝ) ^ c := by
  by_cases hK : CharZero K
  swap
  · -- Positive characteristic: a nonzero natural number lies in the finite prime field, so its
    -- norm is `1`.
    obtain ⟨p, hp⟩ := CharP.exists K
    have hp0 : p ≠ 0 := fun h ↦ hK (h ▸ hp).charP_to_charZero
    have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero K p).resolve_right hp0⟩
    refine ⟨0, le_rfl, fun n ↦ ?_⟩
    rw [Real.rpow_zero]
    by_cases hn : (n : K) = 0
    · simp [hn]
    · have hpow : ((n : ZMod p) : ZMod p) ^ (p - 1) = 1 := by
        refine ZMod.pow_card_sub_one_eq_one fun h ↦ hn ?_
        simpa using congrArg (ZMod.castHom (dvd_refl p) K) h
      have hpow' : (n : K) ^ (p - 1) = 1 := by
        simpa using congrArg (ZMod.castHom (dvd_refl p) K) hpow
      have hnorm : ‖(n : K)‖ = 1 :=
        (isOfFinOrder_iff_pow_eq_one.mpr ⟨p - 1, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt,
          hpow'⟩).norm_eq_one
      simp [hnorm]
  · -- The norm of `K`, restricted to `ℚ`.
    let v : AbsoluteValue ℚ ℝ := (NormedField.toAbsoluteValue K).comp (Rat.castHom K).injective
    have hv (n : ℕ) : v n = ‖(n : K)‖ := by simp [v]
    -- It suffices to bound `‖(n : K)‖` from below by `n ^ (-c)` for positive `n`.
    suffices h : ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 0 < n → (n : ℝ) ^ (-c) ≤ v n by
      obtain ⟨c, hc, h⟩ := h
      refine ⟨c, hc, fun n ↦ ?_⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using Real.rpow_nonneg le_rfl c
      · have hn' := h n hn
        rw [hv, Real.rpow_neg (Nat.cast_nonneg n)] at hn'
        rw [norm_inv]
        exact inv_le_of_inv_le₀ (by positivity) hn'
    by_cases hnt : v.IsNontrivial
    · rcases Rat.AbsoluteValue.equiv_real_or_padic v hnt with hreal | ⟨p, ⟨hp, hpad⟩, -⟩
      · -- A power of the real absolute value: positive integers have norm at least `1`.
        obtain ⟨t, ht, heq⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 hreal
        refine ⟨0, le_rfl, fun n hn ↦ ?_⟩
        have h1 : v n ^ t = n := by
          simpa using congrFun heq n
        rw [neg_zero, Real.rpow_zero]
        by_contra! hlt
        have := Real.rpow_lt_one (v.nonneg _) hlt ht
        rw [h1] at this
        exact absurd this (not_lt.2 (by exact_mod_cast hn))
      · -- `v ^ t` is a `p`-adic absolute value, so `v = |·|_p ^ (1 / t)`: use `|n|_p ≥ 1 / n`.
        obtain ⟨t, ht, heq⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 hpad
        refine ⟨t⁻¹, inv_nonneg.2 ht.le, fun n hn ↦ ?_⟩
        have h1 : v n ^ t = padicNorm p n := by
          simpa using congrFun heq n
        have h2 : (n : ℝ)⁻¹ ≤ padicNorm p n := by
          have : NeZero n := ⟨hn.ne'⟩
          have hnorm : ‖(n : ℚ_[p])‖ = padicNorm p n := by simpa using Padic.eq_padicNorm (p := p) n
          exact hnorm ▸ Padic.inv_natCast_le_norm_natCast n
        calc (n : ℝ) ^ (-t⁻¹) = ((n : ℝ)⁻¹) ^ t⁻¹ := by
              rw [Real.rpow_neg (Nat.cast_nonneg n), Real.inv_rpow (Nat.cast_nonneg n)]
          _ ≤ (v n ^ t) ^ t⁻¹ := by
              rw [h1]
              exact Real.rpow_le_rpow (by positivity) h2
                (inv_nonneg.2 ht.le)
          _ = v n := Real.rpow_rpow_inv (v.nonneg _) ht.ne'
    · -- The trivial absolute value: nonzero integers have norm `1`.
      refine ⟨0, le_rfl, fun n hn ↦ ?_⟩
      rw [AbsoluteValue.not_isNontrivial_iff] at hnt
      rw [hnt n (by exact_mod_cast hn.ne'), neg_zero, Real.rpow_zero]

/-- The integer powers `(a ^ |j|)⁻¹ ≤ x ^ j ≤ a ^ |j|` of a positive real `x` with `x ≤ a` and
`x⁻¹ ≤ a`. -/
private theorem zpow_mem_Icc_of_le_of_inv_le {x a : ℝ} (hx : 0 < x) (hxa : x ≤ a)
    (hxa' : x⁻¹ ≤ a) (j : ℤ) : x ^ j ∈ Set.Icc (a ^ j.natAbs)⁻¹ (a ^ j.natAbs) := by
  have hax : a⁻¹ ≤ x := inv_le_of_inv_le₀ hx hxa'
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · simp only [zpow_natCast, Int.natAbs_natCast]
    exact ⟨inv_pow a m ▸ pow_le_pow_left₀ (inv_nonneg.mpr (hx.le.trans hxa)) hax m,
      pow_le_pow_left₀ hx.le hxa m⟩
  · simp only [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    exact ⟨inv_anti₀ (pow_pos hx m) (pow_le_pow_left₀ hx.le hxa m),
      inv_pow x m ▸ pow_le_pow_left₀ (inv_nonneg.mpr hx.le) hxa' m⟩

/-- **Integer powers of positive integers have polynomial size.** In a normed field of
characteristic zero, for every integer `k` there is `N` with `(n ^ N)⁻¹ ≤ ‖(n : K) ^ k‖ ≤ n ^ N`
for every positive integer `n`. -/
theorem exists_norm_natCast_zpow_mem_Icc [CharZero K] (k : ℤ) :
    ∃ N : ℕ, ∀ n : ℕ, 0 < n → ‖(n : K) ^ k‖ ∈ Set.Icc ((n : ℝ) ^ N)⁻¹ ((n : ℝ) ^ N) := by
  obtain ⟨c, -, hc⟩ := exists_norm_inv_natCast_le_rpow K
  refine ⟨(⌈c⌉₊ + 1) * k.natAbs, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < ‖(n : K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hn.ne')
  -- `‖n‖` and `‖n‖⁻¹` are both at most `n ^ (⌈c⌉₊ + 1)`.
  have hle' : ‖(n : K)‖ ≤ n := by simpa using Nat.norm_cast_le (α := K) n
  have hle : ‖(n : K)‖ ≤ (n : ℝ) ^ (⌈c⌉₊ + 1) := hle'.trans (le_self_pow₀ hn1 (by omega))
  have hinv : ‖(n : K)‖⁻¹ ≤ (n : ℝ) ^ (⌈c⌉₊ + 1) := by
    calc ‖(n : K)‖⁻¹ = ‖(n : K)⁻¹‖ := (norm_inv _).symm
      _ ≤ (n : ℝ) ^ c := hc n
      _ ≤ (n : ℝ) ^ (⌈c⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil c)
      _ ≤ (n : ℝ) ^ (⌈c⌉₊ + 1) := by
        rw [Real.rpow_natCast]
        exact pow_le_pow_right₀ hn1 (by omega)
  rw [norm_zpow, pow_mul]
  exact zpow_mem_Icc_of_le_of_inv_le hpos hle hinv k

/-- In a normed field, `‖(n : K)⁻¹‖ * q ^ n → 0` for every `0 ≤ q < 1`:
the inverses of the natural numbers grow more slowly than any exponential. -/
theorem tendsto_norm_inv_natCast_mul_pow {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    Tendsto (fun n : ℕ ↦ ‖(n : K)⁻¹‖ * q ^ n) atTop (𝓝 0) := by
  obtain ⟨c, -, hc⟩ := exists_norm_inv_natCast_le_rpow K
  -- Bound `n ^ c` by the natural power `n ^ ⌈c⌉₊`, which `qⁿ` beats.
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ⌈c⌉₊ * q ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one _ (by rwa [abs_of_nonneg hq₀])
  refine squeeze_zero' (.of_forall fun n ↦ by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  gcongr
  calc ‖(n : K)⁻¹‖ ≤ (n : ℝ) ^ c := hc n
    _ ≤ (n : ℝ) ^ (⌈c⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
          (Nat.le_ceil c)
    _ = (n : ℝ) ^ ⌈c⌉₊ := Real.rpow_natCast _ _

/-- In a normed field, `‖(n : K)⁻¹‖ * q ^ n → 0` as the integer `n` tends to `∞`, for every
`0 ≤ q < 1`. -/
theorem tendsto_norm_inv_intCast_mul_zpow_atTop {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    Tendsto (fun n : ℤ ↦ ‖(n : K)⁻¹‖ * q ^ n) atTop (𝓝 0) := by
  refine ((tendsto_norm_inv_natCast_mul_pow K hq₀ hq₁).comp
    (tendsto_atTop_atTop.2 fun m ↦ ⟨m, fun n hn ↦ by omega⟩ : Tendsto Int.toNat atTop atTop)).congr'
      ?_
  filter_upwards [eventually_ge_atTop 0] with n hn
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  simp

/-- In a normed field, `‖(n : K)⁻¹‖ * q ^ n → 0` as the integer `n` tends to `-∞`, for every
`q > 1`. -/
theorem tendsto_norm_inv_intCast_mul_zpow_atBot {q : ℝ} (hq : 1 < q) :
    Tendsto (fun n : ℤ ↦ ‖(n : K)⁻¹‖ * q ^ n) atBot (𝓝 0) := by
  refine ((tendsto_norm_inv_intCast_mul_zpow_atTop K (inv_nonneg.2 (zero_le_one.trans hq.le))
    (inv_lt_one_of_one_lt₀ hq)).comp tendsto_neg_atBot_atTop).congr fun n ↦ ?_
  simp [inv_zpow', norm_neg]

end NormedField
