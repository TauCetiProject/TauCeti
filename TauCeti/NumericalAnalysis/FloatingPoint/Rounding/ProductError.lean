/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.Basic
public import TauCeti.NumericalAnalysis.FloatingPoint.Spacing

/-!
# The error of a rounded product and 2MultFMA

Let `x₁, x₂` be numbers of a floating-point format, with exponents `e₁, e₂` and integral
significands `M₁, M₂`. Their product `x = x₁ x₂ = M₁ M₂ β ^ (e₁ + e₂ - 2p + 2)` is an integral
multiple of `β ^ (k - p + 1)`, where `k = e₁ + e₂ - p + 1`. If `|x| ≤ Ω`, every rounding function
returns a number `r` with `|x - r| < quantum x` and `exponent x ≤ exponent r`
(`TauCeti.FloatingPointFormat.IsRounding.exists_eq_coe_abs_sub_lt_quantum`). If `x` is not a
number, its exponent is at least `k`, so `r` is a multiple of `quantum x` and hence of
`β ^ (k - p + 1)`, and `quantum x ≤ β ^ (k + 1)` because `|x| < β ^ (2p) β ^ (k - p + 1)`. So the
error `x - r` is an integral multiple of `β ^ (k - p + 1)` of magnitude less than `β ^ (k + 1)`:
it is a number of the format with exponent `k` as soon as `k ≥ emin`, which is the exponent
condition `e₁ + e₂ ≥ emin + p - 1`. This holds in every rounding mode
(`TauCeti.FloatingPointFormat.IsRounding.mul_sub_mem_numbers`).

2MultFMA computes `r₁ = RN(x₁ x₂)` and `r₂ = RN(x₁ x₂ - r₁)` with one fused multiply-add
(`TauCeti.twoMultFMA`). Under the same hypotheses the error `x₁ x₂ - r₁` is a number, so it is
not rounded, and `r₁ + r₂ = x₁ x₂` (`TauCeti.FloatingPointFormat.twoMultFMA_add`).

## Main definitions

* `TauCeti.twoMultFMA`: the 2MultFMA algorithm for a rounding function `rnd : ℝ → ℝ`.

## Main results

* `TauCeti.FloatingPointFormat.IsRounding.exists_eq_coe_abs_sub_lt_quantum`: in every mode the
  rounding of `x` with `|x| ≤ Ω` is a number `r` with `|x - r| < quantum x` and
  `exponent x ≤ exponent r`.
* `TauCeti.FloatingPointFormat.IsRounding.mul_sub_mem_numbers`: the error of a rounded product
  is a number of the format, in every rounding mode, under the exponent condition.
* `TauCeti.FloatingPointFormat.twoMultFMA_add`: 2MultFMA is an error-free transformation.

## References

* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., Birkhäuser, 2018,
  (4.2), pp. 111–112, and Algorithm 4.8, p. 112.

The statements of the product-error lemma and of the exactness of 2MultFMA are adapted from
`mul_sub_round_mem_numbers` and `twoMultFMA_add` in B. Braams, `lean-NASC`, file
`NASC/FloatingPoint/ErrorFree.lean` (<https://github.com/bjbraams/lean-NASC>), which treats
rounding to nearest; the proof here covers every rounding mode.
-/

public section

namespace TauCeti

/-- 2MultFMA: `r₁ = ∘(x₁ x₂)` and `r₂ = ∘(x₁ x₂ - r₁)` by one fused multiply-add. -/
def twoMultFMA (rnd : ℝ → ℝ) (x₁ x₂ : ℝ) : ℝ × ℝ :=
  let r := rnd (x₁ * x₂)
  (r, rnd (x₁ * x₂ - r))

/-- The first output of 2MultFMA is the rounded product. -/
@[simp]
theorem twoMultFMA_fst (rnd : ℝ → ℝ) (x₁ x₂ : ℝ) : (twoMultFMA rnd x₁ x₂).1 = rnd (x₁ * x₂) :=
  (rfl)

/-- The second output of 2MultFMA is the rounded error of the rounded product. -/
@[simp]
theorem twoMultFMA_snd (rnd : ℝ → ℝ) (x₁ x₂ : ℝ) :
    (twoMultFMA rnd x₁ x₂).2 = rnd (x₁ * x₂ - rnd (x₁ * x₂)) :=
  (rfl)

namespace FloatingPointFormat

variable {F : FloatingPointFormat}

/-- The largest finite number is below `β ^ (emax + 1)`. -/
theorem maxFinite_lt_radix_zpow_emax_add_one :
    F.maxFinite < (F.radix : ℝ) ^ (F.emax + 1) := by
  rw [maxFinite_eq, zpow_add_one₀ F.radix_pos.ne', mul_comm _ (F.radix : ℝ)]
  exact mul_lt_mul_of_pos_right (sub_lt_self _ (zpow_pos F.radix_pos _)) (zpow_pos F.radix_pos _)

/-- A nonzero real number that does not overflow has exponent at most `emax`. -/
theorem exponent_le_emax_of_abs_le_maxFinite {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ F.maxFinite) :
    F.exponent x ≤ F.emax := by
  have := (Int.lt_zpow_iff_log_lt F.one_lt_radix_nat (abs_pos.2 hx0)).1
    (hx.trans_lt maxFinite_lt_radix_zpow_emax_add_one)
  rw [exponent_def]
  exact max_le F.emin_lt_emax.le (by omega)

/-- The significand `β ^ (p - 1)` at the exponent `e` has the value `β ^ e`. -/
theorem value_radix_pow_precision_sub_one (e : ℤ) :
    F.value ((F.radix : ℤ) ^ (F.precision - 1)) e = (F.radix : ℝ) ^ e := by
  rw [value_def, Int.cast_pow, Int.cast_natCast, ← zpow_natCast, ← zpow_add₀ F.radix_pos.ne']
  congr 1
  have := F.two_le_precision
  omega

/-- The significand `β ^ (p - 1)` is in range. -/
theorem abs_radix_pow_precision_sub_one_lt :
    |(F.radix : ℤ) ^ (F.precision - 1)| < (F.radix : ℤ) ^ F.precision := by
  rw [abs_of_nonneg (pow_nonneg (by positivity) _)]
  exact pow_lt_pow_right₀ (by exact_mod_cast F.one_lt_radix_nat)
    (by have := F.two_le_precision; omega)

/-- An integral multiple `m * quantum x` with `|m| ≤ β ^ p` of the quantum of a real `x` with
exponent at most `emax` is a number of the format, unless it overflows. -/
theorem intCast_mul_quantum_mem_numbers_or_maxFinite_lt {x : ℝ} (hx : F.exponent x ≤ F.emax)
    {m : ℤ} (hm : |m| ≤ (F.radix : ℤ) ^ F.precision) :
    (m : ℝ) * F.quantum x ∈ F.numbers ∨ F.maxFinite < |(m : ℝ) * F.quantum x| := by
  rw [← value_exponent]
  rcases hm.lt_or_eq with hm | hm
  · exact .inl (F.value_mem_numbers (F.valid_iff.2 ⟨hm, F.emin_le_exponent x, hx⟩))
  -- `m = ± β ^ p` is `± β ^ (p - 1)` at the next exponent
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℤ, |s| = (F.radix : ℤ) ^ (F.precision - 1) ∧
      m = s * (F.radix : ℤ) ^ 1 := by
    have hpow : (F.radix : ℤ) ^ F.precision =
        (F.radix : ℤ) ^ (F.precision - 1) * (F.radix : ℤ) ^ 1 := by
      rw [← pow_add]
      congr 1
      have := F.two_le_precision
      omega
    rcases (abs_eq (by positivity)).1 hm with h | h
    · exact ⟨(F.radix : ℤ) ^ (F.precision - 1), abs_of_nonneg (by positivity), by rw [h, hpow]⟩
    · exact ⟨-(F.radix : ℤ) ^ (F.precision - 1), by rw [abs_neg, abs_of_nonneg (by positivity)],
        by rw [h, hpow, neg_mul]⟩
  rw [F.value_mul_radix_pow, Nat.cast_one]
  rcases (show F.exponent x + 1 ≤ F.emax ∨ F.exponent x = F.emax by omega) with he | he
  · refine .inl (F.value_mem_numbers (F.valid_iff.2
      ⟨hs ▸ lt_of_abs_lt abs_radix_pow_precision_sub_one_lt, ?_, he⟩))
    have := F.emin_le_exponent x
    omega
  · right
    rw [abs_value, hs, value_radix_pow_precision_sub_one, he]
    exact maxFinite_lt_radix_zpow_emax_add_one

/-- The product of two numbers is the product of their integral significands times
`β ^ (e₁ + e₂ - 2p + 2)`. -/
theorem mul_eq_intCast_mul_radix_zpow {x₁ x₂ : ℝ} (h₁ : x₁ ∈ F.numbers) (h₂ : x₂ ∈ F.numbers) :
    x₁ * x₂ = ((F.integralSignificand x₁ * F.integralSignificand x₂ : ℤ) : ℝ) *
      (F.radix : ℝ) ^ (F.exponent x₁ + F.exponent x₂ - 2 * F.precision + 2) := by
  have hQ : (F.radix : ℝ) ^ (F.exponent x₁ + F.exponent x₂ - 2 * F.precision + 2) =
      F.quantum x₁ * F.quantum x₂ := by
    rw [quantum_def, quantum_def, ← zpow_add₀ F.radix_pos.ne']
    congr 1
    ring
  rw [hQ, Int.cast_mul]
  conv_lhs => rw [← F.integralSignificand_mul_quantum h₁, ← F.integralSignificand_mul_quantum h₂]
  ring

/-- The exponent of a nonzero product is at most `max emin (e₁ + e₂ + 1)`. -/
theorem exponent_mul_le {x₁ x₂ : ℝ} (hx0 : x₁ * x₂ ≠ 0) :
    F.exponent (x₁ * x₂) ≤ max F.emin (F.exponent x₁ + F.exponent x₂ + 1) := by
  have hlt : |x₁ * x₂| < (F.radix : ℝ) ^ (F.exponent x₁ + F.exponent x₂ + 2) := by
    calc |x₁ * x₂| < (F.radix : ℝ) ^ F.precision * F.quantum x₁ *
          ((F.radix : ℝ) ^ F.precision * F.quantum x₂) := by
          rw [abs_mul]
          exact mul_lt_mul'' (F.abs_lt_radix_pow_mul_quantum x₁)
            (F.abs_lt_radix_pow_mul_quantum x₂) (abs_nonneg _) (abs_nonneg _)
      _ = (F.radix : ℝ) ^ (F.exponent x₁ + F.exponent x₂ + 2) := by
          rw [quantum_def, quantum_def, ← zpow_natCast, ← zpow_add₀ F.radix_pos.ne',
            ← zpow_add₀ F.radix_pos.ne', ← zpow_add₀ F.radix_pos.ne']
          congr 1
          ring
  have := (Int.lt_zpow_iff_log_lt F.one_lt_radix_nat (abs_pos.2 hx0)).1 hlt
  rw [exponent_def]
  exact max_le_max le_rfl (by omega)

/-- A real `x` with `|x| ≤ Ω` that is an integral multiple of `β ^ (k - p + 1)` but not a number
of the format has exponent at least `k`. -/
theorem le_exponent_of_eq_intCast_mul_radix_zpow {x : ℝ} (hx : |x| ≤ F.maxFinite)
    (hxn : x ∉ F.numbers) {M k : ℤ} (hxM : x = M * (F.radix : ℝ) ^ (k - F.precision + 1)) :
    k ≤ F.exponent x := by
  by_contra! hlt
  have hx0 : x ≠ 0 := fun h0 ↦ hxn (h0 ▸ F.zero_mem_numbers)
  -- otherwise `x = M β ^ j · quantum x` is a number at its own exponent
  obtain ⟨j, hj⟩ : ∃ j : ℕ, k = F.exponent x + j := ⟨(k - F.exponent x).toNat, by omega⟩
  have hN : x = ((M * (F.radix : ℤ) ^ j : ℤ) : ℝ) * F.quantum x := by
    rw [quantum_def]
    conv_lhs => rw [hxM, hj]
    rw [show F.exponent x + j - F.precision + 1 = j + (F.exponent x - F.precision + 1) by ring,
      zpow_add₀ F.radix_pos.ne', zpow_natCast]
    push_cast
    ring
  have hlt := F.abs_lt_radix_pow_mul_quantum x
  nth_rw 1 [hN] at hlt
  rw [abs_mul, abs_of_pos (F.quantum_pos _), mul_lt_mul_iff_left₀ (F.quantum_pos _)] at hlt
  exact hxn (F.mem_numbers_iff.2 ⟨M * (F.radix : ℤ) ^ j, F.exponent x,
    F.valid_iff.2 ⟨by exact_mod_cast hlt, F.emin_le_exponent _,
      exponent_le_emax_of_abs_le_maxFinite hx0 hx⟩, by rw [value_exponent]; exact hN.symm⟩)

namespace IsRounding

/-- **Rounding down is within a quantum.** For `|x| ≤ Ω`, rounding down gives a number `l` with
`x - l < quantum x`. -/
theorem exists_down_eq_coe_sub_lt_quantum {rd : ℝ → EReal} (hd : F.IsRounding .down rd) {x : ℝ}
    (hx : |x| ≤ F.maxFinite) : ∃ l ∈ F.numbers, rd x = l ∧ x - l < F.quantum x := by
  obtain ⟨l, hl, hlx⟩ := hd.exists_down_eq_coe (abs_le.1 hx).1
  refine ⟨l, hl, hlx.symm, ?_⟩
  by_contra! hq
  have hq0 := F.quantum_pos x
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [hd.eq_coe_of_mem F.zero_mem_numbers, EReal.coe_eq_coe_iff] at hlx
    linarith
  -- the multiple `a = ⌊x / q⌋ q` of the quantum lies in `(x - q, x]`
  set n := ⌊x / F.quantum x⌋
  have hnx : (n : ℝ) * F.quantum x ≤ x := (le_div_iff₀ hq0).1 (Int.floor_le _)
  have hxn : x < ((n : ℝ) + 1) * F.quantum x := (div_lt_iff₀ hq0).1 (Int.lt_floor_add_one _)
  have hlt := abs_lt.1 (F.abs_lt_radix_pow_mul_quantum x)
  have hn : |n| ≤ (F.radix : ℤ) ^ F.precision := by
    have hxq : x / F.quantum x < (F.radix : ℝ) ^ F.precision := (div_lt_iff₀ hq0).2 hlt.2
    refine abs_le.2 ⟨Int.le_floor.2 ?_, Int.floor_le_iff.2 ?_⟩
    · rw [le_div_iff₀ hq0]
      push_cast
      linarith
    · push_cast
      linarith
  rcases intCast_mul_quantum_mem_numbers_or_maxFinite_lt
    (exponent_le_emax_of_abs_le_maxFinite hx0 hx) hn with ha | ha
  · -- `a` is a number not above `x`, so `a ≤ l ≤ x - q < a`
    have := hd.le_down_of_mem ha hnx
    rw [← hlx, EReal.coe_le_coe_iff] at this
    linarith
  · -- `a` overflows, so `l < a < -Ω`
    have := abs_le.1 (F.abs_le_maxFinite hl)
    rcases lt_abs.1 ha with h | h <;> linarith [(abs_le.1 hx).2]

/-- **Rounding up is within a quantum.** For `|x| ≤ Ω`, rounding up gives a number `u` with
`u - x < quantum x`. -/
theorem exists_up_eq_coe_sub_lt_quantum {ru : ℝ → EReal} (hu : F.IsRounding .up ru) {x : ℝ}
    (hx : |x| ≤ F.maxFinite) : ∃ u ∈ F.numbers, ru x = u ∧ u - x < F.quantum x := by
  obtain ⟨rd, hd⟩ := F.exists_isRounding_of_mode .down
  obtain ⟨l, hl, hlx, hq⟩ := hd.exists_down_eq_coe_sub_lt_quantum (x := -x) (by rwa [abs_neg])
  refine ⟨-l, F.neg_mem_numbers_iff.2 hl, ?_, ?_⟩
  · rw [← neg_neg x, up_neg hd hu, hlx, EReal.coe_neg]
  · rw [quantum_neg] at hq
    linarith

/-- A real `y` that is the greatest number not above, or the least number not below, a nonzero
`x` with `|x| ≤ Ω` has exponent at least that of `x`. -/
theorem exponent_le_exponent_of_isGreatest_or_isLeast {x y : ℝ} (hx0 : x ≠ 0)
    (hx : |x| ≤ F.maxFinite)
    (hxy : IsGreatest {z ∈ F.numbers | z ≤ x} y ∨ IsLeast {z ∈ F.numbers | x ≤ z} y) :
    F.exponent x ≤ F.exponent y := by
  rcases (F.emin_le_exponent x).eq_or_lt with hE | hE
  · exact hE ▸ F.emin_le_exponent y
  -- above the subnormal range, `β ^ (exponent x) ≤ |x|` is a number
  have hlog : F.exponent x = Int.log F.radix |x| := by
    rw [exponent_def] at hE ⊢
    exact max_eq_right (lt_max_iff.1 hE |>.resolve_left (lt_irrefl _)).le
  have hβE : (F.radix : ℝ) ^ F.exponent x ≤ |x| :=
    hlog ▸ Int.zpow_log_le_self F.one_lt_radix_nat (abs_pos.2 hx0)
  have hmem : (F.radix : ℝ) ^ F.exponent x ∈ F.numbers :=
    value_radix_pow_precision_sub_one (F := F) _ ▸ F.value_mem_numbers (F.valid_iff.2
      ⟨abs_radix_pow_precision_sub_one_lt, F.emin_le_exponent x,
        exponent_le_emax_of_abs_le_maxFinite hx0 hx⟩)
  suffices h : (F.radix : ℝ) ^ F.exponent x ≤ |y| by
    have hy0 : 0 < |y| := (zpow_pos F.radix_pos _).trans_le h
    exact ((Int.zpow_le_iff_le_log F.one_lt_radix_nat hy0).1 h).trans (F.log_le_exponent y)
  rcases hxy with ⟨⟨-, hyx⟩, hmax⟩ | ⟨⟨-, hxy⟩, hmin⟩ <;> rcases hx0.lt_or_gt with hneg | hpos
  · rw [abs_of_neg hneg] at hβE
    rw [abs_of_neg (hyx.trans_lt hneg)]
    linarith
  · rw [abs_of_pos hpos] at hβE
    exact (hmax ⟨hmem, hβE⟩).trans (le_abs_self y)
  · rw [abs_of_neg hneg] at hβE
    have := hmin ⟨F.neg_mem_numbers_iff.2 hmem, by linarith⟩
    linarith [neg_le_abs y]
  · rw [abs_of_pos hpos] at hβE
    exact hβE.trans (hxy.trans (le_abs_self y))

variable {mode : RoundingMode} {rnd : ℝ → EReal}

/-- **Faithful rounding is within a quantum.** In every mode, the rounding of `x` with
`|x| ≤ Ω` is a number `r` with `|x - r| < quantum x` and `exponent x ≤ exponent r`. -/
theorem exists_eq_coe_abs_sub_lt_quantum (h : F.IsRounding mode rnd) {x : ℝ}
    (hx : |x| ≤ F.maxFinite) :
    ∃ r ∈ F.numbers, rnd x = r ∧ |x - r| < F.quantum x ∧ F.exponent x ≤ F.exponent r := by
  obtain rfl | hx0 := eq_or_ne x 0
  · exact ⟨0, F.zero_mem_numbers, h.eq_coe_of_mem F.zero_mem_numbers, by
      simpa using F.quantum_pos 0, le_rfl⟩
  obtain ⟨rd, hd⟩ := F.exists_isRounding_of_mode .down
  obtain ⟨ru, hu⟩ := F.exists_isRounding_of_mode .up
  obtain ⟨l, hl, hlx, hql⟩ := hd.exists_down_eq_coe_sub_lt_quantum hx
  obtain ⟨u, hu', hux, hqu⟩ := hu.exists_up_eq_coe_sub_lt_quantum hx
  have hlx' : l ≤ x := by simpa [hlx] using hd.down_le x
  have hxu' : x ≤ u := by simpa [hux] using hu.le_up x
  rcases (h.faithful hd hu x).2.2 with h' | h'
  · refine ⟨l, hl, h'.trans hlx, by rwa [abs_of_nonneg (sub_nonneg.2 hlx')], ?_⟩
    refine exponent_le_exponent_of_isGreatest_or_isLeast hx0 hx
      (.inl ⟨⟨hl, hlx'⟩, fun z ⟨hz, hzx⟩ ↦ ?_⟩)
    simpa [hlx] using hd.le_down_of_mem hz hzx
  · refine ⟨u, hu', h'.trans hux, by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxu')], ?_⟩
    refine exponent_le_exponent_of_isGreatest_or_isLeast hx0 hx
      (.inr ⟨⟨hu', hxu'⟩, fun z ⟨hz, hxz⟩ ↦ ?_⟩)
    simpa [hux] using hu.up_le_of_mem hz hxz

/-- **The error of a rounded product is a number.** In every rounding mode, if `x₁` and `x₂` are
numbers of the format with `exponent x₁ + exponent x₂ ≥ emin + p - 1` and `|x₁ x₂| ≤ Ω`, the
rounded product `r` is finite and `x₁ x₂ - r` is a number of the format. -/
theorem mul_sub_mem_numbers {x₁ x₂ : ℝ} (h : F.IsRounding mode rnd) (h₁ : x₁ ∈ F.numbers)
    (h₂ : x₂ ∈ F.numbers) (he : F.emin + (F.precision : ℤ) - 1 ≤ F.exponent x₁ + F.exponent x₂)
    (hΩ : |x₁ * x₂| ≤ F.maxFinite) :
    ∃ r : ℝ, rnd (x₁ * x₂) = r ∧ x₁ * x₂ - r ∈ F.numbers := by
  obtain ⟨r, hr, hrx, hq, hexp⟩ := h.exists_eq_coe_abs_sub_lt_quantum hΩ
  refine ⟨r, hrx, ?_⟩
  by_cases hxn : x₁ * x₂ ∈ F.numbers
  · have := h.eq_coe_of_mem hxn
    rw [hrx, EReal.coe_eq_coe_iff] at this
    rw [this, sub_self]
    exact F.zero_mem_numbers
  have hx0 : x₁ * x₂ ≠ 0 := fun h0 ↦ hxn (h0 ▸ F.zero_mem_numbers)
  have hE := exponent_le_emax_of_abs_le_maxFinite hx0 hΩ
  -- `x₁ x₂ = M β ^ (k - p + 1)` with `k = e₁ + e₂ - p + 1`, and `k ≤ exponent (x₁ x₂)`
  set k := F.exponent x₁ + F.exponent x₂ - F.precision + 1 with hk
  set M := F.integralSignificand x₁ * F.integralSignificand x₂
  have hxM : x₁ * x₂ = (M : ℝ) * (F.radix : ℝ) ^ (k - F.precision + 1) := by
    rw [mul_eq_intCast_mul_radix_zpow h₁ h₂, hk]
    congr 2
    ring
  have hkE := le_exponent_of_eq_intCast_mul_radix_zpow hΩ hxn hxM
  -- so `r` is a multiple of `quantum (x₁ x₂) = β ^ j β ^ (k - p + 1)`, and so is the error
  obtain ⟨N, hN⟩ := exists_int_mul_quantum hr hexp
  obtain ⟨j, hj⟩ : ∃ j : ℕ, F.exponent (x₁ * x₂) = k + j :=
    ⟨(F.exponent (x₁ * x₂) - k).toNat, by omega⟩
  have ht : x₁ * x₂ - r = F.value (M - N * (F.radix : ℤ) ^ j) k := by
    rw [hN, quantum_def, hj, hxM, value_def, show k + j - F.precision + 1 =
        j + (k - F.precision + 1) by ring, zpow_add₀ F.radix_pos.ne' (j : ℤ), zpow_natCast]
    push_cast
    ring
  -- and `|x₁ x₂ - r| < quantum (x₁ x₂) ≤ β ^ (k + 1)`
  have hkp : F.exponent (x₁ * x₂) ≤ k + F.precision := by
    refine (exponent_mul_le hx0).trans (max_le (by omega) ?_)
    rw [hk]
    omega
  have hK : |F.value (M - N * (F.radix : ℤ) ^ j) k| <
      (F.radix : ℝ) ^ (k - F.precision + 1 + (F.precision : ℤ)) := by
    rw [← ht]
    refine hq.trans_le ?_
    rw [quantum_def]
    exact zpow_le_zpow_right₀ F.one_le_radix (by omega)
  rw [ht]
  exact F.value_mem_numbers (F.valid_iff.2 ⟨(F.abs_value_lt_radix_zpow_iff _ _ _).1 hK,
    by omega, hkE.trans hE⟩)

end IsRounding

/-- **2MultFMA is an error-free transformation.** With rounding to nearest, if `x₁` and `x₂` are
numbers of the format with `exponent x₁ + exponent x₂ ≥ emin + p - 1` and `|x₁ x₂| ≤ Ω`, the two
outputs of 2MultFMA add up to `x₁ x₂`. -/
theorem twoMultFMA_add {rnd : ℝ → ℝ} (h : F.IsRoundToNearest rnd) {x₁ x₂ : ℝ}
    (h₁ : x₁ ∈ F.numbers) (h₂ : x₂ ∈ F.numbers)
    (he : F.emin + (F.precision : ℤ) - 1 ≤ F.exponent x₁ + F.exponent x₂)
    (hΩ : |x₁ * x₂| ≤ F.maxFinite) :
    (twoMultFMA rnd x₁ x₂).1 + (twoMultFMA rnd x₁ x₂).2 = x₁ * x₂ := by
  obtain ⟨r, hr, hmem⟩ := (F.isRounding_nearest_coe h).mul_sub_mem_numbers h₁ h₂ he hΩ
  rw [EReal.coe_eq_coe_iff] at hr
  rw [twoMultFMA_fst, twoMultFMA_snd, hr, h.eq_of_mem hmem, add_sub_cancel]

end FloatingPointFormat

end TauCeti
