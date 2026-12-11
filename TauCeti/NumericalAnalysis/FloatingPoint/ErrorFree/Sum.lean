/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.Basic
import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.Nearest

/-!
# The error of a rounded sum and Fast2Sum

Let `rnd` be a round-to-nearest function of a format `F` of radix `β`, with an arbitrary tie
rule. For numbers `a, b` of the format, the rounding error `a + b - rnd (a + b)` of their sum is
again a number of the format. Hence the error can be computed exactly in floating-point
arithmetic, and Dekker's **Fast2Sum** algorithm

`s = rnd (a + b)`, `z = rnd (s - a)`, `t = rnd (b - z)`

returns `s + t = a + b` when `β ≤ 3` and the exponent of `b` is at most that of `a` (for
instance when `|b| ≤ |a|`): then `s - a` is a number, so `z = s - a`, and `t` is the rounding of
the number `a + b - s`.

Because a round-to-nearest function of `F` saturates at `±Ω` instead of overflowing, neither
result needs a hypothesis excluding overflow.

## Main definitions

* `TauCeti.fastTwoSum`: the Fast2Sum algorithm for any map `rnd : ℝ → ℝ`.

## Main results

* `TauCeti.FloatingPointFormat.IsRoundToNearest.add_sub_mem_numbers`: the error of a rounded sum
  is a number.
* `TauCeti.FloatingPointFormat.IsRoundToNearest.sub_mem_numbers_of_exponent_le`: for `β ≤ 3`
  and `b = 0` or `exponent b ≤ exponent a`, `rnd (a + b) - a` is a number.
* `TauCeti.FloatingPointFormat.fastTwoSum_add`: **Fast2Sum is exact**.

## References

* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., Birkhäuser, 2018,
  §4.3, p. 103, and Theorem 4.3 with Algorithm 4.3, pp. 104–107.
* S. M. Rump, Verification methods: rigorous results using floating-point arithmetic,
  *Acta Numerica* 19 (2010), 287–449, (3.1), p. 304, and Algorithm 3.3 with Theorem 3.4,
  p. 305.

The case analysis on the exponent of the rounded sum is adapted from `add_sub_round_mem_numbers`,
`minimal_exponent_round_add_le`, `fastTwoSum_sub_mem` and `fastTwoSum_add` of B. Braams,
`lean-NASC`, file `NASC/FloatingPoint/ErrorFree.lean` (<https://github.com/bjbraams/lean-NASC>).
-/

public section

namespace TauCeti

/-- **Fast2Sum**: `s = rnd (a + b)` and `t = rnd (b - rnd (s - a))`. -/
def fastTwoSum (rnd : ℝ → ℝ) (a b : ℝ) : ℝ × ℝ :=
  let s := rnd (a + b)
  (s, rnd (b - rnd (s - a)))

/-- Unfolding lemma for `fastTwoSum`. -/
theorem fastTwoSum_def (rnd : ℝ → ℝ) (a b : ℝ) :
    fastTwoSum rnd a b = (rnd (a + b), rnd (b - rnd (rnd (a + b) - a))) :=
  (rfl)

/-- The first output of Fast2Sum is the rounded sum. -/
@[simp] theorem fastTwoSum_fst (rnd : ℝ → ℝ) (a b : ℝ) : (fastTwoSum rnd a b).1 = rnd (a + b) :=
  (rfl)

/-- The second output of Fast2Sum is the rounded correction term. -/
@[simp] theorem fastTwoSum_snd (rnd : ℝ → ℝ) (a b : ℝ) :
    (fastTwoSum rnd a b).2 = rnd (b - rnd (rnd (a + b) - a)) :=
  (rfl)

namespace FloatingPointFormat

variable {F : FloatingPointFormat}

namespace IsRoundToNearest

variable {rnd : ℝ → ℝ} {a b : ℝ}

/-- The rounding error of `a + b` is at most `|b|` when `a` is a number, a candidate value. -/
private theorem abs_apply_add_sub_le (h : F.IsRoundToNearest rnd) (ha : a ∈ F.numbers) :
    |rnd (a + b) - (a + b)| ≤ |b| := by
  simpa only [sub_add_cancel_left, abs_neg] using h.abs_sub_le (a + b) ha

/-- The triangle inequality `|rnd (a + b) - a| ≤ |rnd (a + b) - (a + b)| + |b|`. -/
private theorem abs_apply_add_sub_left_le (rnd : ℝ → ℝ) (a b : ℝ) :
    |rnd (a + b) - a| ≤ |rnd (a + b) - (a + b)| + |b| := by
  simpa only [add_sub_cancel_left] using _root_.abs_sub_le (rnd (a + b)) (a + b) a

/-- If the exponent of `rnd (a + b)` is at most those of the numbers `a` and `b`, then `a + b` is
a multiple of the quantum of `rnd (a + b)`, so `rnd (a + b) = a + b` unless `a + b` overflows
the top binade. -/
private theorem apply_add_eq_of_exponent_le (h : F.IsRoundToNearest rnd) (ha : a ∈ F.numbers)
    (hb : b ∈ F.numbers) (hsa : F.exponent (rnd (a + b)) ≤ F.exponent a)
    (hsb : F.exponent (rnd (a + b)) ≤ F.exponent b)
    (hP : F.exponent (rnd (a + b)) < F.emax ∨
      |a + b| < (F.radix : ℝ) ^ F.precision * F.quantum (rnd (a + b))) :
    rnd (a + b) = a + b := by
  obtain ⟨Na, hNa⟩ := exists_int_mul_quantum (x := rnd (a + b)) ha hsa
  obtain ⟨Nb, hNb⟩ := exists_int_mul_quantum (x := rnd (a + b)) hb hsb
  exact h.eq_of_eq_intCast_mul_quantum (K := Na + Nb) (by rw [Int.cast_add, add_mul, ← hNa, ← hNb])
    hP

/-- **The error of a rounded-to-nearest sum is a number.** For numbers `a, b` of the format,
`a + b - rnd (a + b)` is a number of the format. -/
theorem add_sub_mem_numbers (h : F.IsRoundToNearest rnd) (ha : a ∈ F.numbers)
    (hb : b ∈ F.numbers) : a + b - rnd (a + b) ∈ F.numbers := by
  wlog hba : |b| ≤ |a| generalizing a b
  · simpa only [add_comm] using this hb ha (le_of_not_ge hba)
  obtain rfl | hb0 := eq_or_ne b 0
  · rw [add_zero, h.eq_of_mem ha, sub_self]
    exact F.zero_mem_numbers
  have heb := exponent_mono (F := F) hb0 hba
  have hbE := F.exponent_le_emax hb hb0
  have hbM := F.integralSignificand_mul_quantum hb
  rcases le_or_gt (F.exponent b) (F.exponent (rnd (a + b))) with hbs | hsb
  · -- `a`, `b` and `rnd (a + b)` are multiples of `quantum b`, and the error is at most `|b|`
    obtain ⟨Na, hNa⟩ := exists_int_mul_quantum (x := b) ha heb
    obtain ⟨Ns, hNs⟩ := exists_int_mul_quantum (x := b) (h.mem_numbers (a + b)) hbs
    refine mem_numbers_of_eq_intCast_mul_quantum_of_abs_le hb
      (N := Na + F.integralSignificand b - Ns) ?_ ?_
    · rw [Int.cast_sub, Int.cast_add, sub_mul, add_mul, ← hNa, ← hNs, hbM]
    · rw [abs_sub_comm]
      exact abs_apply_add_sub_le h ha
  -- otherwise `a + b` is a multiple of the quantum of `rnd (a + b)`, hence a number
  rw [apply_add_eq_of_exponent_le h ha hb (hsb.le.trans heb) hsb.le (Or.inl (hsb.trans_le hbE)),
    sub_self]
  exact F.zero_mem_numbers

/-- Fast2Sum, the case `exponent (rnd (a + b)) ≤ exponent b ≤ exponent a`: then `a + b` is a
multiple of the quantum of `rnd (a + b)`, so `rnd (a + b) = a + b` unless `a + b` overflows the
top binade, where `rnd (a + b)` and `a` have the same sign and the top exponent. -/
private theorem sub_mem_numbers_of_exponent_le_exponent (h : F.IsRoundToNearest rnd)
    (ha : a ∈ F.numbers) (hb : b ∈ F.numbers) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hs0 : rnd (a + b) ≠ 0) (heb : F.exponent b ≤ F.exponent a)
    (hsb : F.exponent (rnd (a + b)) ≤ F.exponent b) : rnd (a + b) - a ∈ F.numbers := by
  have hsmem := h.mem_numbers (a + b)
  have hsE := F.exponent_le_emax hsmem hs0
  by_cases hP : F.exponent (rnd (a + b)) < F.emax ∨
      |a + b| < (F.radix : ℝ) ^ F.precision * F.quantum (rnd (a + b))
  · rw [apply_add_eq_of_exponent_le h ha hb (hsb.trans heb) hsb hP, add_sub_cancel_left]
    exact hb
  -- overflow: all three exponents are `emax`
  rw [not_or, not_lt, not_lt] at hP
  have haE := F.exponent_le_emax ha ha0
  have hbE := F.exponent_le_emax hb hb0
  have hqa : F.quantum a = F.quantum (rnd (a + b)) := by
    rw [quantum_def, quantum_def, show F.exponent a = F.exponent (rnd (a + b)) by omega]
  have hqb : F.quantum b = F.quantum (rnd (a + b)) := by
    rw [quantum_def, quantum_def, show F.exponent b = F.exponent (rnd (a + b)) by omega]
  have hA := hqa ▸ F.abs_lt_radix_pow_mul_quantum a
  have hB := hqb ▸ F.abs_lt_radix_pow_mul_quantum b
  have hS := F.abs_lt_radix_pow_mul_quantum (rnd (a + b))
  obtain ⟨Na, hNa⟩ := exists_int_mul_quantum (x := rnd (a + b)) ha (hsb.trans heb)
  rw [← neg_sub, F.neg_mem_numbers_iff]
  refine mem_numbers_of_eq_intCast_mul_quantum hsE (F.sub_eq_intCast_mul_quantum hsmem hNa) ?_
  have h0 := h.eq_of_mem F.zero_mem_numbers
  rw [abs_lt] at hA hB hS ⊢
  rcases le_total 0 (a + b) with hx0 | hx0
  · have := h0 ▸ h.monotone hx0
    rw [abs_of_nonneg hx0] at hP
    constructor <;> linarith
  · have := h0 ▸ h.monotone hx0
    rw [abs_of_nonpos hx0] at hP
    constructor <;> linarith

/-- Fast2Sum, the case `exponent a < exponent (rnd (a + b))`: then `|a + b|` is at most the
number `V = (β ^ p - 1) β quantum a`, so `a + b` does not overflow and `rnd (a + b)` lies in the
binade `β ^ (exponent a + 1)`. -/
private theorem exponent_apply_add_eq (h : F.IsRoundToNearest rnd)
    (ha : a ∈ F.numbers) (hb : b ∈ F.numbers) (hs0 : rnd (a + b) ≠ 0)
    (heb : F.exponent b ≤ F.exponent a) (has : F.exponent a < F.exponent (rnd (a + b))) :
    F.exponent (rnd (a + b)) = F.exponent a + 1 ∧ |a + b| ≤ F.maxFinite ∧
      |b| ≤ ((F.radix : ℝ) ^ F.precision - 1) * F.quantum a := by
  have hsE := F.exponent_le_emax (h.mem_numbers (a + b)) hs0
  have hq := F.quantum_pos a
  have hB1 : (1 : ℝ) ≤ (F.radix : ℝ) ^ F.precision := one_le_pow₀ F.one_le_radix
  have hβ2 : (2 : ℝ) ≤ F.radix := by exact_mod_cast F.two_le_radix
  -- `V = (β ^ p - 1) β quantum a` is a number bounding `|a + b|`, hence `|rnd (a + b)|`
  have hV : ((F.radix : ℝ) ^ F.precision - 1) * ((F.radix : ℝ) * F.quantum a) ∈ F.numbers := by
    have hv := F.value_mem_numbers (M := (F.radix : ℤ) ^ F.precision - 1) (e := F.exponent a + 1)
      (F.valid_iff.2 ⟨by rw [abs_of_nonneg (by linarith [F.one_lt_significand_bound])]; omega,
        by linarith [F.emin_le_exponent a], by omega⟩)
    rwa [value_def, show F.exponent a + 1 - F.precision + 1 = F.exponent a - F.precision + 1 + 1
      by ring, zpow_add_one₀ F.radix_pos.ne', ← quantum_def, mul_comm (F.quantum a),
      Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one] at hv
  set V := ((F.radix : ℝ) ^ F.precision - 1) * ((F.radix : ℝ) * F.quantum a) with hVdef
  have hqb : F.quantum b ≤ F.quantum a := by
    rw [quantum_def, quantum_def]
    exact zpow_le_zpow_right₀ F.one_le_radix (by omega)
  have hbq : |b| ≤ ((F.radix : ℝ) ^ F.precision - 1) * F.quantum a :=
    (F.abs_le_radix_pow_sub_one_mul_quantum hb).trans
      (mul_le_mul_of_nonneg_left hqb (by linarith))
  have hx : |a + b| ≤ V := by
    have hc : 0 ≤ ((F.radix : ℝ) ^ F.precision - 1) * F.quantum a :=
      mul_nonneg (by linarith) hq.le
    calc |a + b| ≤ |a| + |b| := abs_add_le a b
      _ ≤ 2 * (((F.radix : ℝ) ^ F.precision - 1) * F.quantum a) := by
          linarith [F.abs_le_radix_pow_sub_one_mul_quantum ha]
      _ ≤ F.radix * (((F.radix : ℝ) ^ F.precision - 1) * F.quantum a) :=
          mul_le_mul_of_nonneg_right hβ2 hc
      _ = V := by rw [hVdef]; ring
  have hs : |rnd (a + b)| ≤ V := by
    rw [abs_le] at hx ⊢
    exact ⟨h.eq_of_mem (F.neg_mem_numbers_iff.2 hV) ▸ h.monotone hx.1,
      h.eq_of_mem hV ▸ h.monotone hx.2⟩
  -- so `rnd (a + b)` lies in the binade `β ^ (exponent a + 1)`
  have hVlt : V < (F.radix : ℝ) ^ (F.exponent a + 1 + 1) := by
    rw [zpow_add_one₀ F.radix_pos.ne', ← radix_pow_mul_quantum, hVdef]
    nlinarith [mul_pos F.radix_pos hq]
  have hsE' : F.exponent (rnd (a + b)) = F.exponent a + 1 := by
    refine le_antisymm ?_ (by omega)
    rw [exponent_def]
    refine max_le (by linarith [F.emin_le_exponent a]) ?_
    have := (Int.lt_zpow_iff_log_lt F.one_lt_radix_nat (abs_pos.2 hs0)).1 (hs.trans_lt hVlt)
    omega
  exact ⟨hsE', hx.trans ((le_abs_self V).trans (F.abs_le_maxFinite hV)), hbq⟩

/-- Fast2Sum, the case `exponent a < exponent (rnd (a + b))`: then `rnd (a + b)` is within half
its quantum `β quantum a` of `a + b`, and for `β ≤ 3` the difference `rnd (a + b) - a` is a
multiple of `quantum a` with at most `p + 1` digits. -/
private theorem sub_mem_numbers_of_exponent_lt (h : F.IsRoundToNearest rnd) (hβ : F.radix ≤ 3)
    (ha : a ∈ F.numbers) (hb : b ∈ F.numbers) (hs0 : rnd (a + b) ≠ 0)
    (heb : F.exponent b ≤ F.exponent a) (has : F.exponent a < F.exponent (rnd (a + b))) :
    rnd (a + b) - a ∈ F.numbers := by
  have hsmem := h.mem_numbers (a + b)
  have hsE := F.exponent_le_emax hsmem hs0
  have hq := F.quantum_pos a
  obtain ⟨hsE', hxΩ, hbq⟩ := exponent_apply_add_eq h ha hb hs0 heb has
  have hqs : F.quantum (rnd (a + b)) = F.radix * F.quantum a := by
    rw [quantum_def, quantum_def, hsE', show F.exponent a + 1 - F.precision + 1 =
      F.exponent a - F.precision + 1 + 1 by ring, zpow_add_one₀ F.radix_pos.ne', mul_comm]
  have hhalf := h.abs_sub_le_quantum_div_two hxΩ
  -- `rnd (a + b) - a = N quantum a` with `|N| < β ^ p + 1`
  obtain ⟨Ns, hNs⟩ := exists_int_mul_quantum (x := a) hsmem has.le
  have hN := F.sub_eq_intCast_mul_quantum ha hNs
  refine mem_numbers_of_eq_intCast_mul_quantum_of_abs_le_radix_pow (by omega) hN ?_
  have hβ3 : (F.radix : ℝ) ≤ 3 := by exact_mod_cast hβ
  rw [hqs] at hhalf
  have hlt : |((Ns - F.integralSignificand a : ℤ) : ℝ)| < (F.radix : ℝ) ^ F.precision + 1 := by
    refine lt_of_mul_lt_mul_right ?_ hq.le
    rw [← abs_of_pos hq, ← abs_mul, ← hN, abs_of_pos hq]
    calc |rnd (a + b) - a| ≤ |rnd (a + b) - (a + b)| + |b| := abs_apply_add_sub_left_le rnd a b
      _ ≤ F.radix * F.quantum a / 2 + ((F.radix : ℝ) ^ F.precision - 1) * F.quantum a :=
          add_le_add hhalf hbq
      _ < 2 * F.quantum a + ((F.radix : ℝ) ^ F.precision - 1) * F.quantum a := by
          -- the only use of `β ≤ 3`: `β quantum a / 2 < 2 quantum a`
          linarith [mul_le_mul_of_nonneg_right hβ3 hq.le]
      _ = ((F.radix : ℝ) ^ F.precision + 1) * F.quantum a := by ring
  rw [← Int.cast_abs] at hlt
  exact Int.lt_add_one_iff.1 (by exact_mod_cast hlt)

/-- Under the hypotheses of Fast2Sum, `rnd (a + b) - a` is a number of the format: for `β ≤ 3`
and numbers `a, b` with `b = 0` or `exponent b ≤ exponent a`. -/
theorem sub_mem_numbers_of_exponent_le (h : F.IsRoundToNearest rnd) (hβ : F.radix ≤ 3)
    (ha : a ∈ F.numbers) (hb : b ∈ F.numbers) (he : b = 0 ∨ F.exponent b ≤ F.exponent a) :
    rnd (a + b) - a ∈ F.numbers := by
  obtain rfl | hb0 := eq_or_ne b 0
  · rw [add_zero, h.eq_of_mem ha, sub_self]
    exact F.zero_mem_numbers
  have heb : F.exponent b ≤ F.exponent a := he.resolve_left hb0
  obtain rfl | ha0 := eq_or_ne a 0
  · rw [zero_add, h.eq_of_mem hb, sub_zero]
    exact hb
  obtain hs0 | hs0 := eq_or_ne (rnd (a + b)) 0
  · rw [hs0, zero_sub]
    exact F.neg_mem_numbers_iff.2 ha
  rcases le_or_gt (F.exponent (rnd (a + b))) (F.exponent b) with hsb | hbs
  · exact sub_mem_numbers_of_exponent_le_exponent h ha hb ha0 hb0 hs0 heb hsb
  rcases le_or_gt (F.exponent (rnd (a + b))) (F.exponent a) with hsa | has
  swap
  · exact sub_mem_numbers_of_exponent_lt h hβ ha hb hs0 heb has
  -- `exponent b < exponent (rnd (a + b)) ≤ exponent a`: `|rnd (a + b) - a| ≤ 2 |b|` is below
  -- `β ^ p` times the quantum of `rnd (a + b)`
  have hsmem := h.mem_numbers (a + b)
  obtain ⟨Na, hNa⟩ := exists_int_mul_quantum (x := rnd (a + b)) ha hsa
  rw [← neg_sub, F.neg_mem_numbers_iff]
  refine mem_numbers_of_eq_intCast_mul_quantum (F.exponent_le_emax hsmem hs0)
    (F.sub_eq_intCast_mul_quantum hsmem hNa) ?_
  rw [abs_sub_comm]
  have hqs : F.radix * F.quantum b ≤ F.quantum (rnd (a + b)) := by
    rw [quantum_def, quantum_def, mul_comm, ← zpow_add_one₀ F.radix_pos.ne']
    exact zpow_le_zpow_right₀ F.one_le_radix (by omega)
  have hbx := abs_apply_add_sub_le h ha (b := b)
  have hsa' := abs_apply_add_sub_left_le rnd a b
  have hB := F.abs_lt_radix_pow_mul_quantum b
  have hP := pow_pos F.radix_pos F.precision
  have h2 : 2 * ((F.radix : ℝ) ^ F.precision * F.quantum b) ≤
      (F.radix : ℝ) ^ F.precision * (F.radix * F.quantum b) :=
    calc 2 * ((F.radix : ℝ) ^ F.precision * F.quantum b)
        ≤ F.radix * ((F.radix : ℝ) ^ F.precision * F.quantum b) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast F.two_le_radix)
            (mul_pos hP (F.quantum_pos b)).le
      _ = (F.radix : ℝ) ^ F.precision * (F.radix * F.quantum b) := by ring
  linarith [mul_le_mul_of_nonneg_left hqs hP.le]

end IsRoundToNearest

variable (F)

/-- **Fast2Sum is exact.** For a round-to-nearest function of a format of radix `β ≤ 3` and
numbers `a, b` with `b = 0` or `exponent b ≤ exponent a` (for instance `|b| ≤ |a|`), the two
outputs of Fast2Sum add up to `a + b`. -/
theorem fastTwoSum_add {rnd : ℝ → ℝ} (h : F.IsRoundToNearest rnd) (hβ : F.radix ≤ 3)
    {a b : ℝ} (ha : a ∈ F.numbers) (hb : b ∈ F.numbers)
    (he : b = 0 ∨ F.exponent b ≤ F.exponent a) :
    (fastTwoSum rnd a b).1 + (fastTwoSum rnd a b).2 = a + b := by
  rw [fastTwoSum_def, h.eq_of_mem (h.sub_mem_numbers_of_exponent_le hβ ha hb he),
    show b - (rnd (a + b) - a) = a + b - rnd (a + b) by ring,
    h.eq_of_mem (h.add_sub_mem_numbers ha hb)]
  ring

end FloatingPointFormat

end TauCeti
