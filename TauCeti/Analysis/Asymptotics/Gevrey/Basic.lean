/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Gevrey series

A formal power series `∑ aₙ xⁿ` with coefficients in a normed space is *Gevrey of order `s`* when
`‖aₙ‖ ≤ C Aⁿ (n!)^s` for all `n`, for some constants `C` and `A`. Order `0` is a geometric bound
on the coefficients, that is, convergence with a positive radius; order `1` is the growth of the
divergent series that arise at an irregular singular point of rank one, and order `1 / k` is the
growth at level `k`. The order `s` may be any real number: a series of negative order is entire
of finite order.

Gevrey series of a fixed order are stable under sums, under the Cauchy product and under formal
differentiation, for every real order.

## Main definitions

* `TauCeti.IsGevrey s a`: the coefficient sequence `a` is Gevrey of order `s`.

## Main results

* `TauCeti.isGevrey_zero_iff`: order `0` is a geometric bound `‖aₙ‖ ≤ C Aⁿ`.
* `TauCeti.IsGevrey.exists_nonneg_one_le`: the constants can be taken with `0 ≤ C` and `1 ≤ A`.
* `TauCeti.IsGevrey.mono`: a Gevrey series of order `s` is Gevrey of every larger order.
* `TauCeti.IsGevrey.add`, `TauCeti.IsGevrey.neg`, `TauCeti.IsGevrey.sub`: sums and differences.
* `TauCeti.IsGevrey.smul`: the termwise product of sequences of orders `s` and `t` has order
  `s + t`.
* `TauCeti.IsGevrey.succ`, `TauCeti.IsGevrey.succ_nsmul_succ`: the shifted series `a (n + 1)` and
  the formal derivative `(n + 1) • a (n + 1)`.
* `TauCeti.IsGevrey.sum_range_mul`: the Cauchy product in a seminormed ring, with or without
  a unit.
* `TauCeti.isGevrey_mul_deriv`: the Cauchy product and the derivative of complex series.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II. Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016, Definition 1.2.1, p. 14, and
  Proposition 1.2.4, pp. 14–16.
-/

public section

open scoped Nat
open Finset

namespace TauCeti

/-- A real number between `1` and `2 ^ n`, raised to a real power `t`, is at most
`(2 ^ |t|) ^ n`. -/
private theorem rpow_le_two_rpow_abs_pow {c : ℝ} {n : ℕ} (h₁ : 1 ≤ c) (h₂ : c ≤ 2 ^ n) (t : ℝ) :
    c ^ t ≤ ((2 : ℝ) ^ |t|) ^ n := by
  calc c ^ t ≤ c ^ |t| := Real.rpow_le_rpow_of_exponent_le h₁ (le_abs_self t)
    _ ≤ ((2 : ℝ) ^ n) ^ |t| := Real.rpow_le_rpow (by linarith) h₂ (abs_nonneg t)
    _ = ((2 : ℝ) ^ |t|) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm,
        Real.rpow_mul zero_le_two, Real.rpow_natCast]

/-- The product of the powers `s` of `i !` and `(n - i)!` is at most `(2 ^ |s|) ^ n` times the
power `s` of `n !`: the two factorials differ from `n !` by a binomial coefficient, which lies
between `1` and `2 ^ n`. -/
private theorem factorial_rpow_mul_factorial_rpow_le {i n : ℕ} (hi : i ≤ n) (s : ℝ) :
    (i ! : ℝ) ^ s * ((n - i)! : ℝ) ^ s ≤ ((2 : ℝ) ^ |s|) ^ n * (n ! : ℝ) ^ s := by
  have hc₁ : (1 : ℝ) ≤ n.choose i := by exact_mod_cast Nat.choose_pos hi
  have hc₂ : (n.choose i : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n i
  have hn : (n ! : ℝ) = n.choose i * (i ! * (n - i)!) := by
    rw [← mul_assoc]
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi).symm
  have h := rpow_le_two_rpow_abs_pow hc₁ hc₂ (-s)
  rw [abs_neg, Real.rpow_neg (by positivity)] at h
  rw [hn, Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity)
    (by positivity), ← mul_assoc]
  refine le_mul_of_one_le_left (by positivity) ?_
  have hpos : (0 : ℝ) < (n.choose i : ℝ) ^ s := by positivity
  calc (1 : ℝ) = ((n.choose i : ℝ) ^ s)⁻¹ * (n.choose i : ℝ) ^ s := (inv_mul_cancel₀ hpos.ne').symm
    _ ≤ ((2 : ℝ) ^ |s|) ^ n * (n.choose i : ℝ) ^ s := by gcongr

section Norm

variable {E : Type*} [Norm E] {s t : ℝ} {a : ℕ → E}

/-- The series `∑ aₙ xⁿ` is Gevrey of order `s`: `‖aₙ‖ ≤ C Aⁿ (n!)^s` for all `n`, for some real
constants `C` and `A`. -/
def IsGevrey (s : ℝ) (a : ℕ → E) : Prop :=
  ∃ C A : ℝ, ∀ n : ℕ, ‖a n‖ ≤ C * A ^ n * (n ! : ℝ) ^ s

theorem isGevrey_iff : IsGevrey s a ↔ ∃ C A : ℝ, ∀ n : ℕ, ‖a n‖ ≤ C * A ^ n * (n ! : ℝ) ^ s :=
  Iff.rfl

/-- A series is Gevrey of order `0` exactly when its coefficients have a geometric bound. -/
theorem isGevrey_zero_iff : IsGevrey 0 a ↔ ∃ C A : ℝ, ∀ n : ℕ, ‖a n‖ ≤ C * A ^ n := by
  simp only [isGevrey_iff, Real.rpow_zero, mul_one]

/-- A series whose coefficients are bounded in norm by those of a Gevrey series of order `s` is
Gevrey of order `s`. -/
theorem IsGevrey.of_norm_le {F : Type*} [Norm F] {c : ℕ → F} (ha : IsGevrey s a)
    (h : ∀ n, ‖c n‖ ≤ ‖a n‖) : IsGevrey s c := by
  obtain ⟨C, A, ha⟩ := ha
  exact ⟨C, A, fun n ↦ (h n).trans (ha n)⟩

/-- The constants in a Gevrey bound can be taken with `0 ≤ C` and `1 ≤ A`. -/
theorem IsGevrey.exists_nonneg_one_le (h : IsGevrey s a) :
    ∃ C A : ℝ, 0 ≤ C ∧ 1 ≤ A ∧ ∀ n : ℕ, ‖a n‖ ≤ C * A ^ n * (n ! : ℝ) ^ s := by
  obtain ⟨C, A, h⟩ := h
  refine ⟨|C|, max |A| 1, abs_nonneg C, le_max_right _ _, fun n ↦ (h n).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  calc C * A ^ n ≤ |C * A ^ n| := le_abs_self _
    _ = |C| * |A| ^ n := by rw [abs_mul, abs_pow]
    _ ≤ |C| * max |A| 1 ^ n := by gcongr; exact le_max_left _ _

/-- A Gevrey series of order `s` is Gevrey of every larger order. -/
theorem IsGevrey.mono (h : IsGevrey s a) (hst : s ≤ t) : IsGevrey t a := by
  obtain ⟨C, A, hC, hA, h⟩ := h.exists_nonneg_one_le
  refine ⟨C, A, fun n ↦ (h n).trans ?_⟩
  have hn : (1 : ℝ) ≤ n ! := by exact_mod_cast n.factorial_pos
  have := Real.rpow_le_rpow_of_exponent_le hn hst
  gcongr

/-- The shift `a (n + 1)` of a Gevrey series of order `s` is Gevrey of order `s`. -/
theorem IsGevrey.succ (h : IsGevrey s a) : IsGevrey s (fun n ↦ a (n + 1)) := by
  obtain ⟨C, A, hC, hA, h⟩ := h.exists_nonneg_one_le
  refine ⟨C * A, A * 2 ^ |s|, fun n ↦ (h (n + 1)).trans ?_⟩
  have hn : ((n + 1 : ℕ) : ℝ) ^ s ≤ ((2 : ℝ) ^ |s|) ^ n :=
    rpow_le_two_rpow_abs_pow (by exact_mod_cast Nat.succ_pos n)
      (by exact_mod_cast n.lt_two_pow_self) s
  rw [Nat.factorial_succ, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), pow_succ,
    mul_pow]
  calc C * (A ^ n * A) * (((n + 1 : ℕ) : ℝ) ^ s * (n ! : ℝ) ^ s)
      = C * A * A ^ n * (n ! : ℝ) ^ s * ((n + 1 : ℕ) : ℝ) ^ s := by ring
    _ ≤ C * A * A ^ n * (n ! : ℝ) ^ s * ((2 : ℝ) ^ |s|) ^ n := by gcongr
    _ = C * A * (A ^ n * ((2 : ℝ) ^ |s|) ^ n) * (n ! : ℝ) ^ s := by ring

end Norm

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] {s t : ℝ} {a b : ℕ → E}

theorem IsGevrey.neg (h : IsGevrey s a) : IsGevrey s (fun n ↦ -a n) :=
  h.of_norm_le fun n ↦ (norm_neg (a n)).le

/-- The sum of two Gevrey series of order `s` is Gevrey of order `s`. -/
theorem IsGevrey.add (ha : IsGevrey s a) (hb : IsGevrey s b) :
    IsGevrey s (fun n ↦ a n + b n) := by
  obtain ⟨C, A, hC, hA, ha⟩ := ha.exists_nonneg_one_le
  obtain ⟨C', A', hC', hA', hb⟩ := hb.exists_nonneg_one_le
  refine ⟨C + C', A * A', fun n ↦ (norm_add_le _ _).trans ((add_le_add (ha n) (hb n)).trans ?_)⟩
  have h₁ : A ^ n ≤ (A * A') ^ n :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hA') n
  have h₂ : A' ^ n ≤ (A * A') ^ n :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hA) n
  rw [add_mul, add_mul]
  gcongr

theorem IsGevrey.sub (ha : IsGevrey s a) (hb : IsGevrey s b) :
    IsGevrey s (fun n ↦ a n - b n) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

/-- The formal derivative `(n + 1) • a (n + 1)` of a Gevrey series of order `s` is Gevrey of
order `s`. -/
theorem IsGevrey.succ_nsmul_succ (h : IsGevrey s a) :
    IsGevrey s (fun n ↦ (n + 1) • a (n + 1)) := by
  obtain ⟨C, A, h⟩ := h.succ
  refine ⟨C, 2 * A, fun n ↦ (norm_nsmul_le.trans (mul_le_mul
    (show ((n + 1 : ℕ) : ℝ) ≤ 2 ^ n by exact_mod_cast n.lt_two_pow_self) (h n) (norm_nonneg _)
    (by positivity))).trans_eq ?_⟩
  rw [mul_pow]
  ring

/-- The termwise scalar product of a sequence of scalars that is Gevrey of order `s` and a
sequence of vectors that is Gevrey of order `t` is Gevrey of order `s + t`. -/
theorem IsGevrey.smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {c : ℕ → 𝕜} (hc : IsGevrey s c) (ha : IsGevrey t a) :
    IsGevrey (s + t) (fun n ↦ c n • a n) := by
  obtain ⟨C, A, hC, hA, hc⟩ := hc.exists_nonneg_one_le
  obtain ⟨C', A', ha⟩ := ha
  refine ⟨C * C', A * A', fun n ↦ (norm_smul_le _ _).trans ((mul_le_mul (hc n) (ha n)
    (norm_nonneg _) (by positivity)).trans_eq ?_)⟩
  rw [Real.rpow_add (by positivity), mul_pow]
  ring

end Seminormed

section Ring

variable {R : Type*} [NonUnitalSeminormedRing R] {s : ℝ} {a b : ℕ → R}

/-- The Cauchy product of two Gevrey series of order `s` is Gevrey of order `s`, for every real
`s`. -/
theorem IsGevrey.sum_range_mul (ha : IsGevrey s a) (hb : IsGevrey s b) :
    IsGevrey s (fun n ↦ ∑ i ∈ range (n + 1), a i * b (n - i)) := by
  obtain ⟨C, A, hC, hA, ha⟩ := ha.exists_nonneg_one_le
  obtain ⟨C', A', hC', hA', hb⟩ := hb.exists_nonneg_one_le
  refine ⟨C * C', 2 * (A * A' * 2 ^ |s|), fun n ↦ ?_⟩
  -- Each of the `n + 1 ≤ 2 ^ n` terms has the same bound.
  have hterm (i : ℕ) (hi : i ∈ range (n + 1)) :
      ‖a i * b (n - i)‖ ≤ C * C' * (A * A' * 2 ^ |s|) ^ n * (n ! : ℝ) ^ s := by
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have h₁ : A ^ i ≤ A ^ n := pow_le_pow_right₀ hA hi'
    have h₂ : A' ^ (n - i) ≤ A' ^ n := pow_le_pow_right₀ hA' (Nat.sub_le n i)
    calc ‖a i * b (n - i)‖ ≤ ‖a i‖ * ‖b (n - i)‖ := norm_mul_le _ _
      _ ≤ C * A ^ i * (i ! : ℝ) ^ s * (C' * A' ^ (n - i) * ((n - i)! : ℝ) ^ s) :=
        mul_le_mul (ha i) (hb _) (norm_nonneg _) (by positivity)
      _ = C * C' * (A ^ i * A' ^ (n - i)) * ((i ! : ℝ) ^ s * ((n - i)! : ℝ) ^ s) := by ring
      _ ≤ C * C' * (A ^ n * A' ^ n) * (((2 : ℝ) ^ |s|) ^ n * (n ! : ℝ) ^ s) := by
        have := factorial_rpow_mul_factorial_rpow_le hi' s
        gcongr
      _ = C * C' * (A * A' * 2 ^ |s|) ^ n * (n ! : ℝ) ^ s := by rw [mul_pow, mul_pow]; ring
  calc ‖∑ i ∈ range (n + 1), a i * b (n - i)‖
      ≤ ∑ i ∈ range (n + 1), ‖a i * b (n - i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range (n + 1), C * C' * (A * A' * 2 ^ |s|) ^ n * (n ! : ℝ) ^ s := sum_le_sum hterm
    _ = ((n + 1 : ℕ) : ℝ) * (C * C' * (A * A' * 2 ^ |s|) ^ n * (n ! : ℝ) ^ s) := by
      rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ 2 ^ n * (C * C' * (A * A' * 2 ^ |s|) ^ n * (n ! : ℝ) ^ s) := by
      have : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self
      gcongr
    _ = C * C' * (2 * (A * A' * 2 ^ |s|)) ^ n * (n ! : ℝ) ^ s := by rw [mul_pow 2]; ring

end Ring

/-- **Products and derivatives of Gevrey series.** For every real `s`, the Cauchy product of two
complex Gevrey series of order `s` and the formal derivative `(n + 1) a (n + 1)` of a complex
Gevrey series of order `s` are Gevrey of order `s`. -/
theorem isGevrey_mul_deriv {s : ℝ} {a b : ℕ → ℂ} (ha : IsGevrey s a) (hb : IsGevrey s b) :
    IsGevrey s (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i * b (n - i)) ∧
      IsGevrey s (fun n ↦ ((n : ℂ) + 1) * a (n + 1)) := by
  refine ⟨ha.sum_range_mul hb, ?_⟩
  simpa only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using ha.succ_nsmul_succ

end TauCeti
