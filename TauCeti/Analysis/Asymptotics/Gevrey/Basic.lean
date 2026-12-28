/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Div
public import TauCeti.Analysis.SpecialFunctions.Pow.Factorial
import TauCeti.Algebra.Order.Floor.Div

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
* `TauCeti.IsGevrey.add`, `TauCeti.IsGevrey.neg`, `TauCeti.IsGevrey.sub`,
  `TauCeti.IsGevrey.const_smul`: sums, differences and constant multiples.
* `TauCeti.IsGevrey.smul`: the termwise product of sequences of orders `s` and `t` has order
  `s + t`.
* `TauCeti.IsGevrey.succ`, `TauCeti.IsGevrey.succ_nsmul_succ`: the shifted series `a (n + 1)` and
  the formal derivative `(n + 1) • a (n + 1)`.
* `TauCeti.IsGevrey.comp_mul`, `TauCeti.IsGevrey.comp_ceilDiv`: for `r > 0`, the subsequence
  `a (r n)` of a sequence of order `s / r` has order `s`; the sequence `a ⌈m / r⌉` of a
  sequence of order `s` has order `s / r`; these are the index changes of the ramification
  `x = t ^ r`.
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
  calc C * A ^ (n + 1) * ((n + 1)! : ℝ) ^ s
      ≤ C * A ^ (n + 1) * (((2 : ℝ) ^ |s|) ^ n * (n ! : ℝ) ^ s) := by
        gcongr
        exact Real.factorial_succ_rpow_le n s
    _ = C * A * (A * 2 ^ |s|) ^ n * (n ! : ℝ) ^ s := by rw [mul_pow, pow_succ]; ring

/-- **Decimation.** For `r > 0`, if `a` is Gevrey of order `s / r`, the subsequence `a (r n)` is
Gevrey of order `s`. -/
theorem IsGevrey.comp_mul {r : ℕ} (hr : 0 < r) (h : IsGevrey (s / r) a) :
    IsGevrey s (fun n ↦ a (r * n)) := by
  obtain ⟨C, A, hC, hA, h⟩ := h.exists_nonneg_one_le
  set D := (2 : ℝ) ^ |s / r|
  refine ⟨C, A ^ r * D ^ (r * r), fun n ↦ (h (r * n)).trans ?_⟩
  have hf := Real.factorial_mul_rpow_le r n (s / r)
  rw [mul_div_cancel₀ s (by positivity)] at hf
  calc C * A ^ (r * n) * ((r * n)! : ℝ) ^ (s / r)
      ≤ C * A ^ (r * n) * (D ^ (r * r * n) * (n ! : ℝ) ^ s) := by gcongr
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring

/-- **Ceiling reindexing.** If `a` is Gevrey of order `s`, the sequence `m ↦ a ⌈m / r⌉` is Gevrey
of order `s / r`. It converts a bound on the remainder of `∑ aₙ xⁿ` after `N` terms into one on
the remainder of `∑ aₙ t^(r n)` after `m` terms in `t`, which is the remainder after
`N = ⌈m / r⌉` terms in `x`. For `r = 0` the sequence is the constant `a 0`, of order
`s / 0 = 0`. -/
theorem IsGevrey.comp_ceilDiv {r : ℕ} (h : IsGevrey s a) :
    IsGevrey (s / r) (fun m ↦ a (m ⌈/⌉ r)) := by
  obtain rfl | hr := Nat.eq_zero_or_pos r
  · simp only [Nat.cast_zero, div_zero, ceilDiv_zero]
    exact isGevrey_zero_iff.2 ⟨‖a 0‖, 1, fun _ ↦ by simp⟩
  obtain ⟨C, A, hC, hA, h⟩ := h.exists_nonneg_one_le
  set D := (2 : ℝ) ^ |s / r|
  have hD : 1 ≤ D := Real.one_le_rpow (by norm_num) (abs_nonneg _)
  refine ⟨C * (A * D ^ (2 * r)) ^ r, A * D ^ (2 * r), fun m ↦ (h _).trans ?_⟩
  -- With `N = ⌈m / r⌉`, `m ≤ r N ≤ m + r`.
  set N := m ⌈/⌉ r
  have hmN : m ≤ r * N := (ceilDiv_le_iff_le_mul hr).1 le_rfl
  have hNm : r * N ≤ m + r := by
    rw [mul_comm]
    exact ((Nat.le_ceilDiv_iff_mul_lt hr).1 le_rfl).le
  have hN : N ≤ m + r := (Nat.le_mul_of_pos_left N hr).trans hNm
  -- `(N!)^s ≤ D^(r r N) ((r N)!)^(s / r) ≤ D^(r r N) D^(r N (r N - m)) (m!)^(s / r)`.
  have h₁ := Real.factorial_rpow_mul_le r N (s / r)
  rw [mul_div_cancel₀ s (by positivity)] at h₁
  have h₂ := Real.factorial_rpow_le_of_le hmN (s / r)
  have e₁ : D ^ (r * r * N) ≤ D ^ (r * (m + r)) :=
    pow_le_pow_right₀ hD (by rw [mul_assoc]; exact Nat.mul_le_mul_left r hNm)
  have e₂ : D ^ (r * N * (r * N - m)) ≤ D ^ (r * (m + r)) :=
    pow_le_pow_right₀ hD ((Nat.mul_le_mul hNm (by omega : r * N - m ≤ r)).trans_eq (mul_comm _ _))
  calc C * A ^ N * (N ! : ℝ) ^ s
      ≤ C * A ^ (m + r) * (D ^ (r * (m + r)) * (D ^ (r * (m + r)) * (m ! : ℝ) ^ (s / r))) := by
        gcongr
        exact h₁.trans (by gcongr; exact h₂.trans (by gcongr))
    _ = _ := by ring

end Norm

section Seminormed

variable {E : Type*} [SeminormedAddGroup E] {s t : ℝ} {a b : ℕ → E}

/-- The zero series is Gevrey of every order. -/
@[simp]
theorem IsGevrey.zero : IsGevrey s (fun _ ↦ (0 : E)) := by
  exact ⟨0, 1, by simp⟩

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
  have hn (n : ℕ) : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self
  refine ⟨C, 2 * A, fun n ↦ (norm_nsmul_le.trans (mul_le_mul (hn n) (h n) (norm_nonneg _)
    (by positivity))).trans_eq ?_⟩
  rw [mul_pow]
  ring

/-- A constant multiple `c • a n` of a Gevrey series of order `s` is Gevrey of order `s`. -/
theorem IsGevrey.const_smul {𝕜 : Type*} [SeminormedAddGroup 𝕜] [SMulZeroClass 𝕜 E]
    [IsBoundedSMul 𝕜 E] (c : 𝕜) (ha : IsGevrey s a) : IsGevrey s (fun n ↦ c • a n) := by
  obtain ⟨C, A, ha⟩ := ha
  exact ⟨‖c‖ * C, A, fun n ↦ (norm_smul_le c (a n)).trans
    ((mul_le_mul_of_nonneg_left (ha n) (norm_nonneg c)).trans_eq (by ring))⟩

/-- The termwise scalar product of a sequence of scalars that is Gevrey of order `s` and a
sequence of vectors that is Gevrey of order `t` is Gevrey of order `s + t`. -/
theorem IsGevrey.smul {𝕜 : Type*} [SeminormedAddGroup 𝕜] [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E]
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
        have := Real.factorial_rpow_mul_factorial_rpow_le hi' s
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
