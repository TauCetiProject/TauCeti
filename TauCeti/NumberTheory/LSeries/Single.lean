/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.Convolution
import TauCeti.NumberTheory.LSeries.Convolution

/-!
# Arithmetic functions supported at one index and their L-series

`ArithmeticFunction.single m c` is the arithmetic function with value `c` at `m ≠ 0` and `0`
elsewhere (it is `0` for `m = 0`). Its L-series is the single term `c m^(-s)`, which converges
everywhere. Dirichlet convolution with it moves the values of an arithmetic function `F` to the
multiples of `m`, `(single m c * F)(m k) = c F(k)`, so the L-series of `single m c * F` is
`c m^(-s)` times that of `F`, whether or not the latter converges.

## Main definitions

* `ArithmeticFunction.single`: the arithmetic function with value `c` at `m` and `0` elsewhere.

## Main results

* `LSeries_pi_single`, `LSeriesSummable_pi_single`: the L-series of `Pi.single m c` is
  `c m^(-s)` and converges everywhere.
* `ArithmeticFunction.LSeries_single`, `ArithmeticFunction.LSeriesSummable_single`: the same for
  `ArithmeticFunction.single m c`.
* `ArithmeticFunction.single_mul_apply`: `(single m c * F)(n)` is `c F(n / m)` if `m ∣ n` and `0`
  otherwise.
* `ArithmeticFunction.LSeries_single_mul`: `L(single m c * F, s) = c m^(-s) L(F, s)` for `m ≠ 0`.

## References

* T. M. Apostol, *Introduction to analytic number theory*, Chapter 11, for Dirichlet series.
-/

public section

open scoped LSeries.notation

/-- The L-series of the function with value `c` at `m ≠ 0` and `0` elsewhere is `c m^(-s)`. -/
theorem LSeries_pi_single {m : ℕ} (hm : m ≠ 0) (c s : ℂ) :
    LSeries (Pi.single m c) s = c * (m : ℂ) ^ (-s) := by
  rw [LSeries, tsum_eq_single m fun n hn ↦ by simp [LSeries.term_def, Pi.single_eq_of_ne hn],
    LSeries.term_of_ne_zero hm, Pi.single_eq_same, Complex.cpow_neg, div_eq_mul_inv]

/-- The L-series of a function supported at one index converges absolutely everywhere. -/
theorem LSeriesSummable_pi_single (m : ℕ) (c s : ℂ) : LSeriesSummable (Pi.single m c) s :=
  summable_of_ne_finset_zero (s := {m}) fun n hn ↦ by
    simp [LSeries.term_def, Pi.single_eq_of_ne (Finset.notMem_singleton.mp hn)]

namespace ArithmeticFunction

variable {R : Type*}

section Zero

variable [Zero R]

/-- The arithmetic function with value `c` at `m` and `0` elsewhere; it is `0` for `m = 0`. -/
def single (m : ℕ) (c : R) : ArithmeticFunction R :=
  toArithmeticFunction (Pi.single m c)

/-- The value of `single m c` at `m ≠ 0` is `c`. -/
theorem single_apply_self {m : ℕ} (hm : m ≠ 0) (c : R) : single m c m = c := by
  simp [single, TauCeti.toArithmeticFunction_apply _ hm]

/-- The value of `single m c` off `m` is `0`. -/
theorem single_apply_of_ne {m n : ℕ} (h : n ≠ m) (c : R) : single m c n = 0 := by
  simp [single, toArithmeticFunction, Pi.single_eq_of_ne h]

/-- `single m c` is nonzero for `m ≠ 0` and `c ≠ 0`. -/
theorem single_ne_zero {m : ℕ} (hm : m ≠ 0) {c : R} (hc : c ≠ 0) : single m c ≠ 0 :=
  fun h ↦ hc (by rw [← single_apply_self hm c, h, zero_apply])

/-- `single m c` is supported on `{m}`. -/
theorem support_single_subset (m : ℕ) (c : R) : Function.support (single m c) ⊆ {m} :=
  fun _ hn ↦ by_contra fun h ↦ hn (single_apply_of_ne h c)

end Zero

/-- Convolution with `single m c` moves the values of `F` to the multiples of `m`, multiplied by
`c`. -/
theorem single_mul_apply [Semiring R] (m : ℕ) (c : R) (F : ArithmeticFunction R) (n : ℕ) :
    (single m c * F) n = if m ∣ n then c * F (n / m) else 0 := by
  rw [ArithmeticFunction.mul_apply]
  split_ifs with h
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    have hm : m ≠ 0 := ne_zero_of_dvd_ne_zero hn h
    rw [Finset.sum_eq_single (m, n / m), single_apply_self hm]
    · rintro ⟨a, b⟩ hab hne
      rw [Nat.mem_divisorsAntidiagonal] at hab
      refine mul_eq_zero_of_left (single_apply_of_ne (fun ha ↦ hne ?_) c) _
      dsimp only at ha hab
      subst ha
      rw [← hab.1, Nat.mul_div_cancel_left b (Nat.pos_of_ne_zero hm)]
    · exact fun hmn ↦ absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' h, hn⟩) hmn
  · refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ mul_eq_zero_of_left (single_apply_of_ne ?_ c) _
    rintro rfl
    exact h ⟨b, (Nat.mem_divisorsAntidiagonal.mp hab).1.symm⟩

/-- The L-series of `single m c` is `c m^(-s)`, for `m ≠ 0`. -/
theorem LSeries_single {m : ℕ} (hm : m ≠ 0) (c s : ℂ) :
    LSeries ↗(single m c) s = c * (m : ℂ) ^ (-s) := by
  rw [← LSeries_pi_single hm]
  exact LSeries_congr (fun hn ↦ TauCeti.toArithmeticFunction_apply _ hn) s

/-- The L-series of `single m c` converges absolutely everywhere. -/
theorem LSeriesSummable_single (m : ℕ) (c s : ℂ) : LSeriesSummable ↗(single m c) s :=
  (LSeriesSummable_congr s fun hn ↦ TauCeti.toArithmeticFunction_apply _ hn).mpr
    (LSeriesSummable_pi_single m c s)

/-- **Convolution with a function supported at one index.** For `m ≠ 0`,
`L(single m c * F, s) = c m^(-s) L(F, s)`. No convergence is assumed: the terms of the left side
are those of the right side, moved to the multiples of `m`, so the two series converge together. -/
theorem LSeries_single_mul {m : ℕ} (hm : m ≠ 0) (c : ℂ) (F : ArithmeticFunction ℂ) (s : ℂ) :
    LSeries ↗(single m c * F) s = c * (m : ℂ) ^ (-s) * LSeries ↗F s := by
  have hterm (k : ℕ) : LSeries.term ↗(single m c * F) s (m * k) =
      c * (m : ℂ) ^ (-s) * LSeries.term ↗F s k := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    rw [LSeries.term_of_ne_zero (mul_ne_zero hm hk), LSeries.term_of_ne_zero hk, single_mul_apply,
      ite_eq_left (dvd_mul_right m k), Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hm),
      Nat.cast_mul, Complex.natCast_mul_cpow, Complex.cpow_neg]
    ring
  rw [LSeries, LSeries, ← tsum_mul_left, ← (mul_right_injective₀ hm).tsum_eq fun n hn ↦ ?_]
  · exact tsum_congr hterm
  -- the terms vanish off the multiples of `m`
  by_contra h
  refine hn ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rw [LSeries.term_of_ne_zero hn0, single_mul_apply,
    ite_eq_right fun ⟨k, hk⟩ ↦ h ⟨k, hk.symm⟩, zero_div]

end ArithmeticFunction
