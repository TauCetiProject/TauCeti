/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import TauCeti.NumberTheory.NumberField.ClassNumber.Minkowski
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.EffectiveBounds.IdealCount.NormFiber

/-!
# Bordellès' regulator-free class-number bound

For a number field `K` of degree `n` with absolute discriminant `d`, Bordellès bounds the class
number without the regulator:

`h_K ≤ (2^{n-1} / (n-1)!) · √d · (log d)^{n-1}` (`TauCeti.NumberField.classNumber_le_bordelles`).

The bound comes from the class-number lemma in its divisor-sum form: whenever every ideal class
contains a nonzero integral ideal of norm at most `b`, the class number is at most
`∑_{m ≤ b} τ_n(m)`, where `τ_n = ζ ^ n` counts the ordered factorisations of `m` into `n`
factors (`classNumber_le_sum_Ioc_zeta_pow_of_forall_exists_absNorm_le`). The Minkowski bound is
such a `b`, and so is `√d`, which lies above it. At `b = √d` the Nicolas–Tenenbaum bound
`ArithmeticFunction.sum_Ioc_zeta_pow_le_div_factorial_mul_log_add_pow` for the divisor sum gives
`h_K ≤ (√d / (n-1)!) · (log d / 2 + n - 1)^{n-1}`
(`classNumber_le_sqrt_abs_discr_div_factorial_mul_log_add_pow`).

Whenever `2(n - 1) ≤ a log d`, the base `log d / 2 + n - 1` is at most `((a + 1) / 2) log d`,
which gives the family of bounds `classNumber_le_bordelles_of_two_mul_le_mul_log`. Minkowski's
lower bound for the discriminant gives `d ≥ (9/4)^{n-1}`, so `a = 3` is always admissible and
yields the headline bound with the constant `2^{n-1}`.

## Main results

* `TauCeti.NumberField.classNumber_le_sum_Ioc_zeta_pow_of_forall_exists_absNorm_le`: the
  class-number lemma `h_K ≤ ∑_{m ≤ b} τ_n(m)` for every class-representative norm bound `b`.
* `TauCeti.NumberField.classNumber_le_sum_Ioc_zeta_pow`: its instance at every `x` at least the
  Minkowski bound.
* `TauCeti.NumberField.classNumber_le_sqrt_abs_discr_div_factorial_mul_log_add_pow`:
  `h_K ≤ (√d / (n-1)!) · (log d / 2 + n - 1)^{n-1}`.
* `TauCeti.NumberField.classNumber_le_bordelles_of_two_mul_le_mul_log`:
  `h_K ≤ ((a+1)/2)^{n-1} · √d · (log d)^{n-1} / (n-1)!` whenever `2(n - 1) ≤ a log d`.
* `TauCeti.NumberField.classNumber_le_bordelles`:
  `h_K ≤ (2^{n-1} / (n-1)!) · √d · (log d)^{n-1}`.

## References

* O. Bordellès, *Explicit upper bounds for the average order of `d_n(m)` and application to class
  number*, J. Inequal. Pure Appl. Math. 3 (2002), Art. 38, Lemma 1.1 and Theorem 5.3.
* O. Bordellès, *An inequality for the class number*, J. Inequal. Pure Appl. Math. 7 (2006),
  Art. 87, Lemma 1.1.
-/

public section

open Module ArithmeticFunction
open scoped NumberField nonZeroDivisors

namespace TauCeti.NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- **The class-number lemma.** If every ideal class of a number field `K` of degree `n` contains
a nonzero integral ideal of norm at most `b`, then the class number of `K` is at most
`∑_{1 ≤ m ≤ b} τ_n(m)`, where `τ_n = ζ ^ n` is the `n`-fold divisor function. See Bordellès
(2006), Lemma 1.1. -/
theorem classNumber_le_sum_Ioc_zeta_pow_of_forall_exists_absNorm_le {b : ℝ}
    (hb : ∀ C : ClassGroup (𝓞 K), ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ b) :
    NumberField.classNumber K ≤
      ∑ m ∈ Finset.Ioc 0 ⌊b⌋₊, (zeta ^ finrank ℚ K : ArithmeticFunction ℕ) m :=
  (classNumber_le_card_idealsLE_of_forall_exists_absNorm_le K hb).trans
    (card_idealsLE_le_sum_Ioc_zeta_pow K b)

/-- **The class-number lemma at the Minkowski bound.** For a number field `K` of degree `n` and
every `x` at least the Minkowski bound `minkowskiClassBound K`, the class number of `K` is at most
`∑_{1 ≤ m ≤ x} τ_n(m)`. See Bordellès (2002), Lemma 1.1. -/
theorem classNumber_le_sum_Ioc_zeta_pow {x : ℝ} (hx : minkowskiClassBound K ≤ x) :
    NumberField.classNumber K ≤
      ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (zeta ^ finrank ℚ K : ArithmeticFunction ℕ) m :=
  classNumber_le_sum_Ioc_zeta_pow_of_forall_exists_absNorm_le K fun C ↦
    let ⟨I, hI, hle⟩ := C.exists_ideal_of_absNorm_le_minkowskiClassBound
    ⟨I, hI, hle.trans hx⟩

/-- **The class number by the Nicolas–Tenenbaum bound.** For a number field `K` of degree `n`
with absolute discriminant `d`, `h_K ≤ (√d / (n-1)!) · (log d / 2 + n - 1)^{n-1}`. This is the
estimate in the proof of Bordellès (2002), Theorem 5.3. -/
theorem classNumber_le_sqrt_abs_discr_div_factorial_mul_log_add_pow (n : ℕ)
    (hK : finrank ℚ K = n) :
    (NumberField.classNumber K : ℝ) ≤
      Real.sqrt |(NumberField.discr K : ℝ)| / ((n - 1).factorial : ℝ) *
        (Real.log |(NumberField.discr K : ℝ)| / 2 + ((n - 1 : ℕ) : ℝ)) ^ (n - 1) := by
  have hd : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K)
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel (hK ▸ finrank_pos)
  have hcount := classNumber_le_sum_Ioc_zeta_pow K (minkowskiClassBound_le_sqrt_abs_discr K)
  rw [hK, ← hn] at hcount
  rw [← Real.log_sqrt (zero_le_one.trans hd)]
  exact (Nat.cast_le.mpr hcount).trans <| by
    simpa only [Nat.cast_sum] using
      sum_Ioc_zeta_pow_le_div_factorial_mul_log_add_pow (n - 1) (Real.one_le_sqrt.mpr hd)

/-- **Bordellès' class-number bound, with a free parameter.** For a number field `K` of degree
`n` with absolute discriminant `d` and every real `a` with `2(n - 1) ≤ a log d`,
`h_K ≤ ((a+1)/2)^{n-1} · √d · (log d)^{n-1} / (n-1)!`. For `n ≥ 2` the condition reads
`a ≥ 2(n-1)/log d`. See Bordellès (2002), proof of Theorem 5.3. -/
theorem classNumber_le_bordelles_of_two_mul_le_mul_log (n : ℕ) (hK : finrank ℚ K = n) {a : ℝ}
    (ha : 2 * ((n - 1 : ℕ) : ℝ) ≤ a * Real.log |(NumberField.discr K : ℝ)|) :
    (NumberField.classNumber K : ℝ) ≤
      ((a + 1) / 2) ^ (n - 1) * Real.sqrt |(NumberField.discr K : ℝ)| *
        Real.log |(NumberField.discr K : ℝ)| ^ (n - 1) / ((n - 1).factorial : ℝ) := by
  have hlog : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := Real.log_nonneg
    (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K))
  have hbase : Real.log |(NumberField.discr K : ℝ)| / 2 + ((n - 1 : ℕ) : ℝ) ≤
      (a + 1) / 2 * Real.log |(NumberField.discr K : ℝ)| := by
    linarith
  refine (classNumber_le_sqrt_abs_discr_div_factorial_mul_log_add_pow K n hK).trans ?_
  calc
    _ ≤ Real.sqrt |(NumberField.discr K : ℝ)| / ((n - 1).factorial : ℝ) *
        ((a + 1) / 2 * Real.log |(NumberField.discr K : ℝ)|) ^ (n - 1) := by
      gcongr
    _ = _ := by
      rw [mul_pow]
      ring

/-- Minkowski's lower bound for the discriminant in the form `2(n - 1) ≤ 3 log d`, for a number
field of degree `n` with absolute discriminant `d`. For `n ≥ 2` it follows from
`d ≥ (4/9)(3π/4)^n ≥ (9/4)^{n-1}` and `log (9/4) = 2 log (3/2) ≥ 2/3`. -/
private theorem two_mul_finrank_sub_one_le_three_mul_log_abs_discr :
    2 * ((finrank ℚ K - 1 : ℕ) : ℝ) ≤ 3 * Real.log |(NumberField.discr K : ℝ)| := by
  rcases Nat.lt_or_ge 1 (finrank ℚ K) with h | h
  · obtain ⟨k, hk⟩ : ∃ k, finrank ℚ K = k + 1 := ⟨finrank ℚ K - 1, by omega⟩
    have hdiscr := NumberField.abs_discr_ge h
    rw [hk] at hdiscr
    rw [hk, Nat.add_sub_cancel]
    -- Minkowski's bound gives `(9/4)^k ≤ d`.
    have hpow : (9 / 4 : ℝ) ^ k ≤ |(NumberField.discr K : ℝ)| := by
      refine le_trans ?_ (by exact_mod_cast hdiscr)
      calc
        (9 / 4 : ℝ) ^ k = 4 / 9 * (9 / 4) ^ (k + 1) := by ring
        _ ≤ 4 / 9 * (3 * Real.pi / 4) ^ (k + 1) := by
          gcongr
          linarith [Real.pi_gt_three]
    -- And `2/3 ≤ log (9/4)`.
    have hlog : (2 / 3 : ℝ) ≤ Real.log (9 / 4) := by
      have h32 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
      have h94 : Real.log (9 / 4) = 2 * Real.log (3 / 2) := by
        rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.log_pow]
        norm_num
      rw [h94]
      norm_num at h32 ⊢
      linarith
    have hk' := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hk'
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, mul_zero]
    exact mul_nonneg (by norm_num) (Real.log_nonneg
      (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K)))

/-- **Bordellès' regulator-free class-number bound.** For a number field `K` of degree `n` with
absolute discriminant `d`, `h_K ≤ (2^{n-1} / (n-1)!) · √d · (log d)^{n-1}`. See Bordellès (2002),
Theorem 5.3. -/
theorem classNumber_le_bordelles (n : ℕ) (hK : finrank ℚ K = n) :
    (NumberField.classNumber K : ℝ) ≤
      2 ^ (n - 1) / ((n - 1).factorial : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)| *
        Real.log |(NumberField.discr K : ℝ)| ^ (n - 1) := by
  have h := classNumber_le_bordelles_of_two_mul_le_mul_log K n hK
    (hK ▸ two_mul_finrank_sub_one_le_three_mul_log_abs_discr K)
  rw [show ((3 : ℝ) + 1) / 2 = 2 by norm_num] at h
  exact h.trans_eq (by ring)

end TauCeti.NumberField
