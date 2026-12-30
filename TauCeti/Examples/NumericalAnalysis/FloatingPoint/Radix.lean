/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.PriestSum.Basic
public import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.TiesToEven
import Mathlib.Tactic.IntervalCases

/-!
# The radix hypotheses of compensated summation

Two results on compensated summation in floating-point arithmetic restrict the radix `β`. This file
shows by counterexamples that neither restriction can be dropped.

* **Fast2Sum** (`TauCeti.FloatingPointFormat.fastTwoSum_add`) recovers the exact sum of numbers `a`
  and `b` with `|b| ≤ |a|` when `β ≤ 3`. Let `a = b` be the number with the largest significand
  `β ^ p - 1` at an exponent below the greatest one, and let `q` be its unit in the last place. The
  exact sum is `(2 β ^ p - 2) q`. If it is rounded to `2 β ^ p q`, then the first subtraction, with
  exact result `(β ^ p + 1) q`, is rounded to `β ^ p q`, so the correction is `-q`, not `-2 q`.
  For `β ≥ 5` this happens in every format and for every rounding to nearest
  (`TauCeti.FloatingPointRadixExamples.fastTwoSum_value_self`). For `β = 4` the sum is a tie, which
  ties to even breaks upwards
  (`TauCeti.FloatingPointRadixExamples.fastTwoSum_value_self_of_isTiesToEven`). So in rounding to
  nearest with ties to even, Fast2Sum recovers all sums of two numbers sorted by decreasing
  magnitude if and only if `β ≤ 3`
  (`TauCeti.FloatingPointRadixExamples.forall_fastTwoSum_add_iff_radix_le_three`).
  With two decimal digits the example is `99 + 99`, for which Fast2Sum returns `200` and `-1`
  (`TauCeti.FloatingPointRadixExamples.fastTwoSum_decimal`).
* **Priest's doubly compensated summation** has relative error at most `2 u` in radix two, for few
  enough terms, sorted by decreasing magnitude, and without overflow
  (`TauCeti.FloatingPointFormat.abs_priestSum_sub_sum_le`). With four decimal digits it returns
  `1642` for the sorted terms `9998, 9998, -9939, -8417`, whose sum is `1640`, for every rounding to
  nearest (`TauCeti.FloatingPointRadixExamples.priestSum_decimal`), and `2 > 2 u · 1640 = 1.64`
  (`TauCeti.FloatingPointRadixExamples.exists_radix_ten_lt_abs_priestSum_sub_sum`). The first
  step already loses a part of the sum: it is Fast2Sum of `9998` and `9998`, which
  returns `20000` and `-2` instead of `20000` and `-4`.

## References

* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., Birkhäuser, 2018,
  Theorem 4.3, pp. 104–107, and Theorem 5.6, p. 181.
* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, SIAM, 1996, §4.3, pp. 92–97.
-/

public section

namespace TauCeti.FloatingPointRadixExamples

open FloatingPointFormat

variable {F : FloatingPointFormat} {rnd : ℝ → ℝ} {e : ℤ}

/-! ### Fast2Sum -/

private theorem value_self_add (F : FloatingPointFormat) (e : ℤ) :
    F.value ((F.radix : ℤ) ^ F.precision - 1) e + F.value ((F.radix : ℤ) ^ F.precision - 1) e =
      F.value (2 * (F.radix : ℤ) ^ F.precision - 2) e := by
  rw [← value_add]
  congr 1
  ring

-- Fast2Sum of `a = (β ^ p - 1) q` with itself when the sum is rounded up.
private theorem fastTwoSum_value_self_of_round_eq (h : F.IsRoundToNearest rnd)
    (he : F.emin ≤ e) (he' : e < F.emax)
    (hs : rnd (F.value ((F.radix : ℤ) ^ F.precision - 1) e +
      F.value ((F.radix : ℤ) ^ F.precision - 1) e) =
        F.value (2 * (F.radix : ℤ) ^ F.precision) e) :
    fastTwoSum rnd (F.value ((F.radix : ℤ) ^ F.precision - 1) e)
      (F.value ((F.radix : ℤ) ^ F.precision - 1) e) =
        (F.value (2 * (F.radix : ℤ) ^ F.precision) e, -F.value 1 e) := by
  have hP := F.one_lt_significand_bound
  have hP' : (0 : ℤ) < (F.radix : ℤ) ^ (F.precision - 1) :=
    pow_pos (by exact_mod_cast F.radix_pos) _
  -- In radix two the sum is a number, so it is not rounded.
  have hβ : 3 ≤ F.radix := by
    by_contra! hlt
    have h2 : (F.radix : ℤ) = 2 := by have := F.two_le_radix; omega
    have hmem := F.value_mem_numbers
      (valid_radix_pow_precision_sub_one (F := F) (e := e + 1) (by omega) he')
    have heq : 2 * (F.radix : ℤ) ^ F.precision - 2 =
        ((F.radix : ℤ) ^ F.precision - 1) * F.radix := by
      rw [sub_mul, one_mul, h2]
      ring
    rw [value_self_add, heq, value_mul_radix, h.eq_of_mem hmem, ← value_mul_radix,
      value_inj, h2] at hs
    omega
  -- The first subtraction has the exact result `(β ^ p + 1) q`, which is rounded to `β ^ p q`.
  have hd : rnd (F.value ((F.radix : ℤ) ^ F.precision + 1) e) =
      F.value ((F.radix : ℤ) ^ F.precision) e := by
    rw [h.round_value_eq (by omega) he' (k := (F.radix : ℤ) ^ (F.precision - 1)) (by omega) ?_ ?_,
      radix_pow_precision_sub_one_mul]
    · rw [abs_of_pos hP', ← radix_pow_precision_sub_one_mul]
      exact lt_mul_of_one_lt_right hP' (by omega)
    · rw [radix_pow_precision_sub_one_mul, sub_add_cancel_left, abs_neg, abs_one]
      omega
  ext
  · rw [fastTwoSum_fst, hs]
  · rw [fastTwoSum_snd, hs, ← value_sub, show 2 * (F.radix : ℤ) ^ F.precision -
      ((F.radix : ℤ) ^ F.precision - 1) = (F.radix : ℤ) ^ F.precision + 1 by ring, hd,
      ← value_sub, sub_sub_cancel_left, value_neg]
    exact h.eq_of_mem (F.neg_mem_numbers_iff.2 (F.value_mem_numbers
      (F.valid_iff.2 ⟨by simpa using hP, he, he'.le⟩)))

private theorem abs_two_mul_radix_pow_lt (hβ : 3 ≤ F.radix) :
    |2 * (F.radix : ℤ) ^ (F.precision - 1)| < (F.radix : ℤ) ^ F.precision := by
  have hP' : (0 : ℤ) < (F.radix : ℤ) ^ (F.precision - 1) :=
    pow_pos (by exact_mod_cast F.radix_pos) _
  rw [abs_of_pos (by omega), ← radix_pow_precision_sub_one_mul, mul_comm]
  exact mul_lt_mul_of_pos_left (by omega) hP'

/-- **Fast2Sum fails in every radix `β ≥ 5`**, for every rounding to nearest. If `a` is the number
with the largest significand `β ^ p - 1` at an exponent below the greatest one, and `q` is its unit
in the last place, then Fast2Sum of `a` and `a` returns `2 β ^ p q` and `-q`, whereas
`2 a = 2 β ^ p q - 2 q`. -/
theorem fastTwoSum_value_self (h : F.IsRoundToNearest rnd) (hβ : 5 ≤ F.radix) (he : F.emin ≤ e)
    (he' : e < F.emax) :
    fastTwoSum rnd (F.value ((F.radix : ℤ) ^ F.precision - 1) e)
      (F.value ((F.radix : ℤ) ^ F.precision - 1) e) =
        (F.value (2 * (F.radix : ℤ) ^ F.precision) e, -F.value 1 e) := by
  have hP := F.one_lt_significand_bound
  refine fastTwoSum_value_self_of_round_eq h he he' ?_
  rw [value_self_add, h.round_value_eq (by omega) he' (k := 2 * (F.radix : ℤ) ^ (F.precision - 1))
    (by omega) (abs_two_mul_radix_pow_lt (by omega)) ?_, mul_assoc,
    radix_pow_precision_sub_one_mul]
  rw [mul_assoc, radix_pow_precision_sub_one_mul, sub_sub_cancel, abs_two]
  omega

/-- With two decimal digits, Fast2Sum of `99` and `99` returns `200` and `-1`, whereas the sum is
`198`. -/
theorem fastTwoSum_decimal (h : F.IsRoundToNearest rnd) (hβ : F.radix = 10) (hp : F.precision = 2)
    (hemin : F.emin ≤ 1) (hemax : 2 ≤ F.emax) : fastTwoSum rnd 99 99 = (200, -1) := by
  have := fastTwoSum_value_self h (by omega) hemin (by omega)
  norm_num [value_def, hβ, hp] at this
  exact this

/-- **Fast2Sum fails in every radix `β ≥ 4`** for rounding to nearest with ties to even, on the same
numbers as in `fastTwoSum_value_self`. In radix four the sum `a + a` is a tie. -/
theorem fastTwoSum_value_self_of_isTiesToEven (h : F.IsTiesToEven rnd) (hβ : 4 ≤ F.radix)
    (he : F.emin ≤ e) (he' : e < F.emax) :
    fastTwoSum rnd (F.value ((F.radix : ℤ) ^ F.precision - 1) e)
      (F.value ((F.radix : ℤ) ^ F.precision - 1) e) =
        (F.value (2 * (F.radix : ℤ) ^ F.precision) e, -F.value 1 e) := by
  obtain hβ | hβ := hβ.lt_or_eq'
  · exact fastTwoSum_value_self h.isRoundToNearest hβ he he'
  have hP := F.one_lt_significand_bound
  have hk := abs_two_mul_radix_pow_lt (F := F) (by omega)
  have h4 : (F.radix : ℤ) = 4 := by exact_mod_cast hβ
  have hPP' := F.radix_pow_precision_sub_one_mul.symm.trans (congrArg _ h4)
  refine fastTwoSum_value_self_of_round_eq h.isRoundToNearest he he' ?_
  rw [value_self_add]
  set P' := (F.radix : ℤ) ^ (F.precision - 1)
  obtain ⟨j, hj, hnear⟩ := h.isRoundToNearest.exists_round_value_eq (by omega) he'
    (m := 2 * (F.radix : ℤ) ^ F.precision - 2) (by omega)
  have hj2 := hnear _ hk
  -- The sum lies halfway between `2 β ^ p` and `2 β ^ p - 4`.
  have hj' : j = 2 * P' ∨ j = 2 * P' - 1 := by
    rw [hPP', h4, show 2 * P' * 4 - (2 * (P' * 4) - 2) = 2 by ring, abs_two,
      abs_le] at hj2
    omega
  obtain rfl | rfl := hj'
  · rw [hj, hPP', h4, mul_assoc]
  -- The lower candidate has the odd significand `2 β ^ (p - 1) - 1`.
  have hmem : F.value (2 * P') (e + 1) ∈ F.numbers := F.value_mem_numbers
    (F.valid_iff.2 ⟨hk, by omega, he'⟩)
  have heven := h.even_integralSignificand (F.value (2 * (F.radix : ℤ) ^ F.precision - 2) e)
    ⟨_, hmem, ?_, ?_⟩
  · rw [hj, value_mul_radix, integralSignificand_value (by omega)
      (by rw [abs_of_pos] <;> omega) (by rw [abs_of_pos] <;> omega)] at heven
    exact absurd heven (by simp)
  · rw [hj, value_mul_radix, Ne, value_inj]
    omega
  · rw [hj, ← value_mul_radix, ← value_sub, ← value_sub, abs_value, abs_value, value_inj,
      hPP', h4, show 2 * P' * 4 - (2 * (P' * 4) - 2) = 2 by ring,
      show (2 * P' - 1) * 4 - (2 * (P' * 4) - 2) = -2 by ring, abs_neg]

/-- In rounding to nearest with ties to even, Fast2Sum recovers the exact sum of all pairs of
numbers `a`, `b` with `|b| ≤ |a|` if and only if the radix is at most three. -/
theorem forall_fastTwoSum_add_iff_radix_le_three (h : F.IsTiesToEven rnd) :
    (∀ a ∈ F.numbers, ∀ b ∈ F.numbers, |b| ≤ |a| →
      (fastTwoSum rnd a b).1 + (fastTwoSum rnd a b).2 = a + b) ↔ F.radix ≤ 3 := by
  refine ⟨fun H ↦ ?_, fun hβ a ha b hb hab ↦ ?_⟩
  · by_contra! hβ
    have ha := F.value_mem_numbers
      (valid_radix_pow_precision_sub_one (F := F) le_rfl F.emin_lt_emax.le)
    have := H _ ha _ ha le_rfl
    rw [fastTwoSum_value_self_of_isTiesToEven h hβ le_rfl F.emin_lt_emax, value_self_add,
      ← value_neg] at this
    simp only [value_def, ← add_mul, mul_left_inj' (zpow_pos F.radix_pos _).ne'] at this
    push_cast at this
    linarith
  · refine fastTwoSum_add h.isRoundToNearest hβ ha hb ?_
    obtain rfl | hb0 := eq_or_ne b 0
    · exact .inr (.inl rfl)
    · exact .inr (.inr (F.exponent_mono hb0 hab))

/-! ### Priest's doubly compensated summation -/

section Decimal

variable (h : F.IsRoundToNearest rnd) (hβ : F.radix = 10) (hp : F.precision = 4)
  (hemin : F.emin ≤ 3) (hemax : 4 ≤ F.emax)

include hp in
private theorem value_three (m : ℤ) : F.value m 3 = m := by
  simp [value_def, hp]

include h hβ hp hemin in
private theorem round_intCast_of_abs_lt (hemax' : 3 ≤ F.emax) {m : ℤ}
    (hm : |m| < 10 ^ 4) : rnd m = m := by
  rw [← value_three hp m]
  exact h.eq_of_mem (F.value_mem_numbers (F.valid_iff.2
    ⟨by simpa [hβ, hp] using hm, hemin, hemax'⟩))

include h hβ hp hemin hemax in
private theorem round_intCast_of_le {m : ℤ} (k : ℤ) (hm : 10 ^ 4 ≤ m) (hk : |k| < 10 ^ 4)
    (hkm : 2 * |k * 10 - m| < 10) : rnd m = (k * 10 : ℤ) := by
  rw [← value_three hp m, ← value_three hp (k * 10)]
  simpa [hβ] using h.round_value_eq (by omega) (by omega) (m := m) (k := k)
    (by simpa [hβ, hp] using hm) (by simpa [hβ, hp] using hk) (by simpa [hβ] using hkm)

include h hβ hp hemin hemax

-- The first step is Fast2Sum of `9998` and `9998`: the exact correction is `-4`.
private theorem priestStep_first : priestStep rnd (9998, 0) 9998 = (20000, -2) ∧
    ∀ z ∈ priestStepArgs rnd (9998, 0) 9998, |z| ≤ 20000 := by
  have r (m : ℤ) (hm : |m| < 10 ^ 4) := round_intCast_of_abs_lt h hβ hp hemin (by omega) hm
  have r₁ : rnd 19996 = 20000 := by
    simpa using round_intCast_of_le h hβ hp hemin hemax (m := 19996) 2000 (by simp) (by simp)
      (by simp)
  have r₂ : rnd 10002 = 10000 := by
    simpa using round_intCast_of_le h hβ hp hemin hemax (m := 10002) 1000 (by simp) (by simp)
      (by simp)
  have r₃ : rnd 19998 = 20000 := by
    simpa using round_intCast_of_le h hβ hp hemin hemax (m := 19998) 2000 (by simp) (by simp)
      (by simp)
  have e₀ : rnd 0 = 0 := by simpa using r 0 (by simp)
  have e₁ : rnd 9998 = 9998 := by simpa using r 9998 (by simp)
  have e₂ : rnd (-2) = -2 := by simpa using r (-2) (by simp)
  rw [priestStep_def, priestStepArgs_def]
  norm_num [e₀, e₁, e₂, r₁, r₂, r₃]

private theorem priestStep_second : priestStep rnd (20000, -2) (-9939) = (10060, -1) ∧
    ∀ z ∈ priestStepArgs rnd (20000, -2) (-9939), |z| ≤ 20000 := by
  have r (m : ℤ) (hm : |m| < 10 ^ 4) := round_intCast_of_abs_lt h hβ hp hemin (by omega) hm
  have r₁ : rnd 10059 = 10060 := by
    simpa using round_intCast_of_le h hβ hp hemin hemax (m := 10059) 1006 (by simp) (by simp)
      (by simp)
  have e₀ : rnd 0 = 0 := by simpa using r 0 (by simp)
  have e₁ : rnd (-1) = -1 := by simpa using r (-1) (by simp)
  have e₂ : rnd (-9941) = -9941 := by simpa using r (-9941) (by simp)
  have e₃ : rnd (-9939) = -9939 := by simpa using r (-9939) (by simp)
  have e₄ : rnd (-9940) = -9940 := by simpa using r (-9940) (by simp)
  rw [priestStep_def, priestStepArgs_def]
  norm_num [e₀, e₁, e₂, e₃, e₄, r₁]

omit hemax in
private theorem priestStep_third (hemax' : 3 ≤ F.emax) :
    priestStep rnd (10060, -1) (-8417) = (1642, 0) ∧
    ∀ z ∈ priestStepArgs rnd (10060, -1) (-8417), |z| ≤ 20000 := by
  have r (m : ℤ) (hm : |m| < 10 ^ 4) := round_intCast_of_abs_lt h hβ hp hemin hemax' hm
  have e₀ : rnd 0 = 0 := by simpa using r 0 (by simp)
  have e₁ : rnd 1642 = 1642 := by simpa using r 1642 (by simp)
  have e₂ : rnd (-8418) = -8418 := by simpa using r (-8418) (by simp)
  have e₃ : rnd (-8417) = -8417 := by simpa using r (-8417) (by simp)
  rw [priestStep_def, priestStepArgs_def]
  norm_num [e₀, e₁, e₂, e₃]

end Decimal

/-- **Priest's doubly compensated sum in radix ten.** In every format with four decimal digits whose
exponent range contains `3` and `4`, and for every rounding to nearest, the algorithm returns `1642`
for the terms `9998, 9998, -9939, -8417`, whose sum is `1640`. -/
theorem priestSum_decimal (h : F.IsRoundToNearest rnd) (hβ : F.radix = 10) (hp : F.precision = 4)
    (hemin : F.emin ≤ 3) (hemax : 4 ≤ F.emax) :
    priestSum rnd 9998 [9998, -9939, -8417] = 1642 := by
  simp only [priestSum_def, List.foldl_cons, List.foldl_nil,
    (priestStep_first h hβ hp hemin hemax).1,
    (priestStep_second h hβ hp hemin hemax).1, (priestStep_third h hβ hp hemin (by omega)).1]

/-- **Priest's error bound fails in radix ten.** There is a format of radix ten in which, for every
rounding to nearest, some list of numbers satisfies every hypothesis of
`TauCeti.FloatingPointFormat.abs_priestSum_sub_sum_le` except that the radix is two, but Priest's
doubly compensated sum differs from the sum `S` of the list by more than `2 u |S|`. -/
theorem exists_radix_ten_lt_abs_priestSum_sub_sum :
    ∃ F : FloatingPointFormat, F.radix = 10 ∧ ∀ rnd : ℝ → ℝ, F.IsRoundToNearest rnd →
      ∃ (x₀ : ℝ) (xs : List ℝ), x₀ ∈ F.numbers ∧ (∀ x ∈ xs, x ∈ F.numbers) ∧
        (x₀ :: xs).Pairwise (fun a b ↦ |b| ≤ |a|) ∧
        ((xs.length + 1 : ℕ) : ℝ) ≤ (F.radix : ℝ) ^ ((F.precision : ℤ) - 3) ∧
        (∀ (i : ℕ) (hi : i < xs.length),
          ∀ z ∈ priestStepArgs rnd ((xs.take i).foldl (priestStep rnd) (x₀, 0)) xs[i],
            |z| ≤ F.maxFinite) ∧
        2 * F.unitRoundoff .nearest * |x₀ + xs.sum| < |priestSum rnd x₀ xs - (x₀ + xs.sum)| := by
  let F : FloatingPointFormat := ⟨10, 4, 0, 4, by simp, by simp, by simp⟩
  have hemin : F.emin ≤ 3 := by simp [F]
  have hmax : 20000 ≤ F.maxFinite := by
    rw [maxFinite_def, value_def]
    norm_num [F]
  refine ⟨F, rfl, fun rnd h ↦ ?_⟩
  have hmem (m : ℤ) (hm : |m| < 10 ^ 4) : (m : ℝ) ∈ F.numbers :=
    round_intCast_of_abs_lt h rfl rfl hemin (by simp [F]) hm ▸ h.mem_numbers _
  have h₁ := priestStep_first h rfl rfl hemin le_rfl
  have h₂ := priestStep_second h rfl rfl hemin le_rfl
  have h₃ := priestStep_third h rfl rfl hemin (by simp [F])
  refine ⟨9998, [9998, -9939, -8417], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hmem 9998 (by simp)
  · have m₁ := hmem 9998 (by simp)
    have m₂ := hmem (-9939) (by simp)
    have m₃ := hmem (-8417) (by simp)
    push_cast at m₁ m₂ m₃
    simp [m₁, m₂, m₃]
  · norm_num [abs_of_pos]
  · norm_num [F]
  · intro i hi z hz
    refine le_trans ?_ hmax
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · exact h₁.2 z hz
    · exact h₂.2 z (by simpa [h₁.1] using hz)
    · exact h₃.2 z (by simpa [h₁.1, h₂.1] using hz)
  · rw [priestSum_decimal h rfl rfl hemin le_rfl, unitRoundoff_nearest]
    norm_num [F, abs_of_pos]

end TauCeti.FloatingPointRadixExamples
