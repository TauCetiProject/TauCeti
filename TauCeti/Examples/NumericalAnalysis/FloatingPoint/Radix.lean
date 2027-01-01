/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.PriestSum.Basic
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
  (`TauCeti.FloatingPointFormat.fastTwoSum_value_self`). For `β = 4` the sum is a tie, which
  ties to even breaks upwards
  (`TauCeti.FloatingPointFormat.fastTwoSum_value_self_of_isTiesToEven`). So in rounding to
  nearest with ties to even, Fast2Sum recovers all sums of two numbers sorted by decreasing
  magnitude if and only if `β ≤ 3`
  (`TauCeti.FloatingPointFormat.forall_fastTwoSum_add_iff_radix_le_three`).
  With two decimal digits and exponents including `1` and `2`, every rounding to nearest
  gives `200` and `-1` for `99 + 99`
  (`TauCeti.FloatingPointRadixExamples.fastTwoSum_decimal`).
* **Priest's doubly compensated summation** has relative error at most `2 u` in radix two, for few
  enough terms, sorted by decreasing magnitude, and without overflow
  (`TauCeti.FloatingPointFormat.abs_priestSum_sub_sum_le`). With four decimal digits and an
  exponent range containing `3` and `4`, it returns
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

variable {F : FloatingPointFormat} {rnd : ℝ → ℝ}

/-! ### Fast2Sum -/

/-- With two decimal digits and an exponent range containing `1` and `2`, Fast2Sum of `99` and `99`
returns `200` and `-1` for every rounding to nearest, whereas the sum is `198`. -/
theorem fastTwoSum_decimal (h : F.IsRoundToNearest rnd) (hβ : F.radix = 10) (hp : F.precision = 2)
    (hemin : F.emin ≤ 1) (hemax : 2 ≤ F.emax) : fastTwoSum rnd 99 99 = (200, -1) := by
  have := fastTwoSum_value_self h (by omega) hemin (by omega)
  norm_num [value_def, hβ, hp] at this
  exact this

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

include h hβ hp hemax in
private theorem round_intCast_of_le (hmin : F.emin ≤ 4) {m : ℤ} (k : ℤ)
    (hm : 10 ^ 4 ≤ |m|) (hk : |k| < 10 ^ 4)
    (hkm : 2 * |k * 10 - m| < 10) : rnd m = (k * 10 : ℤ) := by
  have hv (j : ℤ) : F.value j 4 = ((j * 10 : ℤ) : ℝ) := by
    simp [value_def, hp, hβ]
  rw [← hv]
  apply h.round_eq_value hmin hemax _ (by simpa [hβ, hp] using hk)
  · rw [hv, hv]
    exact_mod_cast hkm
  · rw [hβ]
    norm_num
    exact_mod_cast hm


include h hβ hp hemin hemax

-- The first step is Fast2Sum of `9998` and `9998`: the exact correction is `-4`.
private theorem priestStep_first : priestStep rnd (9998, 0) 9998 = (20000, -2) ∧
    ∀ z ∈ priestStepArgs rnd (9998, 0) 9998, |z| ≤ 20000 := by
  have r (m : ℤ) (hm : |m| < 10 ^ 4) := round_intCast_of_abs_lt h hβ hp hemin (by omega) hm
  have r₁ : rnd 19996 = 20000 := by
    simpa using round_intCast_of_le h hβ hp hemax (by omega) (m := 19996) 2000 (by simp) (by simp)
      (by simp)
  have r₂ : rnd 10002 = 10000 := by
    simpa using round_intCast_of_le h hβ hp hemax (by omega) (m := 10002) 1000 (by simp) (by simp)
      (by simp)
  have r₃ : rnd 19998 = 20000 := by
    simpa using round_intCast_of_le h hβ hp hemax (by omega) (m := 19998) 2000 (by simp) (by simp)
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
    simpa using round_intCast_of_le h hβ hp hemax (by omega) (m := 10059) 1006 (by simp) (by simp)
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
