/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.NumberField.ClassNumber.Minkowski
import TauCeti.NumberTheory.ArithmeticDirichletSeries.CoeffBounds
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr

/-!
# Bordellès' regulator-free class-number bounds

Combining the class-group surjection from ideals of norm at most an admissible bound `b`
(`TauCeti.NumberField.classNumber_le_card_idealsLE_of_forall_exists`) with the sharp Dedekind zeta
divisor-sum ideal-count bound (`TauCeti.card_idealsLE_le_sum_Ioc_zeta_pow`) gives the class-number
lemma in divisor-sum form `h_K ≤ ∑_{1 ≤ m ≤ b} (ζ ^ n) m`
(`TauCeti.NumberField.classNumber_le_sum_Ioc_zeta_pow`, Bordellès 2006, Lemma 1.1). Applying the
Nicolas–Tenenbaum estimate `ArithmeticFunction.sum_Ioc_zeta_pow_le_div_factorial_mul_log_add_pow`
yields the bound `h_K ≤ (b / (n - 1)!) (log b + n - 1) ^ (n - 1)` for every admissible `b`.

Evaluating at the admissible bound `b = √|d_K|` (`minkowskiClassBound_le_sqrt_abs_discr`) and using
Minkowski's logarithmic discriminant lower bound `2 (n - 1) / 3 ≤ log |d_K|`
(`TauCeti.NumberField.two_mul_finrank_sub_one_div_three_lt_log_abs_discr`) proves Bordellès'
general-parameter and regulator-free class-number bounds (Bordellès 2002, Theorem 5.3):

`h_K ≤ (2 ^ (n - 1) / (n - 1)!) √|d_K| (log |d_K|) ^ (n - 1)`.

## Main results

* `TauCeti.NumberField.classNumber_le_sum_Ioc_zeta_pow`,
  `TauCeti.NumberField.classNumber_le_sum_Ioc_zeta_pow_of_minkowskiClassBound_le`:
  the class-number lemma for any admissible norm bound `b` and for `b ≥ minkowskiClassBound K`.
* `TauCeti.NumberField.classNumber_le_div_factorial_mul_log_add_pow`:
  `h_K ≤ (b / (n - 1)!) (log b + n - 1) ^ (n - 1)` for every admissible `b`.
* `TauCeti.NumberField.classNumber_le_bordelles_of_le`,
  `TauCeti.NumberField.classNumber_le_bordelles`: Bordellès' regulator-free class-number bounds.

## References

* O. Bordellès, *Explicit upper bounds for the average order of `d_n(m)` and application to class
  number*, J. Inequal. Pure Appl. Math. 3 (2002), Art. 38, Lemma 1.1 and Theorem 5.3.
* O. Bordellès, *An explicit Mertens' type inequality for arithmetic progressions*, J. Inequal.
  Pure Appl. Math. 7 (2006), Art. 56, Lemma 1.1.
-/

public section

open Finset Module
open scoped ArithmeticFunction.zeta NumberField nonZeroDivisors

namespace TauCeti.NumberField

/-! ### The class-number lemma for arbitrary admissible bounds -/

/-- **The class-number lemma in divisor-sum form** (Bordellès 2006, Lemma 1.1). For every real `b`
admissible for `K` (every ideal class contains a nonzero integral ideal of norm at most `b`),
`h_K ≤ ∑_{1 ≤ m ≤ b} (ζ ^ [K : ℚ]) m`. -/
theorem classNumber_le_sum_Ioc_zeta_pow (K : Type*) [Field K] [NumberField K] {b : ℝ}
    (hb : ∀ C : ClassGroup (𝓞 K),
      ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ b) :
    _root_.NumberField.classNumber K ≤
      ∑ m ∈ Ioc 0 ⌊b⌋₊, (ArithmeticFunction.zeta ^ finrank ℚ K : ArithmeticFunction ℕ) m :=
  (classNumber_le_card_idealsLE_of_forall_exists K hb).trans
    (TauCeti.card_idealsLE_le_sum_Ioc_zeta_pow K b)

/-- **The class-number divisor-sum lemma above the Minkowski bound.** For every real
`b ≥ minkowskiClassBound K` (in particular `b = minkowskiClassBound K` or `b = √|d_K|`),
`h_K ≤ ∑_{1 ≤ m ≤ b} (ζ ^ [K : ℚ]) m`. -/
theorem classNumber_le_sum_Ioc_zeta_pow_of_minkowskiClassBound_le (K : Type*) [Field K]
    [NumberField K] {b : ℝ} (hb : minkowskiClassBound K ≤ b) :
    _root_.NumberField.classNumber K ≤
      ∑ m ∈ Ioc 0 ⌊b⌋₊, (ArithmeticFunction.zeta ^ finrank ℚ K : ArithmeticFunction ℕ) m :=
  (classNumber_le_card_idealsLE K hb).trans (TauCeti.card_idealsLE_le_sum_Ioc_zeta_pow K b)

/-- **Nicolas–Tenenbaum class-number bound.** For every real `b` admissible for `K`,
`h_K ≤ (b / (n - 1)!) (log b + n - 1) ^ (n - 1)`, where `n = [K : ℚ]`. -/
theorem classNumber_le_div_factorial_mul_log_add_pow (K : Type*) [Field K] [NumberField K]
    {b : ℝ}
    (hb : ∀ C : ClassGroup (𝓞 K),
      ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ b) :
    (_root_.NumberField.classNumber K : ℝ) ≤
      b / ((finrank ℚ K - 1).factorial : ℝ) *
        (Real.log b + (finrank ℚ K - 1 : ℕ)) ^ (finrank ℚ K - 1) := by
  have hb1 : 1 ≤ b := one_le_of_forall_exists_ideal_absNorm_le K hb
  have hsucc : finrank ℚ K = (finrank ℚ K - 1) + 1 := (Nat.sub_add_cancel Module.finrank_pos).symm
  calc
    (_root_.NumberField.classNumber K : ℝ)
        ≤ ∑ m ∈ Ioc 0 ⌊b⌋₊,
            (((ArithmeticFunction.zeta ^ finrank ℚ K : ArithmeticFunction ℕ) m : ℕ) : ℝ) := by
      exact_mod_cast classNumber_le_sum_Ioc_zeta_pow K hb
    _ = ∑ m ∈ Ioc 0 ⌊b⌋₊,
          (((ArithmeticFunction.zeta ^ ((finrank ℚ K - 1) + 1) : ArithmeticFunction ℕ) m : ℕ) :
            ℝ) := by
      rw [← hsucc]
    _ ≤ b / ((finrank ℚ K - 1).factorial : ℝ) *
          (Real.log b + (finrank ℚ K - 1 : ℕ)) ^ (finrank ℚ K - 1) :=
      ArithmeticFunction.sum_Ioc_zeta_pow_le_div_factorial_mul_log_add_pow (finrank ℚ K - 1) hb1

/-! ### Bordellès' regulator-free class-number bounds -/

/-- **Bordellès' general regulator-free class-number bound** (Bordellès 2002, Theorem 5.3). For
every number field `K` of degree `n = [K : ℚ]` and every real `a` with
`2 (n - 1) / log |discr K| ≤ a`,
`h_K ≤ ((a + 1) / 2) ^ (n - 1) / (n - 1)! * √|discr K| * (log |discr K|) ^ (n - 1)`. -/
theorem classNumber_le_bordelles_of_le (K : Type*) [Field K] [NumberField K] {a : ℝ}
    (ha : 2 * ((finrank ℚ K : ℝ) - 1) / Real.log |(_root_.NumberField.discr K : ℝ)| ≤ a) :
    (_root_.NumberField.classNumber K : ℝ) ≤
      ((a + 1) / 2) ^ (finrank ℚ K - 1) / ((finrank ℚ K - 1).factorial : ℝ) *
        Real.sqrt |(_root_.NumberField.discr K : ℝ)| *
        Real.log |(_root_.NumberField.discr K : ℝ)| ^ (finrank ℚ K - 1) := by
  have hadm : ∀ C : ClassGroup (𝓞 K),
      ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ Real.sqrt |(_root_.NumberField.discr K : ℝ)| := by
    intro C
    obtain ⟨I, hI, hle⟩ := C.exists_ideal_of_absNorm_le_minkowskiClassBound
    exact ⟨I, hI, hle.trans (minkowskiClassBound_le_sqrt_abs_discr K)⟩
  have hnt := classNumber_le_div_factorial_mul_log_add_pow K hadm
  by_cases hn : 2 ≤ finrank ℚ K
  · have hlog_pos : 0 < Real.log |(_root_.NumberField.discr K : ℝ)| := by
      have h := two_mul_finrank_sub_one_div_three_lt_log_abs_discr K hn
      have hn2 : (2 : ℝ) ≤ finrank ℚ K := by exact_mod_cast hn
      linarith
    have hlog_sqrt :
        Real.log (Real.sqrt |(_root_.NumberField.discr K : ℝ)|) =
          Real.log |(_root_.NumberField.discr K : ℝ)| / 2 := Real.log_sqrt (abs_nonneg _)
    have hbase : Real.log (Real.sqrt |(_root_.NumberField.discr K : ℝ)|) +
        (finrank ℚ K - 1 : ℕ) ≤
        (a + 1) / 2 * Real.log |(_root_.NumberField.discr K : ℝ)| := by
      rw [hlog_sqrt, Nat.cast_sub (by omega : 1 ≤ finrank ℚ K), Nat.cast_one]
      have hmul := (div_le_iff₀ hlog_pos).mp ha
      linarith
    have hbase_nn : 0 ≤ Real.log (Real.sqrt |(_root_.NumberField.discr K : ℝ)|) +
        (finrank ℚ K - 1 : ℕ) := by
      rw [hlog_sqrt]
      positivity
    calc
      (_root_.NumberField.classNumber K : ℝ)
          ≤ Real.sqrt |(_root_.NumberField.discr K : ℝ)| / ((finrank ℚ K - 1).factorial : ℝ) *
              (Real.log (Real.sqrt |(_root_.NumberField.discr K : ℝ)|) +
                (finrank ℚ K - 1 : ℕ)) ^ (finrank ℚ K - 1) := hnt
      _ ≤ Real.sqrt |(_root_.NumberField.discr K : ℝ)| / ((finrank ℚ K - 1).factorial : ℝ) *
            ((a + 1) / 2 * Real.log |(_root_.NumberField.discr K : ℝ)|) ^ (finrank ℚ K - 1) := by
        gcongr
      _ = ((a + 1) / 2) ^ (finrank ℚ K - 1) / ((finrank ℚ K - 1).factorial : ℝ) *
            Real.sqrt |(_root_.NumberField.discr K : ℝ)| *
            Real.log |(_root_.NumberField.discr K : ℝ)| ^ (finrank ℚ K - 1) := by
        rw [mul_pow]
        ring
  · have h1 : finrank ℚ K = 1 := by
      have := Module.finrank_pos (R := ℚ) (M := K)
      omega
    simpa [h1] using hnt

/-- **Bordellès' regulator-free class-number bound** (Bordellès 2002, Theorem 5.3). For every
number field `K` of degree `n = [K : ℚ]` and discriminant `d_K`,
`h_K ≤ (2 ^ (n - 1) / (n - 1)!) √|d_K| (log |d_K|) ^ (n - 1)`. -/
theorem classNumber_le_bordelles (K : Type*) [Field K] [NumberField K] :
    (_root_.NumberField.classNumber K : ℝ) ≤
      2 ^ (finrank ℚ K - 1) / ((finrank ℚ K - 1).factorial : ℝ) *
        Real.sqrt |(_root_.NumberField.discr K : ℝ)| *
        Real.log |(_root_.NumberField.discr K : ℝ)| ^ (finrank ℚ K - 1) := by
  have ha : 2 * ((finrank ℚ K : ℝ) - 1) / Real.log |(_root_.NumberField.discr K : ℝ)| ≤ 3 := by
    by_cases hn : 2 ≤ finrank ℚ K
    · have hlog_pos : 0 < Real.log |(_root_.NumberField.discr K : ℝ)| := by
        have h := two_mul_finrank_sub_one_div_three_lt_log_abs_discr K hn
        have hn2 : (2 : ℝ) ≤ finrank ℚ K := by exact_mod_cast hn
        linarith
      rw [div_le_iff₀ hlog_pos]
      linarith [two_mul_finrank_sub_one_div_three_lt_log_abs_discr K hn]
    · have h1 : finrank ℚ K = 1 := by
        have := Module.finrank_pos (R := ℚ) (M := K)
        omega
      rw [h1]
      norm_num
  have h3 : ((3 : ℝ) + 1) / 2 = 2 := by norm_num
  have h := classNumber_le_bordelles_of_le K ha
  rwa [h3] at h

end TauCeti.NumberField
