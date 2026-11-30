/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Subadditive
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Subadditive
import TauCeti.Analysis.SpecialFunctions.Log.SumLogDiv.Sq

/-!
# Worked examples: Fekete's lemma with an error term

Three sequences test the hypotheses of `TauCeti.tendsto_div_of_superadditive_error`.

* `a n = ⌊n / 3⌋` for `n ≠ 4` and `a 4 = 0` is superadditive on the pairs with `n ≤ 2 m` and
  `m ≤ 2 n`, so the theorem applies with the error `f = 0`. It is not superadditive, as
  `a 4 < a 1 + a 3`, so Fekete's lemma (`Subadditive.tendsto_lim`, for `-a`) does not apply. Its
  limit `1 / 3` is the largest value of `a n / n`.
* `a n = n μ + C log (n + 1)` with `C > 0` is not superadditive either. The theorem applies with
  the error `f k = C log (k + 1)`, and `a n / n` tends to `μ`.
* `a n = -n log n` satisfies the inequality for all pairs with the error `f k = k log 2`, and
  every admissible error is at least `k log 2` at the splits of an even `k` into equal parts.
  Here `a n / n` is bounded above and tends to `-∞`, so no nondecreasing admissible error has
  `∑ₖ f k / k ^ 2 < ∞`: the summability hypothesis cannot be dropped.
-/

public section

open Filter Topology Real

namespace TauCeti.SuperadditiveErrorExamples

/-! ## Superadditivity on comparable pairs only -/

/-- The sequence `⌊n / 3⌋`, lowered to `0` at `n = 4`. -/
def floorThird (n : ℕ) : ℝ := if n = 4 then 0 else ((n / 3 : ℕ) : ℝ)

/-- `floorThird` is superadditive on the pairs with `n ≤ 2 m` and `m ≤ 2 n`. -/
theorem floorThird_add_le {n m : ℕ} (hnm : n ≤ 2 * m) (hmn : m ≤ 2 * n) :
    floorThird n + floorThird m ≤ floorThird (n + m) := by
  simp only [floorThird]
  split_ifs <;> norm_cast <;> omega

/-- `floorThird n / n` is at most `1 / 3`. -/
theorem floorThird_div_le (n : ℕ) : floorThird n / n ≤ 1 / 3 := by
  have h : floorThird n ≤ n / 3 := by
    simp only [floorThird]
    split_ifs
    · positivity
    · rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self n 3
  exact div_le_of_le_mul₀ (Nat.cast_nonneg n) (by norm_num) (by linarith)

/-- `floorThird` is not superadditive: the pair `(1, 3)` is not comparable. -/
example : ¬Subadditive fun n ↦ -floorThird n := fun h ↦ by
  have := h 1 3
  norm_num [floorThird] at this

/-- The theorem applies with the error `0`. -/
example : ∃ L, Tendsto (fun n : ℕ ↦ floorThird n / n) atTop (𝓝 L) :=
  tendsto_div_of_superadditive_error (f := 0) (n₀ := 0) monotone_const (by simp)
    (fun n m _ _ hnm hmn ↦ by simpa using floorThird_add_le hnm hmn)
    ⟨1 / 3, by rintro _ ⟨n, rfl⟩; exact floorThird_div_le n⟩

/-- The limit is `1 / 3`. -/
example : Tendsto (fun n : ℕ ↦ floorThird n / n) atTop (𝓝 (1 / 3)) := by
  have hlow : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) - 1 / n) atTop (𝓝 (1 / 3)) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall floorThird_div_le)
  filter_upwards [eventually_gt_atTop 4] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h : (n : ℝ) ≤ 3 * ((n / 3 : ℕ) : ℝ) + 3 := by
    exact_mod_cast (by omega : n ≤ 3 * (n / 3) + 3)
  have h4 : n ≠ 4 := by omega
  simp only [floorThird, h4, ↓reduceIte]
  rw [le_div_iff₀ hn0]
  field_simp
  linarith

/-- The limit `1 / 3` is the largest value of `floorThird n / n`. -/
example : IsGreatest (Set.range fun n : ℕ ↦ floorThird n / n) (1 / 3) :=
  ⟨⟨3, by norm_num [floorThird]⟩, by rintro _ ⟨n, rfl⟩; exact floorThird_div_le n⟩

/-! ## A logarithmic error -/

/-- The sequence `n μ + C log (n + 1)`. -/
noncomputable def linearAddLog (μ C : ℝ) (n : ℕ) : ℝ := n * μ + C * log (n + 1)

/-- For `C ≥ 0`, the sequence `linearAddLog μ C` satisfies the inequality of the theorem for all
pairs, with the error `C log (k + 1)`. -/
theorem linearAddLog_add_sub_le (μ : ℝ) {C : ℝ} (hC : 0 ≤ C) (n m : ℕ) :
    linearAddLog μ C n + linearAddLog μ C m - C * log ((n + m : ℕ) + 1) ≤
      linearAddLog μ C (n + m) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h2 : log (((n : ℝ) + m + 1) ^ 2) = 2 * log (n + m + 1) := by simp
  have h : log (n + 1) + log (m + 1) ≤ 2 * log (n + m + 1) := by
    rw [← log_mul (by positivity) (by positivity), ← h2]
    exact log_le_log (by positivity) (by nlinarith [mul_nonneg hn hm])
  simp only [linearAddLog]
  push_cast
  linarith [mul_le_mul_of_nonneg_left h hC]

/-- The error `C log (k + 1)` is summable against `k⁻²`. -/
theorem summable_mul_log_add_one_div_sq (C : ℝ) :
    Summable fun k : ℕ ↦ C * log (k + 1) / (k : ℝ) ^ 2 := by
  have h : Summable fun k : ℕ ↦ log (k + 1) / (k : ℝ) ^ 2 := by
    refine .of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
      (summable_log_div_sq.add ((summable_one_div_nat_pow.2 one_lt_two).mul_left (log 2)))
    · have : 0 ≤ log ((k : ℝ) + 1) := log_nonneg (by simp)
      positivity
    · rcases k.eq_zero_or_pos with rfl | hk
      · simp
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have hlog : log ((k : ℝ) + 1) ≤ log k + log 2 := by
          rw [← log_mul (by positivity) two_ne_zero]
          exact log_le_log (by positivity) (by linarith)
        calc log ((k : ℝ) + 1) / (k : ℝ) ^ 2 ≤ (log k + log 2) / (k : ℝ) ^ 2 := by gcongr
          _ = log k / (k : ℝ) ^ 2 + log 2 * (1 / (k : ℝ) ^ 2) := by ring
  simpa [mul_div_assoc] using h.mul_left C

/-- `linearAddLog μ C n / n` tends to `μ`. -/
theorem tendsto_linearAddLog_div (μ C : ℝ) :
    Tendsto (fun n : ℕ ↦ linearAddLog μ C n / n) atTop (𝓝 μ) := by
  have hlog : Tendsto (fun n : ℕ ↦ log (n + 1) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have h := (hlog.const_mul C).const_add μ
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp only [linearAddLog]
  field_simp

/-- The theorem applies with the error `C log (k + 1)`. -/
example (μ : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ L, Tendsto (fun n : ℕ ↦ linearAddLog μ C n / n) atTop (𝓝 L) :=
  tendsto_div_of_superadditive_error (f := fun k ↦ C * log (k + 1)) (n₀ := 0)
    (fun j k hjk ↦ mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by gcongr)) hC)
    (summable_mul_log_add_one_div_sq C) (fun n m _ _ _ _ ↦ linearAddLog_add_sub_le μ hC n m)
    (tendsto_linearAddLog_div μ C).bddAbove_range

/-- For `C > 0` the sequence is not superadditive: `a 2 < a 1 + a 1`, as `log 3 < 2 log 2`. -/
example (μ : ℝ) {C : ℝ} (hC : 0 < C) :
    ¬Subadditive fun n ↦ -linearAddLog μ C n := fun h ↦ by
  have h11 := h 1 1
  have h2 : log ((2 : ℝ) ^ 2) = 2 * log 2 := by simp
  have hlog : log 3 < 2 * log 2 := h2 ▸ log_lt_log (by norm_num) (by norm_num)
  simp only [linearAddLog] at h11
  norm_num at h11
  nlinarith [mul_lt_mul_of_pos_left hlog hC]

/-! ## The summability of the error cannot be dropped -/

/-- The sequence `-n log n` satisfies the inequality of the theorem for all pairs, with the error
`k log 2`. -/
example (n m : ℕ) :
    negMulLog n + negMulLog m - (n + m : ℕ) * log 2 ≤ negMulLog (n + m : ℕ) := by
  have h := concaveOn_negMulLog.2 (Nat.cast_nonneg n) (Nat.cast_nonneg m)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have e := negMulLog_mul 2 ((1 / 2 : ℝ) * n + (1 / 2 : ℝ) * m)
  rw [show (2 : ℝ) * ((1 / 2 : ℝ) * n + (1 / 2 : ℝ) * m) = n + m by ring] at e
  have h2 : negMulLog (2 : ℝ) = -2 * log 2 := by rw [negMulLog]
  simp only [smul_eq_mul] at h
  push_cast
  rw [e, h2]
  linarith

/-- The error `k log 2` is not summable against `k⁻²`. -/
example : ¬Summable fun k : ℕ ↦ k * log 2 / (k : ℝ) ^ 2 := by
  have h : (fun k : ℕ ↦ k * log 2 / (k : ℝ) ^ 2) = fun k : ℕ ↦ log 2 * (k : ℝ)⁻¹ := by
    ext k
    rcases eq_or_ne (k : ℝ) 0 with hk | hk
    · simp [hk]
    · field_simp
  rw [h, summable_mul_left_iff (log_pos one_lt_two).ne']
  exact not_summable_natCast_inv

/-- Every error admissible for `-n log n` is at least `k log 2` at the splits into equal
parts. -/
example {f : ℕ → ℝ} {n₀ : ℕ}
    (ha : ∀ n m, n₀ ≤ n → n₀ ≤ m → n ≤ 2 * m → m ≤ 2 * n →
      negMulLog n + negMulLog m - f (n + m) ≤ negMulLog (n + m : ℕ))
    {n : ℕ} (hn : n₀ ≤ n) : (n + n : ℕ) * log 2 ≤ f (n + n) := by
  have h := ha n n hn hn (by omega) (by omega)
  have e := negMulLog_mul 2 (n : ℝ)
  have h2 : negMulLog (2 : ℝ) = -2 * log 2 := by rw [negMulLog]
  rw [two_mul, h2] at e
  push_cast at h ⊢
  rw [e] at h
  linarith

/-- `-n log n / n` tends to `-∞`. -/
theorem tendsto_negMulLog_div : Tendsto (fun n : ℕ ↦ negMulLog n / n) atTop atBot := by
  have h : Tendsto (fun n : ℕ ↦ -log n) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [negMulLog]
  field_simp

/-- No nondecreasing error admissible for `-n log n` is summable against `k⁻²`: otherwise
`TauCeti.tendsto_div_of_superadditive_error` would give `-log n` a finite limit. -/
example {f : ℕ → ℝ} {n₀ : ℕ} (hf : Monotone f)
    (ha : ∀ n m, n₀ ≤ n → n₀ ≤ m → n ≤ 2 * m → m ≤ 2 * n →
      negMulLog n + negMulLog m - f (n + m) ≤ negMulLog (n + m : ℕ)) :
    ¬Summable fun k : ℕ ↦ f k / (k : ℝ) ^ 2 := fun hs ↦ by
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ negMulLog n / n) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    have : 0 ≤ (n : ℝ) * log n := mul_nonneg (Nat.cast_nonneg n) (log_natCast_nonneg n)
    exact div_nonpos_of_nonpos_of_nonneg (by rw [negMulLog]; linarith) (Nat.cast_nonneg n)⟩
  obtain ⟨L, hL⟩ :=
    tendsto_div_of_superadditive_error (a := fun n : ℕ ↦ negMulLog n) hf hs ha hbdd
  exact not_tendsto_nhds_of_tendsto_atBot tendsto_negMulLog_div L hL

end TauCeti.SuperadditiveErrorExamples
