/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Rank matching at the level prime of a theta lift

The full column rank has level factor `(T^k - 1)^f`, where `k` is the source rank and `f`
is the degree of the totally real field. Matching just its leading term `T^(f * k)`
determines the left endpoint of the prime search. A prime `T` in the resulting relative window
preserves rank matching up to a constant: the normalized full rank lies in `[1/2, exp 1]` once
`2 * f ≤ T^k`, and after removing the old forms the normalized new rank lies in `[3/8, exp 1]`
once `4 * f + 1 ≤ T`. Each endpoint is also available on its own, with only the hypotheses it
needs.

The level normalization and the full-rank dimension factor `(T^k - 1)^f` are those in Levent
Alpöge's Riemann hypothesis formalization
(`Formalism.MainNotions.StandardLattice.VandermondeCountExplicit` and
`GlobalTheory.Mem.Vol.trueDsig`).
-/

public section

namespace TauCeti.ThetaLift

/-- The target level for a word, obtained by matching the leading term of its full rank.
For target rank `D`, leading source coefficient `d` and redundancy parameter `Γ`, the
normalized dimension ratio `q` is `D / (d * Γ^2)`. -/
noncomputable def rankMatchingLevel (f k : ℕ) (q : ℝ) : ℝ :=
  q ^ (1 / ((f * k : ℕ) : ℝ))

/-- The rank-matching level is the real power `q ^ (1 / (f * k))`. When `0 < f * k` and
`0 ≤ q` this is the nonnegative `(f * k)`-th root of `q` (`rankMatchingLevel_pow_mul`,
`eq_rankMatchingLevel_iff`). -/
theorem rankMatchingLevel_def (f k : ℕ) (q : ℝ) :
    rankMatchingLevel f k q = q ^ (1 / ((f * k : ℕ) : ℝ)) := (rfl)

/-- The target level is positive for a positive dimension ratio. -/
theorem rankMatchingLevel_pos (f k : ℕ) {q : ℝ} (hq : 0 < q) :
    0 < rankMatchingLevel f k q := by
  rw [rankMatchingLevel_def]
  exact Real.rpow_pos_of_pos hq _

/-- The logarithm of the target level is the logarithm of the dimension ratio divided by the
degree `f * k` of the leading rank factor. -/
theorem log_rankMatchingLevel (f k : ℕ) {q : ℝ} (hq : 0 < q) :
    Real.log (rankMatchingLevel f k q) = Real.log q / ((f * k : ℕ) : ℝ) := by
  rw [rankMatchingLevel_def, Real.log_rpow hq, one_div, inv_mul_eq_div]

/-- Raising the target level to the degree of the leading rank factor gives back the
normalized dimension ratio. -/
@[simp]
theorem rankMatchingLevel_pow_mul {f k : ℕ} (hf : 0 < f) (hk : 0 < k) {q : ℝ} (hq : 0 ≤ q) :
    rankMatchingLevel f k q ^ (f * k) = q := by
  rw [rankMatchingLevel_def, one_div]
  exact Real.rpow_inv_natCast_pow hq (Nat.mul_pos hf hk).ne'

/-- When the leading rank factor has degree `f * k = 0`, the rank-matching level is `1`. -/
theorem rankMatchingLevel_of_mul_eq_zero {f k : ℕ} (h : f * k = 0) (q : ℝ) :
    rankMatchingLevel f k q = 1 := by
  simp [rankMatchingLevel_def, h]

/-- The rank-matching level is the unique nonnegative level whose leading power matches the
normalized dimension ratio. -/
theorem eq_rankMatchingLevel_iff {f k : ℕ} (hf : 0 < f) (hk : 0 < k) {q T : ℝ} (hq : 0 ≤ q)
    (hT : 0 ≤ T) : T = rankMatchingLevel f k q ↔ T ^ (f * k) = q := by
  constructor
  · rintro rfl
    exact rankMatchingLevel_pow_mul hf hk hq
  · intro h
    rw [rankMatchingLevel_def, ← h, one_div]
    exact (Real.pow_rpow_inv_natCast hT (Nat.mul_pos hf hk).ne').symm

/-- Bernoulli's inequality for `1 - x⁻¹`: if `f ≤ c * x` with `1 ≤ x`, then the `f`-th power
loses at most `c`. -/
private theorem one_sub_le_one_sub_inv_pow {f : ℕ} {x c : ℝ} (hx : 1 ≤ x)
    (hfc : (f : ℝ) ≤ c * x) : 1 - c ≤ (1 - x⁻¹) ^ f := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hloss : (f : ℝ) * x⁻¹ ≤ c := by
    rwa [← div_eq_mul_inv, div_le_iff₀ hx₀]
  have hinv : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
  rw [sub_eq_add_neg 1 x⁻¹]
  exact (by linarith : 1 - c ≤ 1 + f * -x⁻¹).trans (one_add_mul_le_pow (by linarith) f)

/-- A size bound `2 * f ≤ T ^ k` with `0 < f` forces a positive source rank `k`. -/
private theorem pos_of_two_mul_le_pow {f k : ℕ} {T : ℝ} (hf : 0 < f)
    (hT : 2 * (f : ℝ) ≤ T ^ k) : 0 < k := by
  refine Nat.pos_of_ne_zero fun hk ↦ ?_
  have hf₁ : (1 : ℝ) ≤ f := by exact_mod_cast hf
  rw [hk, pow_zero] at hT
  linarith

/-- For a level sufficiently large relative to the field degree, the fraction of the full
rank that survives passage to the new space is between `3/4` and `1`. -/
theorem newRankFactor_mem_Icc {f : ℕ} {T : ℝ} (hT : 4 * f + 1 ≤ T) :
    ((T - 2) / (T - 1)) ^ f ∈ Set.Icc (3 / 4 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · norm_num
  have hf₁ : (1 : ℝ) ≤ f := by exact_mod_cast hf
  have hT₁ : 0 < T - 1 := by linarith
  have he : (T - 2) / (T - 1) = 1 - (T - 1)⁻¹ := by field_simp; ring
  rw [he]
  refine ⟨?_, ?_⟩
  · have h := one_sub_le_one_sub_inv_pow (f := f) (c := 1 / 4) (by linarith : (1 : ℝ) ≤ T - 1)
      (by linarith)
    linarith
  · exact pow_le_one₀ (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ (by linarith))
      (by have := inv_nonneg.mpr hT₁.le; linarith)

/-- At a level at least the target, with `2 * f ≤ T^k`, the normalized full rank is at least
`1/2`. -/
theorem one_half_le_normalizedFullRank_of_rankMatchingLevel_le {f k : ℕ} (hf : 0 < f)
    {q T : ℝ} (hq : 0 < q) (hT : 2 * f ≤ T ^ k) (hlevel : rankMatchingLevel f k q ≤ T) :
    1 / 2 ≤ (T ^ k - 1) ^ f / q := by
  have hf₁ : (1 : ℝ) ≤ f := by exact_mod_cast hf
  have hTk₁ : 1 ≤ T ^ k := by linarith
  have hk := pos_of_two_mul_le_pow hf hT
  have htarget := rankMatchingLevel_pos f k hq
  have hqle : q ≤ T ^ (f * k) :=
    rankMatchingLevel_pow_mul hf hk hq.le ▸ pow_le_pow_left₀ htarget.le hlevel (f * k)
  have he : T ^ k - 1 = T ^ k * (1 - (T ^ k)⁻¹) := by
    field_simp
  have hber := one_sub_le_one_sub_inv_pow (f := f) (c := 1 / 2) hTk₁ (by linarith)
  rw [le_div_iff₀ hq, he, mul_pow, ← pow_mul, Nat.mul_comm k f]
  calc
    _ ≤ T ^ (f * k) * (1 / 2) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (htarget.le.trans hlevel) _)

/-- At a level `1 ≤ T` at most the relative enlargement `(1 + 1/(f*k))` of the target, the
normalized full rank is at most `exp 1`. -/
theorem normalizedFullRank_le_exp_one_of_le_rankMatchingLevel {f k : ℕ} (hf : 0 < f)
    {q T : ℝ} (hT : 1 ≤ T)
    (hwindow : T ≤ (1 + ((f * k : ℕ) : ℝ)⁻¹) * rankMatchingLevel f k q) :
    (T ^ k - 1) ^ f / q ≤ Real.exp 1 := by
  have hTk₁ : 1 ≤ T ^ k := one_le_pow₀ hT
  rcases le_or_gt q 0 with hq | hq
  · -- For `q ≤ 0` the normalized full rank is nonpositive.
    exact (div_nonpos_of_nonneg_of_nonpos (pow_nonneg (sub_nonneg.2 hTk₁) f) hq).trans
      (Real.exp_pos 1).le
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- For `k = 0` the full rank `(T ^ 0 - 1) ^ f` is zero.
    rw [pow_zero, sub_self, zero_pow hf.ne', zero_div]
    exact (Real.exp_pos 1).le
  rw [div_le_iff₀ hq]
  calc
    _ ≤ (T ^ k) ^ f := pow_le_pow_left₀ (by linarith) (by linarith) f
    _ = T ^ (f * k) := by rw [← pow_mul, Nat.mul_comm k f]
    _ ≤ ((1 + ((f * k : ℕ) : ℝ)⁻¹) * rankMatchingLevel f k q) ^ (f * k) :=
      pow_le_pow_left₀ (by linarith) hwindow _
    _ ≤ _ := by
      rw [mul_pow, rankMatchingLevel_pow_mul hf hk hq.le]
      exact mul_le_mul_of_nonneg_right Real.one_add_inv_pow_le_exp hq.le

/-- A level `T` between the target and its relative enlargement by `1 + 1/(f*k)`, with
`2 * f ≤ T^k`, gives a normalized full rank in `[1/2, exp 1]`. A weak lower endpoint suffices
for the rank estimate. -/
theorem normalizedFullRank_mem_Icc_of_rankMatchingLevel {f k : ℕ} (hf : 0 < f)
    {q T : ℝ} (hq : 0 < q) (hT : 2 * f ≤ T ^ k)
    (hlevel : rankMatchingLevel f k q ≤ T)
    (hwindow : T ≤ (1 + ((f * k : ℕ) : ℝ)⁻¹) * rankMatchingLevel f k q) :
    (T ^ k - 1) ^ f / q ∈ Set.Icc (1 / 2 : ℝ) (Real.exp 1) := by
  have hf₁ : (1 : ℝ) ≤ f := by exact_mod_cast hf
  have hk := pos_of_two_mul_le_pow hf hT
  have hT₁ : 1 ≤ T := by
    by_contra! h
    have : T ^ k < 1 := pow_lt_one₀ ((rankMatchingLevel_pos f k hq).le.trans hlevel) h hk.ne'
    linarith
  exact ⟨one_half_le_normalizedFullRank_of_rankMatchingLevel_le hf hq hT hlevel,
    normalizedFullRank_le_exp_one_of_le_rankMatchingLevel hf hT₁ hwindow⟩

/-- At a level at least the target, with `4 * f + 1 ≤ T`, the normalized new rank is at least
`3/8`. -/
theorem three_eighths_le_normalizedNewRank_of_rankMatchingLevel_le {f k : ℕ} (hf : 0 < f)
    (hk : 0 < k) {q T : ℝ} (hq : 0 < q) (hT : 4 * f + 1 ≤ T)
    (hlevel : rankMatchingLevel f k q ≤ T) :
    3 / 8 ≤ (T ^ k - 1) ^ f * ((T - 2) / (T - 1)) ^ f / q := by
  have hT₁ : 1 < T := by
    have : (1 : ℝ) ≤ f := by exact_mod_cast hf
    linarith
  have hTk : 2 * (f : ℝ) ≤ T ^ k := (by linarith : 2 * (f : ℝ) ≤ T).trans
    (le_self_pow₀ hT₁.le hk.ne')
  have hl := one_half_le_normalizedFullRank_of_rankMatchingLevel_le hf hq hTk hlevel
  have hnl := (newRankFactor_mem_Icc hT).1
  rw [mul_div_right_comm]
  calc
    (3 / 8 : ℝ) = (1 / 2) * (3 / 4) := by norm_num
    _ ≤ _ := mul_le_mul hl hnl (by norm_num) (by linarith)

/-- At a level `2 ≤ T` at most the relative enlargement `(1 + 1/(f*k))` of the target, the
normalized new rank is at most `exp 1`. -/
theorem normalizedNewRank_le_exp_one_of_le_rankMatchingLevel {f k : ℕ}
    {q T : ℝ} (hT : 2 ≤ T)
    (hwindow : T ≤ (1 + ((f * k : ℕ) : ℝ)⁻¹) * rankMatchingLevel f k q) :
    (T ^ k - 1) ^ f * ((T - 2) / (T - 1)) ^ f / q ≤ Real.exp 1 := by
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · -- For `f = 0` the window reads `T ≤ 1`, which contradicts `2 ≤ T`.
    rw [rankMatchingLevel_of_mul_eq_zero (zero_mul k)] at hwindow
    simp only [zero_mul, Nat.cast_zero, inv_zero, add_zero, mul_one] at hwindow
    linarith
  have hT₁ : 0 < T - 1 := by linarith
  have hfac₀ : 0 ≤ (T - 2) / (T - 1) := div_nonneg (by linarith) hT₁.le
  have hfull₀ : 0 ≤ (T ^ k - 1) ^ f :=
    pow_nonneg (sub_nonneg.2 (one_le_pow₀ (by linarith : (1 : ℝ) ≤ T))) f
  rcases le_or_gt q 0 with hq | hq
  · -- For `q ≤ 0` the normalized new rank is nonpositive.
    exact (div_nonpos_of_nonneg_of_nonpos (mul_nonneg hfull₀ (pow_nonneg hfac₀ f)) hq).trans
      (Real.exp_pos 1).le
  have hu := normalizedFullRank_le_exp_one_of_le_rankMatchingLevel hf (by linarith) hwindow
  have hfac : ((T - 2) / (T - 1)) ^ f ≤ 1 :=
    pow_le_one₀ hfac₀ ((div_le_one hT₁).2 (by linarith))
  have hfull : 0 ≤ (T ^ k - 1) ^ f / q := div_nonneg hfull₀ hq.le
  rw [mul_div_right_comm]
  exact (mul_le_of_le_one_right hfull hfac).trans hu

/-- The new rank in the same window is between `3/8` and `exp 1` times the matched rank,
provided `4 * f + 1 ≤ T`. -/
theorem normalizedNewRank_mem_Icc_of_rankMatchingLevel {f k : ℕ} (hf : 0 < f)
    {q T : ℝ} (hq : 0 < q) (hT : 4 * f + 1 ≤ T)
    (hlevel : rankMatchingLevel f k q ≤ T)
    (hwindow : T ≤ (1 + ((f * k : ℕ) : ℝ)⁻¹) * rankMatchingLevel f k q) :
    (T ^ k - 1) ^ f * ((T - 2) / (T - 1)) ^ f / q ∈ Set.Icc (3 / 8 : ℝ) (Real.exp 1) := by
  have hf₁ : (1 : ℝ) ≤ f := by exact_mod_cast hf
  have hT₁ : 1 < T := by linarith
  have hk : 0 < k := by
    refine Nat.pos_of_ne_zero fun hk ↦ hT₁.not_ge ?_
    subst hk
    rw [rankMatchingLevel_of_mul_eq_zero (mul_zero f)] at hwindow
    simpa only [mul_zero, Nat.cast_zero, inv_zero, add_zero, mul_one] using hwindow
  exact ⟨three_eighths_le_normalizedNewRank_of_rankMatchingLevel_le hf hk hq hT hlevel,
    normalizedNewRank_le_exp_one_of_le_rankMatchingLevel (by linarith) hwindow⟩

end TauCeti.ThetaLift
