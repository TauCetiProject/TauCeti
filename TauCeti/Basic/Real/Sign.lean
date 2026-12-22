/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Set.Card

/-!
# Signs of real numbers

For `a < b`, the function `t ↦ (sign (b - t) - sign (a - t)) / 2` is the indicator of the open
interval `(a, b)` with half weight at each endpoint (`Real.sign_sub_sub_sign_sub_div_two`). The
sign itself is bounded by one in absolute value (`Real.abs_sign_le_one`), as are its powers
(`Real.abs_sign_pow_le_one`), with absolute value one away from zero (`Real.abs_sign_of_ne_zero`),
and `|r| sign r = r` (`Real.abs_mul_sign`), while `r sign r = |r|` (`Real.self_mul_sign`).
Multiplying or dividing by a positive number does not change the sign (`Real.sign_mul_of_pos`,
`Real.sign_div_of_pos`).
For a finite family `w` of nonzero reals, `∑ sign wᵢ` is the number of positive `wᵢ` minus
the number of negative ones
(`Real.sum_sign_eq_ncard_pos_sub_ncard_neg`). The same count holds for the `SignType`-valued sign
of a family in any preorder, cast into any additive commutative group with one
(`TauCeti.sum_sign_eq_ncard_pos_sub_ncard_neg`).

The subgradients of `λ |·|` (for `λ ≥ 0`) are computed by
`Real.forall_mul_sub_le_mul_abs_sub_abs_iff`: at `a ≠ 0` the only one is `λ sign a`, and at `0`
they form the interval `[-λ, λ]` (`Real.forall_mul_le_mul_abs_iff`).

For `|x| < c`, the sign of `x` is the count `⌊x / c⌋ + ⌈x / c⌉`
(`TauCeti.floor_add_ceil_div_eq_sign_of_abs_lt`).
-/

public section

open Set

namespace Real

/-- The real sign function is bounded by one in absolute value. -/
theorem abs_sign_le_one (r : ℝ) : |sign r| ≤ 1 := by
  rcases sign_apply_eq r with h | h | h <;> simp [h]

/-- The powers of the real sign function are bounded by one in absolute value. -/
theorem abs_sign_pow_le_one (r : ℝ) (j : ℕ) : |sign r ^ j| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_sign_le_one r)

/-- The real sign of a nonzero number has absolute value one. -/
@[simp]
theorem abs_sign_of_ne_zero {r : ℝ} (hr : r ≠ 0) : |sign r| = 1 := by
  rcases sign_apply_eq_of_ne_zero r hr with h | h <;> simp [h]

/-- A real number is its absolute value times its sign. -/
@[simp]
theorem abs_mul_sign (r : ℝ) : |r| * sign r = r := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [abs_of_neg h, sign_of_neg h]
    ring
  · simp
  · rw [abs_of_pos h, sign_of_pos h, mul_one]

/-- A real number times its sign is its absolute value. -/
@[simp]
theorem self_mul_sign (r : ℝ) : r * sign r = |r| := by
  rcases lt_trichotomy r 0 with h | rfl | h <;>
    simp [sign_of_neg, sign_of_pos, abs_of_neg, abs_of_pos, *]

/-- Multiplying by a positive number does not change the real sign. -/
theorem sign_mul_of_pos {c : ℝ} (hc : 0 < c) (r : ℝ) : sign (c * r) = sign r := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [sign_of_neg h, sign_of_neg (mul_neg_of_pos_of_neg hc h)]
  · rw [mul_zero]
  · rw [sign_of_pos h, sign_of_pos (mul_pos hc h)]

/-- Dividing by a positive number does not change the real sign. -/
theorem sign_div_of_pos {c : ℝ} (hc : 0 < c) (r : ℝ) : sign (r / c) = sign r := by
  rw [div_eq_inv_mul, sign_mul_of_pos (inv_pos.2 hc)]

/-- For a finite family `w` of nonzero reals, `∑ sign wᵢ` is the number of positive `wᵢ` minus
the number of negative ones. -/
theorem sum_sign_eq_ncard_pos_sub_ncard_neg {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, w i ≠ 0) :
    ∑ i, sign (w i) = (({i | 0 < w i}.ncard : ℤ) - {i | w i < 0}.ncard : ℤ) := by
  classical
  rw [ncard_eq_toFinset_card', toFinset_ofPred, Finset.card_filter, ncard_eq_toFinset_card',
    toFinset_ofPred, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases (hw i).lt_or_gt with h | h
  · simp [sign_of_neg h, h, h.not_gt]
  · simp [sign_of_pos h, h, h.not_gt]

end Real

namespace TauCeti

/-- For a finite family `w` in a preorder with zero, `∑ sign wᵢ`, cast into an additive
commutative group with one, is the number of positive `wᵢ` minus the number of negative ones. -/
theorem sum_sign_eq_ncard_pos_sub_ncard_neg {ι α R : Type*} [Fintype ι] [Zero α] [Preorder α]
    [DecidableLT α] [AddCommGroupWithOne R] (w : ι → α) :
    ∑ i, (SignType.sign (w i) : R) = ({i | 0 < w i}.ncard : R) - {i | w i < 0}.ncard := by
  classical
  have h (i : ι) : (SignType.sign (w i) : R) =
      (if 0 < w i then 1 else 0) - (if w i < 0 then 1 else 0) := by
    by_cases hp : 0 < w i
    · simp [sign_pos hp, hp, hp.not_gt]
    · by_cases hn : w i < 0
      · simp [sign_neg hn, hp, hn]
      · simp [sign_apply, hp, hn]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_boole, ncard_eq_toFinset_card',
    toFinset_ofPred]

end TauCeti

namespace Real

/-- The bound `d t ≤ λ |t|` holds for every real `t` iff `|d| ≤ λ`: the subgradients of `λ |·|`
at `0` form the interval `[-λ, λ]`. -/
theorem forall_mul_le_mul_abs_iff {d lam : ℝ} :
    (∀ t : ℝ, d * t ≤ lam * |t|) ↔ |d| ≤ lam := by
  refine ⟨fun H ↦ abs_le.2 ⟨?_, by simpa using H 1⟩, fun h t ↦ ?_⟩
  · have h1 := H (-1)
    simp only [mul_neg, mul_one, abs_neg, abs_one] at h1
    linarith
  · calc d * t ≤ |d| * |t| := (le_abs_self _).trans (abs_mul d t).le
      _ ≤ lam * |t| := by gcongr

/-- For `λ ≥ 0`, the subgradients of `λ |·|` at `a`: the inequality `d (t - a) ≤ λ (|t| - |a|)`
holds for every real `t` iff `d = λ sign a` when `a ≠ 0` and `|d| ≤ λ` when `a = 0`. -/
theorem forall_mul_sub_le_mul_abs_sub_abs_iff {a d lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ t : ℝ, d * (t - a) ≤ lam * (|t| - |a|)) ↔
      (a ≠ 0 → d = lam * Real.sign a) ∧ (a = 0 → |d| ≤ lam) := by
  constructor
  · intro H
    refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
    · -- Test with `t = 0` and `t = 2a`.
      have h0 := H 0
      have h2 := H (2 * a)
      rw [abs_mul, abs_two] at h2
      rcases ha.lt_or_gt with ha' | ha'
      · rw [abs_of_neg ha'] at h0 h2
        have hda : (d + lam) * a = 0 := by simp only [abs_zero] at h0; linarith
        rw [Real.sign_of_neg ha']
        linarith [(mul_eq_zero.1 hda).resolve_right ha]
      · rw [abs_of_pos ha'] at h0 h2
        have hda : (d - lam) * a = 0 := by simp only [abs_zero] at h0; linarith
        rw [Real.sign_of_pos ha']
        linarith [(mul_eq_zero.1 hda).resolve_right ha]
    · subst ha
      exact forall_mul_le_mul_abs_iff.1 fun t ↦ by simpa using H t
  · rintro ⟨h1, h2⟩ t
    rcases eq_or_ne a 0 with rfl | ha
    · rw [sub_zero, abs_zero, sub_zero]
      exact forall_mul_le_mul_abs_iff.2 (h2 rfl) t
    · rw [h1 ha]
      rcases ha.lt_or_gt with ha' | ha'
      · rw [Real.sign_of_neg ha', abs_of_neg ha']
        nlinarith [neg_abs_le t]
      · rw [Real.sign_of_pos ha', abs_of_pos ha']
        nlinarith [le_abs_self t]

/-- For `a < b`, half the difference `sign (b - t) - sign (a - t)` is the indicator of `(a, b)`
with half weight at the endpoints `a` and `b`. -/
theorem sign_sub_sub_sign_sub_div_two {a b : ℝ} (hab : a < b) (t : ℝ) :
    (sign (b - t) - sign (a - t)) / 2 =
      (Ioo a b).indicator 1 t +
        (({a} : Set ℝ).indicator 1 t + ({b} : Set ℝ).indicator 1 t) / 2 := by
  rcases lt_trichotomy t a with h | rfl | h
  · simp [sign_of_pos (sub_pos.2 h), sign_of_pos (sub_pos.2 (h.trans hab)),
      h.ne, (h.trans hab).ne, h.not_gt]
  · simp [sign_of_pos (sub_pos.2 hab), hab.ne]
  rcases lt_trichotomy t b with h' | rfl | h'
  · simp [sign_of_pos (sub_pos.2 h'), sign_of_neg (sub_neg.2 h), h, h', h.ne', h'.ne]
  · simp [sign_of_neg (sub_neg.2 h), hab.ne']
  · simp [sign_of_neg (sub_neg.2 h'), sign_of_neg (sub_neg.2 h), h.ne', h'.ne', h'.not_gt]

/-- Peeling a level `m` off two reals `a` and `b` whose nonzero absolute values are at least
`m`: `|a + b| = |(a - m sign a) + (b - m sign b)| + m |sign a + sign b|`. -/
theorem abs_add_eq_abs_add_sub_sign {a b m : ℝ} (ha : a ≠ 0 → m ≤ |a|)
    (hb : b ≠ 0 → m ≤ |b|) :
    |a + b| = |a - m * sign a + (b - m * sign b)| + m * |sign a + sign b| := by
  have key {c : ℝ} (hc : c ≠ 0 → m ≤ |c|) : (sign c = -1 ∧ c < 0 ∧ m ≤ -c) ∨
      (sign c = 0 ∧ c = 0) ∨ (sign c = 1 ∧ 0 < c ∧ m ≤ c) := by
    rcases lt_trichotomy c 0 with h | rfl | h
    · exact .inl ⟨sign_of_neg h, h, abs_of_neg h ▸ hc h.ne⟩
    · exact .inr (.inl ⟨sign_zero, rfl⟩)
    · exact .inr (.inr ⟨sign_of_pos h, h, abs_of_pos h ▸ hc h.ne'⟩)
  have hsa := key ha
  have hsb := key hb
  -- Resolve the three absolute values, then substitute the signs: every case is linear.
  rcases abs_cases (a + b) with ⟨h₁, h₁'⟩ | ⟨h₁, h₁'⟩ <;>
  rcases abs_cases (a - m * sign a + (b - m * sign b)) with ⟨h₂, h₂'⟩ | ⟨h₂, h₂'⟩ <;>
  rcases abs_cases (sign a + sign b) with ⟨h₃, h₃'⟩ | ⟨h₃, h₃'⟩ <;>
  rw [h₁, h₂, h₃] <;>
  generalize sign a = s at * <;>
  generalize sign b = t at * <;>
  rcases hsa with ⟨rfl, ha₁, ha₂⟩ | ⟨rfl, ha₁⟩ | ⟨rfl, ha₁, ha₂⟩ <;>
  rcases hsb with ⟨rfl, hb₁, hb₂⟩ | ⟨rfl, hb₁⟩ | ⟨rfl, hb₁, hb₂⟩ <;>
  linarith

end Real

namespace TauCeti

/-- For `|x| < c`, the count `⌊x / c⌋ + ⌈x / c⌉` is the sign of `x`. -/
theorem floor_add_ceil_div_eq_sign_of_abs_lt {x c : ℝ} (h : |x| < c) :
    ((⌊x / c⌋ + ⌈x / c⌉ : ℤ) : ℝ) = Real.sign x := by
  have hc : 0 < c := (abs_nonneg x).trans_lt h
  have hlo : -1 < x / c := by rw [lt_div_iff₀ hc]; linarith [neg_abs_le x]
  have hhi : x / c < 1 := by rw [div_lt_iff₀ hc]; linarith [le_abs_self x]
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hneg' : x / c < 0 := div_neg_of_neg_of_pos hneg hc
    rw [(Int.floor_eq_iff (z := -1)).2 ⟨by push_cast; linarith, by push_cast; linarith⟩,
      (Int.ceil_eq_iff (z := 0)).2 ⟨by push_cast; linarith, by push_cast; linarith⟩,
      Real.sign_of_neg hneg]
    norm_num
  · simp
  · have hpos' : 0 < x / c := div_pos hpos hc
    rw [(Int.floor_eq_iff (z := 0)).2 ⟨by push_cast; linarith, by push_cast; linarith⟩,
      (Int.ceil_eq_iff (z := 1)).2 ⟨by push_cast; linarith, by push_cast; linarith⟩,
      Real.sign_of_pos hpos]
    norm_num

end TauCeti
