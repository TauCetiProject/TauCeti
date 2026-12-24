/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# The smooth lower truncation

For `a < b` the smooth lower truncation `TauCeti.smoothLowerTruncation a b` is at least `a`
everywhere and equal to `s` for `s ≥ b`; it keeps denominators such as `‖∇ψ‖²` away from zero
without changing them where they are already large. It is built from Mathlib's smooth transition
`Real.smoothTransition`, and a smooth transition `a + (b - a) τ(x)` from `a` to `b` lies between
them.

## Main declarations

* `TauCeti.add_sub_mul_smoothTransition_mem_uIcc`: `a + (b - a) τ(x)` lies between `a` and `b`.
* `TauCeti.smoothLowerTruncation`: a smooth substitute for the truncation `s ↦ max s a`, equal to
  `a` on `(-∞, a]`, to `s` on `[b, ∞)`, and below `b` on `(-∞, b)`.
* `TauCeti.smoothLowerTruncation_mem_uIcc`,
  `TauCeti.smoothLowerTruncation_mem_uIcc_of_div_le_one`: it lies between `a` and `s`, and up to
  the threshold between `a` and `b`.
* `TauCeti.smoothLowerTruncation_lt_iff`, `TauCeti.smoothLowerTruncation_eq_iff`: above `b` its
  sublevel sets and levels are those of the identity.
* `TauCeti.exists_contDiff_eq_self_of_mem_Icc`: for `c < a ≤ b < d`, a smooth function equal to
  `c` below `c`, to the identity on `[a, b]` and to `d` above `d`, built from two truncations.
-/

public section

noncomputable section

open Set

namespace TauCeti

/-- A smooth transition from `a` to `b`, `a + (b - a) τ(x)`, lies between `a` and `b`. -/
theorem add_sub_mul_smoothTransition_mem_uIcc (a b x : ℝ) :
    a + (b - a) * Real.smoothTransition x ∈ uIcc a b := by
  have h₀ := Real.smoothTransition.nonneg x
  have h₁ := Real.smoothTransition.le_one x
  rcases le_total a b with h | h
  · rw [uIcc_of_le h]
    constructor <;> nlinarith
  · rw [uIcc_of_ge h]
    constructor <;> nlinarith

/-- The **smooth lower truncation** `a + τ((s - a) / (b - a)) (s - a)` between the levels `a` and
`b`, for the smooth transition `τ` from `0` to `1`: a smooth substitute for the truncation
`s ↦ max s a`. For `a < b` it is the constant `a` on `(-∞, a]`
(`TauCeti.smoothLowerTruncation_of_le_left`), the identity on `[b, ∞)`
(`TauCeti.smoothLowerTruncation_of_right_le`) and below `b` on `(-∞, b)`
(`TauCeti.smoothLowerTruncation_lt_of_lt`). It is at least `a` everywhere
(`TauCeti.le_smoothLowerTruncation`) and at most `s` on `[a, ∞)`
(`TauCeti.smoothLowerTruncation_le_self`). -/
def smoothLowerTruncation (a b s : ℝ) : ℝ :=
  a + Real.smoothTransition ((s - a) / (b - a)) * (s - a)

/-- Unfolding lemma for `TauCeti.smoothLowerTruncation`. -/
theorem smoothLowerTruncation_def (a b s : ℝ) :
    smoothLowerTruncation a b s = a + Real.smoothTransition ((s - a) / (b - a)) * (s - a) :=
  (rfl)

/-- The smooth lower truncation is smooth. -/
theorem contDiff_smoothLowerTruncation (a b : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (smoothLowerTruncation a b) :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)).mul (contDiff_id.sub contDiff_const))

/-- The smooth lower truncation is the constant `a` where `(s - a) / (b - a) ≤ 0`, that is on the
side of `a` away from `b`. -/
theorem smoothLowerTruncation_of_div_nonpos {a b s : ℝ} (h : (s - a) / (b - a) ≤ 0) :
    smoothLowerTruncation a b s = a := by
  rw [smoothLowerTruncation_def, Real.smoothTransition.zero_of_nonpos h, zero_mul, add_zero]

/-- The smooth lower truncation is the identity where `1 ≤ (s - a) / (b - a)`, that is beyond `b`
on the side away from `a`. -/
theorem smoothLowerTruncation_of_one_le_div {a b s : ℝ} (h : 1 ≤ (s - a) / (b - a)) :
    smoothLowerTruncation a b s = s := by
  rw [smoothLowerTruncation_def, Real.smoothTransition.one_of_one_le h, one_mul, add_sub_cancel]

/-- The smooth lower truncation is the constant `a` on `(-∞, a]`. -/
theorem smoothLowerTruncation_of_le_left {a b s : ℝ} (hab : a ≤ b) (hs : s ≤ a) :
    smoothLowerTruncation a b s = a :=
  smoothLowerTruncation_of_div_nonpos (div_nonpos_iff.2 (Or.inr ⟨by linarith, by linarith⟩))

/-- The smooth lower truncation is the identity on `[b, ∞)`. -/
theorem smoothLowerTruncation_of_right_le {a b s : ℝ} (hab : a < b) (hs : b ≤ s) :
    smoothLowerTruncation a b s = s :=
  smoothLowerTruncation_of_one_le_div ((one_le_div (sub_pos.2 hab)).2 (by linarith))

/-- The smooth lower truncation lies between `a` and `s`. -/
theorem smoothLowerTruncation_mem_uIcc (a b s : ℝ) : smoothLowerTruncation a b s ∈ uIcc a s := by
  rw [smoothLowerTruncation_def, mul_comm]
  exact add_sub_mul_smoothTransition_mem_uIcc a s _

/-- Up to the threshold, where `(s - a) / (b - a) ≤ 1`, the smooth lower truncation lies between
`a` and `b`. -/
theorem smoothLowerTruncation_mem_uIcc_of_div_le_one {a b s : ℝ} (h : (s - a) / (b - a) ≤ 1) :
    smoothLowerTruncation a b s ∈ uIcc a b := by
  set t := (s - a) / (b - a) with htdef
  rcases le_or_gt t 0 with ht | ht
  · rw [smoothLowerTruncation_of_div_nonpos ht]
    exact left_mem_uIcc
  -- Here `s - a = (b - a) t` with `0 < t ≤ 1`, so `τ(t) t ∈ [0, 1]`.
  have hs : s - a = (b - a) * t := (mul_div_cancel₀ _ fun h0 ↦ by simp [t, h0] at ht).symm
  have h₀ := mul_nonneg (Real.smoothTransition.nonneg t) ht.le
  have h₁ := (mul_le_of_le_one_left ht.le (Real.smoothTransition.le_one t)).trans h
  rw [smoothLowerTruncation_def, ← htdef, hs]
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab]
    constructor <;> nlinarith
  · rw [uIcc_of_ge hab]
    constructor <;> nlinarith

/-- The smooth lower truncation is at least `a`. -/
theorem le_smoothLowerTruncation {a b : ℝ} (hab : a ≤ b) (s : ℝ) :
    a ≤ smoothLowerTruncation a b s := by
  rcases le_or_gt s a with hsa | hsa
  · rw [smoothLowerTruncation_of_le_left hab hsa]
  · rw [smoothLowerTruncation_def, le_add_iff_nonneg_right]
    exact mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.2 hsa.le)

/-- The smooth lower truncation is at most the identity on `[a, ∞)`. -/
theorem smoothLowerTruncation_le_self {a b s : ℝ} (hs : a ≤ s) :
    smoothLowerTruncation a b s ≤ s := by
  have := mul_le_of_le_one_left (sub_nonneg.2 hs)
    (Real.smoothTransition.le_one ((s - a) / (b - a)))
  rw [smoothLowerTruncation_def]
  linarith

/-- The smooth lower truncation is below `b` on `(-∞, b)`. -/
theorem smoothLowerTruncation_lt_of_lt {a b s : ℝ} (hab : a < b) (hs : s < b) :
    smoothLowerTruncation a b s < b := by
  rcases le_or_gt s a with hsa | hsa
  · rw [smoothLowerTruncation_of_le_left hab.le hsa]
    exact hab
  · exact (smoothLowerTruncation_le_self hsa.le).trans_lt hs

/-- Above `b`, the sublevel sets of the smooth lower truncation are those of the identity. -/
theorem smoothLowerTruncation_lt_iff {a b c s : ℝ} (hab : a < b) (hc : b ≤ c) :
    smoothLowerTruncation a b s < c ↔ s < c := by
  rcases le_or_gt b s with hs | hs
  · rw [smoothLowerTruncation_of_right_le hab hs]
  · exact ⟨fun _ ↦ hs.trans_le hc, fun _ ↦ (smoothLowerTruncation_lt_of_lt hab hs).trans_le hc⟩

/-- Above `b`, the levels of the smooth lower truncation are those of the identity. -/
theorem smoothLowerTruncation_eq_iff {a b c s : ℝ} (hab : a < b) (hc : b ≤ c) :
    smoothLowerTruncation a b s = c ↔ s = c := by
  rcases le_or_gt b s with hs | hs
  · rw [smoothLowerTruncation_of_right_le hab hs]
  · exact ⟨fun h ↦ absurd h ((smoothLowerTruncation_lt_of_lt hab hs).trans_le hc).ne,
      fun h ↦ absurd h (hs.trans_le hc).ne⟩

/-- **A smooth function that is the identity on an interval and constant away from it.** For
`c < a ≤ b < d` there is a smooth function `χ : ℝ → ℝ` equal to `c` on `(-∞, c]`, to the identity on
`[a, b]` and to `d` on `[d, ∞)`, which maps `(-∞, a]` into itself and `[b, ∞)` into itself. -/
theorem exists_contDiff_eq_self_of_mem_Icc {a b c d : ℝ} (hca : c < a) (hab : a ≤ b)
    (hbd : b < d) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ r ≤ c, χ r = c) ∧ (∀ r, d ≤ r → χ r = d) ∧
      (∀ r ∈ Icc a b, χ r = r) ∧ (∀ r ≤ a, χ r ≤ a) ∧ ∀ r, b ≤ r → b ≤ χ r := by
  -- Truncate below between `c` and `a`, and then above between `b` and `d`.
  have hlow (r : ℝ) (hr : r ≤ a) : smoothLowerTruncation c a r ≤ a := by
    rcases hr.lt_or_eq with hr | rfl
    · exact (smoothLowerTruncation_lt_of_lt hca hr).le
    · exact (smoothLowerTruncation_of_right_le hca le_rfl).le
  have hup (r : ℝ) (hr : r ≤ b) : smoothLowerTruncation d b r = r :=
    smoothLowerTruncation_of_one_le_div
      ((one_le_div_of_neg (sub_neg.2 hbd)).2 (by linarith))
  have hupd (r : ℝ) (hr : d ≤ r) : smoothLowerTruncation d b r = d :=
    smoothLowerTruncation_of_div_nonpos
      (div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  refine ⟨smoothLowerTruncation d b ∘ smoothLowerTruncation c a,
    (contDiff_smoothLowerTruncation d b).comp (contDiff_smoothLowerTruncation c a),
    fun r hr ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [Function.comp_apply, smoothLowerTruncation_of_le_left hca.le hr,
      hup c (hca.trans_le hab).le]
  · rw [Function.comp_apply,
      smoothLowerTruncation_of_right_le hca ((hab.trans_lt hbd).le.trans hr), hupd r hr]
  · rw [Function.comp_apply, smoothLowerTruncation_of_right_le hca hr.1, hup r hr.2]
  · rw [Function.comp_apply, hup _ ((hlow r hr).trans hab)]
    exact hlow r hr
  · rw [Function.comp_apply, smoothLowerTruncation_of_right_le hca (hab.trans hr)]
    rcases le_total r d with _ | hrd
    · have hmem := smoothLowerTruncation_mem_uIcc_of_div_le_one (a := d) (b := b) (s := r)
        ((div_le_one_of_neg (sub_neg.2 hbd)).2 (by linarith))
      rw [uIcc_of_ge hbd.le] at hmem
      exact hmem.1
    · exact (hupd r hrd).ge.trans' hbd.le

end TauCeti
