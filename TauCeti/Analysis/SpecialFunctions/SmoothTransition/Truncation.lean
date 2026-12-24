/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Order.Monotone.Union
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth truncations of the identity

`TauCeti.exists_contDiff_odd_truncation` gives, for `r < R` with `0 < R`, a smooth odd function
equal to the identity on `[-r, r]` and to `±1` on `±[R, ∞)`. When moreover `r < 1` the function
can be chosen nondecreasing (`TauCeti.exists_contDiff_monotone_odd_truncation`). It is then a
smooth version of the clamp `t ↦ max (-1) (min t 1)` which keeps the identity near zero, with
values in `[-1, 1]`. The bound `r < 1` is necessary: a nondecreasing function equal to `1` on
`[R, ∞)` is at most `1`, which excludes `r > 1`, and for `r = 1` its derivative at `1` would be
`1` from the left and `0` from the right.

Composed with the signed coordinate of a collar of a two-sided hypersurface, such a function,
extended by `±1` on the two sides, is a smooth defining function of the hypersurface with no
critical point near it.

The function is `t + a t (1 - t) - a (-t) (1 + t)`, where `a` is a smooth nondecreasing step from
`0` on `(-∞, r]` to `1` on `[R, ∞)`. It is odd, and on `[0, ∞)` it equals `1 - (1 - a t) (1 - t)`,
which is nondecreasing as long as `R ≤ 1`.

The one-sided form `TauCeti.exists_contDiff_truncation_above` keeps the identity on a whole ray
`(-∞, m]` and is constant, equal to `w`, on `[w, ∞)`, for any `m < w`. Composed with a function that
is smooth only below a level, it gives a globally smooth function with the same sublevels at `m` and
below.
-/

public section

open Set
open scoped ContDiff

namespace TauCeti

/-- The truncation for `0 < r < R ≤ 1`, where monotonicity on `[0, ∞)` can be read off the
formula directly. -/
private theorem exists_contDiff_monotone_odd_truncation_of_le_one {r R : ℝ} (hr : 0 < r)
    (hrR : r < R) (hR : R ≤ 1) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ Monotone h ∧ Function.Odd h ∧ (∀ t, |t| ≤ r → h t = t) ∧
      ∀ t, R ≤ t → h t = 1 := by
  obtain ⟨μ, hμ, hμanti, hμnonneg, hμzero, hμone, -⟩ :=
    exists_contDiff_antitone_cutoff hrR (zero_le_one : (0 : ℝ) ≤ 1)
  set h : ℝ → ℝ := fun t ↦ t + (1 - μ t) * (1 - t) - (1 - μ (-t)) * (1 + t) with hh
  have hodd : Function.Odd h := fun t ↦ by simp only [hh, neg_neg]; ring
  have hpos (t : ℝ) (ht : 0 ≤ t) : h t = 1 - μ t * (1 - min t R) := by
    have hneg : μ (-t) = 1 := hμone (-t) (by linarith)
    rcases le_total t R with htR | htR
    · simp only [hh, hneg, min_eq_left htR]; ring
    · simp only [hh, hneg, hμzero t htR]; ring
  have hmono : MonotoneOn h (Ici 0) := by
    intro t ht s hs hts
    rw [hpos t ht, hpos s hs]
    have hmin : 0 ≤ 1 - min s R := by linarith [min_le_right s R]
    have := mul_le_mul (hμanti hts) (sub_le_sub_left (min_le_min_right R hts) 1) hmin
      (hμnonneg t)
    linarith
  refine ⟨h, by fun_prop, MonotoneOn.Iic_union_Ici (fun t ht s hs hts ↦ ?_) hmono, hodd,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have := hmono (neg_nonneg.2 hs) (neg_nonneg.2 ht) (neg_le_neg hts)
    rw [← neg_neg t, ← neg_neg s, hodd (-t), hodd (-s)]
    linarith
  · obtain ⟨h₁, h₂⟩ := abs_le.1 ht
    simp only [hh, hμone t h₂, hμone (-t) (by linarith)]
    ring
  · rw [hpos t (by linarith), hμzero t ht]
    ring

/-- **A smooth monotone odd truncation of the identity.** For `r < R` with `0 < R` and `r < 1`,
there is a smooth nondecreasing odd function equal to the identity on `[-r, r]`, to `1` on
`[R, ∞)` and to `-1` on `(-∞, -R]`, with the sign of its argument. -/
theorem exists_contDiff_monotone_odd_truncation {r R : ℝ} (hrR : r < R) (hR : 0 < R)
    (hr : r < 1) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ Monotone h ∧ Function.Odd h ∧ (∀ t, |t| ≤ r → h t = t) ∧
      (∀ t, R ≤ t → h t = 1) ∧ (∀ t, t ≤ -R → h t = -1) ∧ (∀ t, 0 < t → 0 < h t) ∧
      (∀ t, t < 0 → h t < 0) := by
  obtain ⟨r', hr'r, hr's⟩ := exists_between
    (max_lt (lt_min hrR hr) (lt_min hR one_pos) : max r 0 < min R 1)
  obtain ⟨R', hr'R', hR's⟩ := exists_between hr's
  have hr' : 0 < r' := (le_max_right r 0).trans_lt hr'r
  have hrr' : r ≤ r' := (le_max_left r 0).trans hr'r.le
  have hR'R : R' ≤ R := hR's.le.trans (min_le_left R 1)
  obtain ⟨h, hcont, hmono, hodd, hid, hone⟩ :=
    exists_contDiff_monotone_odd_truncation_of_le_one hr' hr'R' (hR's.le.trans (min_le_right R 1))
  have hpos (t : ℝ) (ht : 0 < t) : 0 < h t := by
    rcases le_total t r' with htr | htr
    · rw [hid t (abs_le.2 ⟨by linarith, htr⟩)]
      exact ht
    · rw [← hid r' (abs_le.2 ⟨by linarith, le_rfl⟩)] at hr'
      exact hr'.trans_le (hmono htr)
  refine ⟨h, hcont, hmono, hodd, fun t ht ↦ hid t (ht.trans hrr'),
    fun t ht ↦ hone t (hR'R.trans ht), fun t ht ↦ ?_, hpos, fun t ht ↦ ?_⟩
  · rw [← neg_neg t, hodd, hone (-t) (by linarith)]
  · rw [← neg_neg t, hodd, neg_lt_zero]
    exact hpos (-t) (by linarith)

/-- **A smooth truncation of the identity from above.** For `m < w` there is a smooth function equal
to the identity on `(-∞, m]`, greater than `m` on `(m, ∞)`, and equal to `w` on `[w, ∞)`. -/
theorem exists_contDiff_truncation_above {m w : ℝ} (hmw : m < w) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t ≤ m, φ t = t) ∧ (∀ t, m < t → m < φ t) ∧
      ∀ t, w ≤ t → φ t = w := by
  let σ : ℝ → ℝ := fun t ↦ Real.smoothTransition ((t - m) / (w - m))
  have hσ : ContDiff ℝ ∞ σ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  refine ⟨fun t ↦ t + σ t * (w - t), contDiff_id.add (hσ.mul (contDiff_const.sub contDiff_id)),
    fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have : σ t = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    simp [this]
  · -- The value is a convex combination of `t` and `w`, both greater than `m`.
    have h := convex_Ioi m ht hmw (sub_nonneg.2 (Real.smoothTransition.le_one ((t - m) / (w - m))))
      (Real.smoothTransition.nonneg _) (sub_add_cancel 1 _)
    simp only [smul_eq_mul, mem_Ioi] at h
    linarith [h, show t + σ t * (w - t) = (1 - σ t) * t + σ t * w by ring]
  · have : σ t = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div (by linarith)).2 (by linarith))
    simp [this]

end TauCeti
