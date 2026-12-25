/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Monotone.Union
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth monotone truncation of the identity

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

`TauCeti.exists_contDiff_clamp` gives a version whose derivative stays in `[0, 1]`: the primitive of
a bump function is the identity on `[-a, a]` and bounded by `2 a`.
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

/-- For `0 < a` there is a smooth function on the line which is the identity on `[-a, a]`, is
bounded by `2 a`, and has derivative between `0` and `1`. -/
theorem exists_contDiff_clamp {a : ℝ} (ha : 0 < a) :
    ∃ ξ : ℝ → ℝ, ContDiff ℝ ∞ ξ ∧ (∀ t, |t| ≤ a → ξ t = t) ∧ (∀ t, |ξ t| ≤ 2 * a) ∧
      ∀ t, deriv ξ t ∈ Icc (0 : ℝ) 1 := by
  let f : ContDiffBump (0 : ℝ) := ⟨a, 2 * a, ha, by linarith⟩
  have hint (s t : ℝ) : IntervalIntegrable f MeasureTheory.volume s t :=
    f.continuous.intervalIntegrable s t
  have hzero {s t : ℝ} (h : ∀ x ∈ uIcc s t, 2 * a ≤ |x|) : ∫ x in s..t, f x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun x hx ↦
      f.zero_of_le_dist (by simpa [Real.dist_eq] using h x hx), intervalIntegral.integral_zero]
  have hle (t : ℝ) : |∫ s in (0 : ℝ)..t, f s| ≤ |t| := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := 0) (b := t)
      fun s _ ↦ (Real.norm_of_nonneg (f.nonneg (x := s))).trans_le f.le_one
  refine ⟨fun t ↦ ∫ s in (0 : ℝ)..t, f s, ?_, fun t ht ↦ ?_, fun t ↦ ?_,
    fun t ↦ ?_⟩
  · refine contDiff_infty_iff_deriv.2 ⟨fun t ↦
      (f.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt.differentiableAt, ?_⟩
    rw [funext (f.continuous.deriv_integral f 0)]
    exact f.contDiff
  · have h : ∫ s in (0 : ℝ)..t, f s = ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
      intervalIntegral.integral_congr fun s hs ↦ f.one_of_mem_closedBall <| by
        have := abs_sub_left_of_mem_uIcc hs
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
        simpa using this.trans (by simpa using ht)
    simpa using h
  · rcases le_or_gt |t| (2 * a) with ht | ht
    · exact (hle t).trans ht
    -- Beyond `± 2 a` the function is constant.
    obtain ⟨b, hb, hbt⟩ : ∃ b, |b| = 2 * a ∧ ∀ x ∈ uIcc b t, 2 * a ≤ |x| := by
      rcases lt_abs.1 ht with h | h
      · refine ⟨2 * a, abs_of_pos (by linarith), fun x hx ↦ ?_⟩
        rw [uIcc_of_le h.le] at hx
        exact hx.1.trans (le_abs_self x)
      · refine ⟨-(2 * a), by rw [abs_neg, abs_of_pos (by linarith)], fun x hx ↦ ?_⟩
        rw [uIcc_of_ge (by linarith)] at hx
        exact (le_neg_of_le_neg hx.2).trans (neg_le_abs x)
    dsimp only
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 b) (hint b t), hzero hbt,
      add_zero, ← hb]
    exact hle b
  · rw [f.continuous.deriv_integral]
    exact ⟨f.nonneg, f.le_one⟩

end TauCeti
