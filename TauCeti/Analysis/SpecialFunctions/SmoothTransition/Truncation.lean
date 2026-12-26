/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Order.Monotone.Union
import TauCeti.Analysis.SpecialFunctions.ConcaveTruncation
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth monotone truncation of the identity

`TauCeti.exists_contDiff_odd_truncation` gives, for `r < R` with `0 < R`, a smooth odd function
equal to the identity on `[-r, r]` and to `±1` on `±[R, ∞)`. When moreover `r < 1` the function
can be chosen nondecreasing (`TauCeti.exists_contDiff_monotone_odd_truncation`). It is then a
smooth version of the clamp `t ↦ max (-1) (min t 1)` which keeps the identity near zero, with
values in `[-1, 1]`. The bound `r < 1` is necessary: a nondecreasing function equal to `1` on
`[R, ∞)` is at most `1`, which excludes `r > 1`, and for `r = 1` its derivative at `1` would be
`1` from the left and `0` from the right. After an affine change of variable it gives a smooth
nondecreasing function equal to the identity on an interval `[a, b]` and constant below `c < a` and
above `d > b` (`TauCeti.exists_contDiff_monotone_truncation`).

Composed with the signed coordinate of a collar of a two-sided hypersurface, such a function,
extended by `±1` on the two sides, is a smooth defining function of the hypersurface with no
critical point near it.

The function is `t + a t (1 - t) - a (-t) (1 + t)`, where `a` is a smooth nondecreasing step from
`0` on `(-∞, r]` to `1` on `[R, ∞)`. It is odd, and on `[0, ∞)` it equals `1 - (1 - a t) (1 - t)`,
which is nondecreasing as long as `R ≤ 1`.

`TauCeti.exists_contDiff_clamp` gives a version whose derivative stays in `[0, 1]`. It
truncates the identity from above and then from below, by applying the smooth concave truncation
`C = TauCeti.concaveTruncation a (2 a)` twice: `t ↦ -C (-C t)` is the identity on `[-a, a]` and
bounded by `2 a`.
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

/-- **A smooth monotone function that is the identity on an interval and constant away from it.**
For `c < a ≤ b < d` there is a smooth nondecreasing function equal to `c` on `(-∞, c]`, to the
identity on `[a, b]` and to `d` on `[d, ∞)`. -/
theorem exists_contDiff_monotone_truncation {a b c d : ℝ} (hca : c < a) (hab : a ≤ b)
    (hbd : b < d) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ Monotone χ ∧ (∀ r ≤ c, χ r = c) ∧ (∀ r, d ≤ r → χ r = d) ∧
      ∀ r ∈ Icc a b, χ r = r := by
  -- Rescale the odd truncation from `[-1, 1]` to the interval `[c, d]` of midpoint `m` and
  -- half-length `L`.
  obtain ⟨m, hm⟩ : ∃ m, m = (c + d) / 2 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = (d - c) / 2 := ⟨_, rfl⟩
  have hL0 : 0 < L := by linarith
  have hlt : max |a - m| |b - m| / L < 1 := by
    rw [div_lt_one hL0, max_lt_iff, abs_lt, abs_lt]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  obtain ⟨h, hh, hmono, -, hid, hone, hneg, -, -⟩ :=
    exists_contDiff_monotone_odd_truncation hlt one_pos hlt
  refine ⟨fun t ↦ m + L * h ((t - m) / L), by fun_prop, fun s t hst ↦ ?_, fun t ht ↦ ?_,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have := hmono (div_le_div_of_nonneg_right (sub_le_sub_right hst m) hL0.le)
    exact add_le_add_right (mul_le_mul_of_nonneg_left this hL0.le) m
  · have hle : (t - m) / L ≤ -1 := (div_le_iff₀ hL0).2 (by linarith)
    beta_reduce
    rw [hneg _ hle]
    linarith
  · have hle : 1 ≤ (t - m) / L := (le_div_iff₀ hL0).2 (by linarith)
    beta_reduce
    rw [hone _ hle]
    linarith
  · have habs : |(t - m) / L| ≤ max |a - m| |b - m| / L := by
      rw [abs_div, abs_of_pos hL0]
      exact div_le_div_of_nonneg_right
        (abs_le_max_abs_abs (sub_le_sub_right ht.1 m) (sub_le_sub_right ht.2 m)) hL0.le
    beta_reduce
    rw [hid _ habs, mul_div_cancel₀ _ hL0.ne']
    ring

/-- For `0 < a` there is a smooth function on the line which is the identity on `[-a, a]`, is
bounded by `2 a`, and has derivative between `0` and `1`. -/
theorem exists_contDiff_clamp {a : ℝ} (ha : 0 < a) :
    ∃ ξ : ℝ → ℝ, ContDiff ℝ ∞ ξ ∧ (∀ t, |t| ≤ a → ξ t = t) ∧ (∀ t, |ξ t| ≤ 2 * a) ∧
      ∀ t, deriv ξ t ∈ Icc (0 : ℝ) 1 := by
  have hab : a < 2 * a := by linarith
  set C := concaveTruncation a (2 * a) with hC
  have hd (t : ℝ) : HasDerivAt (fun t ↦ -C (-C t)) (deriv C (-C t) * deriv C t) t := by
    have h (s : ℝ) : HasDerivAt C (deriv C s) s :=
      (differentiable_concaveTruncation a (2 * a) s).hasDerivAt
    exact ((h (-C t)).comp t (h t).neg).neg.congr_deriv (by ring)
  have hle (t : ℝ) : C t ≤ 2 * a := by
    rcases le_total t (2 * a) with ht | ht
    · exact (concaveTruncation_le_self hab.le t).trans ht
    · rw [hC, concaveTruncation_of_right_le hab ht]
      exact concaveTruncation_le_self hab.le _
  refine ⟨fun t ↦ -C (-C t), by fun_prop, fun t ht ↦ ?_, fun t ↦ abs_le.2 ⟨?_, ?_⟩, fun t ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := abs_le.1 ht
    simp only [hC, concaveTruncation_of_le_left hab.le h₂,
      concaveTruncation_of_le_left hab.le (neg_le.1 h₁), neg_neg]
  · exact neg_le_neg (hle _)
  · have := (le_min (neg_le_neg (hle t)) (by linarith)).trans
      (min_le_concaveTruncation a (2 * a) (-C t))
    exact neg_le.1 this
  · have h₀ := deriv_concaveTruncation_nonneg a (2 * a)
    have h₁ := deriv_concaveTruncation_le_one a (2 * a)
    rw [(hd t).deriv]
    exact ⟨mul_nonneg (h₀ _) (h₀ _), (mul_le_of_le_one_left (h₀ _) (h₁ _)).trans (h₁ _)⟩

end TauCeti
