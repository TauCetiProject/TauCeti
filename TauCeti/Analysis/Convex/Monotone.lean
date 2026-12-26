/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.IsBounded

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Monotonicity of convex and concave functions of one variable

Cutting off a convex function of one variable from below at a level `d` above its value at a point
`c ∈ s` produces a nondecreasing function on `s ∩ Ici c`: for `c ≤ a ≤ b` with `b ∈ s`, convexity
on the segment `[c, b]` bounds `Φ a ≤ max (Φ c) (Φ b) ≤ max (Φ b) d` via `ConvexOn.le_on_segment`.

A function convex on an upper set and eventually bounded above at `+∞` (for instance, one with a
finite limit there) is nonincreasing there: beyond an increase between two points it would lie
above a line of positive slope.

A concave function that is bounded below on a set unbounded above is nondecreasing there: a
decrease between two points would continue with at least the same negative slope to the right,
and the function would eventually fall below any bound. In particular a nonnegative function
concave on `[0, ∞)` (or on `(0, ∞)`) is nondecreasing there.

A function concave and nonnegative on `(0, ∞)` lies above each of its chords from points near `0`,
where it is nonnegative; letting the left endpoint tend to `0` shows that `x ↦ f x / x` is
nonincreasing on `(0, ∞)`, that is, `f (s * x) ≤ s * f x` for `s ≥ 1` and `x > 0`. Comparing
secant slopes also shows that, for `s ≥ 1`, the increment `f (s * t) - f t` divided by `t`
decreases in `t > 0`.

## Main results

* `ConvexOn.monotoneOn_max_const`: if `Φ` is convex on `s` and `c ∈ s` with `Φ c ≤ d`, then
  `x ↦ max (Φ x) d` is nondecreasing on `s ∩ Ici c`.
* `ConvexOn.antitoneOn_of_isBoundedUnder`: a function convex on an upper set and eventually bounded
  above at `+∞` is nonincreasing there.
* `ConcaveOn.monotoneOn_of_bddBelow`: a function concave on a set `s` that is not bounded above,
  and bounded below on `s`, is nondecreasing on `s`; `ConcaveOn.monotoneOn_Ioi_of_nonneg` is the
  case of a function nonnegative on `(0, ∞)`.
* `ConcaveOn.antitoneOn_div_of_nonneg`: for `f` concave and nonnegative on `(0, ∞)`, `x ↦ f x / x`
  is nonincreasing on `(0, ∞)`.
* `ConcaveOn.apply_mul_le_mul_apply`: for such `f`, `f (s * x) ≤ s * f x` for `s ≥ 1` and `x > 0`.
* `ConcaveOn.mul_sub_le_mul_sub`: for `f` concave on `(0, ∞)`, `s ≥ 1` and `0 < t ≤ T`,
  `t * (f (s * T) - f T) ≤ T * (f (s * t) - f t)`.
-/

public section

open Filter Set

namespace ConvexOn

/-- Truncating a function convex on `s` from below at any level `d ≥ Φ c` (with `c ∈ s`) produces
a nondecreasing function on `s ∩ Ici c`. -/
theorem monotoneOn_max_const {𝕜 β : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β] [Module 𝕜 β] [PosSMulStrictMono 𝕜 β]
    {Φ : 𝕜 → β} {s : Set 𝕜} {c : 𝕜} {d : β} (hΦ : ConvexOn 𝕜 s Φ) (hc : c ∈ s) (hd : Φ c ≤ d) :
    MonotoneOn (fun x ↦ max (Φ x) d) (s ∩ Ici c) := by
  intro a ha b hb hab
  exact max_le
    ((hΦ.le_on_segment hc hb.1 (Icc_subset_segment ⟨ha.2, hab⟩)).trans
      (max_le (hd.trans (le_max_right _ _)) (le_max_left _ _)))
    (le_max_right _ _)

/-- A function that is convex on an upper set and eventually bounded above at `+∞` (for instance,
one with a finite limit there) is nonincreasing on that set. -/
theorem antitoneOn_of_isBoundedUnder {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {f : 𝕜 → 𝕜} {S : Set 𝕜} (hS : IsUpperSet S) (hf : ConvexOn 𝕜 S f)
    (hb : IsBoundedUnder (· ≤ ·) atTop f) : AntitoneOn f S := by
  obtain ⟨b, hb⟩ := hb
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_map.mp hb)
  intro x hx y hy hxy
  by_contra! hlt
  have hxy' : x < y := hxy.lt_of_ne (by rintro rfl; exact lt_irrefl _ hlt)
  -- beyond `y`, `f` lies above the secant line through `(x, f x)` and `(y, f y)`, whose slope `s`
  -- is positive, so `f z > b` at a point `z ≥ N`
  set s := (f y - f x) / (y - x)
  have hs : 0 < s := div_pos (sub_pos.mpr hlt) (sub_pos.mpr hxy')
  set z := max (max N y) (y + (b - f y) / s) + 1
  have hyz : y < z := lt_of_le_of_lt ((le_max_right N y).trans (le_max_left _ _)) (lt_add_one _)
  have hNz : N ≤ z := ((le_max_left N y).trans (le_max_left _ _)).trans (le_add_of_nonneg_right
    zero_le_one)
  have hbz : (b - f y) / s < z - y := by
    have := (le_max_right (max N y) (y + (b - f y) / s)).trans_lt (lt_add_one _)
    linarith
  have hslope := hf.slope_mono_adjacent hx (hS hyz.le hy) hxy' hyz
  rw [le_div_iff₀ (sub_pos.mpr hyz)] at hslope
  rw [div_lt_iff₀ hs] at hbz
  have := hN z hNz
  linarith

end ConvexOn

namespace ConcaveOn

/-- A function concave on a set `s` that is not bounded above, and whose values on `s` are bounded
below, is nondecreasing on `s`. -/
theorem monotoneOn_of_bddBelow {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {f : 𝕜 → 𝕜} {s : Set 𝕜} (hf : ConcaveOn 𝕜 s f) (hs : ¬BddAbove s)
    (hb : BddBelow (f '' s)) : MonotoneOn f s := by
  obtain ⟨c, hc⟩ := hb
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  by_contra! hlt
  -- The slope `m` of `f` on `[x, y]` is negative, and concavity keeps the slopes to the right of
  -- `y` at most `m`; at a point `z ∈ s` past `y + (f y - c + 1) / (-m)` the value drops below `c`.
  set m := (f y - f x) / (y - x)
  have hm : m < 0 := div_neg_of_neg_of_pos (sub_neg.2 hlt) (sub_pos.2 hxy)
  have hcy : c ≤ f y := hc ⟨y, hy, rfl⟩
  obtain ⟨z, hz, hzlt⟩ := not_bddAbove_iff.1 hs (y + (f y - c + 1) / -m)
  have hyz : y < z :=
    (le_add_of_nonneg_right (div_nonneg (by linarith) (neg_nonneg.2 hm.le))).trans_lt hzlt
  have hslope := hf.slope_anti_adjacent hx hz hxy hyz
  rw [div_le_iff₀ (sub_pos.2 hyz)] at hslope
  have hbound : m * (z - y) < -(f y - c + 1) := by
    have := (div_lt_iff₀ (neg_pos.2 hm)).1 (lt_sub_iff_add_lt'.2 hzlt)
    linarith
  have hcz : c ≤ f z := hc ⟨z, hz, rfl⟩
  linarith

/-- A function concave and nonnegative on `(0, ∞)` is nondecreasing on `(0, ∞)`. -/
theorem monotoneOn_Ioi_of_nonneg {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {f : 𝕜 → 𝕜} (hf : ConcaveOn 𝕜 (Ioi 0) f) (hf₀ : ∀ x, 0 < x → 0 ≤ f x) :
    MonotoneOn f (Ioi 0) :=
  hf.monotoneOn_of_bddBelow (not_bddAbove_Ioi 0)
    ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hf₀ x (mem_Ioi.1 hx)⟩

/-- If `f` is concave and nonnegative on `(0, ∞)`, then `x ↦ f x / x` is nonincreasing on
`(0, ∞)`. -/
theorem antitoneOn_div_of_nonneg {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {f : 𝕜 → 𝕜} (hf : ConcaveOn 𝕜 (Ioi 0) f) (hf₀ : ∀ x, 0 < x → 0 ≤ f x) :
    AntitoneOn (fun x ↦ f x / x) (Ioi 0) := by
  intro x hx y hy hxy
  rw [mem_Ioi] at hx hy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  simp only
  rw [div_le_div_iff₀ hy hx]
  -- For `0 < ε < x`, the slope of `f` on `[x, y]` is at most its slope on `[ε, x]`; with
  -- `0 ≤ f ε` this gives `(x - ε) * f y ≤ y * f x`. The claim is the limiting case `ε = 0`.
  have key : ∀ ε, 0 < ε → ε < x → (x - ε) * f y ≤ y * f x := by
    intro ε hε hεx
    have h := hf.slope_anti_adjacent (mem_Ioi.2 hε) (mem_Ioi.2 hy) hεx hxy
    rw [div_le_div_iff₀ (sub_pos.2 hxy) (sub_pos.2 hεx)] at h
    nlinarith [mul_nonneg hε.le (hf₀ x hx), mul_nonneg (sub_nonneg.2 hxy.le) (hf₀ ε hε)]
  -- If instead `y * f x < x * f y`, then `0 < f y` and `q = y * f x / f y` lies in `[0, x)`;
  -- `key` fails at the `ε` for which `x - ε` is the midpoint of `q` and `x`.
  by_contra! hlt
  have hfy : 0 < f y := by
    by_contra! h
    nlinarith [hf₀ x hx]
  set q := y * f x / f y
  have hq : 0 ≤ q := div_nonneg (mul_nonneg hy.le (hf₀ x hx)) hfy.le
  have hqx : q < x := (div_lt_iff₀ hfy).2 (by linarith)
  have hqfy : q * f y = y * f x := div_mul_cancel₀ _ hfy.ne'
  have := key ((x - q) / 2) (by linarith) (by linarith)
  nlinarith [mul_pos hfy (sub_pos.2 hqx)]

/-- A function concave and nonnegative on `(0, ∞)` grows at most linearly under dilation:
`f (s * x) ≤ s * f x` for `s ≥ 1` and `x > 0`. -/
theorem apply_mul_le_mul_apply {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {f : 𝕜 → 𝕜} {s x : 𝕜} (hf : ConcaveOn 𝕜 (Ioi 0) f) (hf₀ : ∀ x, 0 < x → 0 ≤ f x)
    (hs : 1 ≤ s) (hx : 0 < x) : f (s * x) ≤ s * f x := by
  have hsx : 0 < s * x := mul_pos (zero_lt_one.trans_le hs) hx
  have h := hf.antitoneOn_div_of_nonneg hf₀ (mem_Ioi.2 hx) (mem_Ioi.2 hsx)
    (le_mul_of_one_le_left hx.le hs)
  simp only at h
  rw [div_le_div_iff₀ hsx hx] at h
  have hle : f (s * x) * x ≤ s * f x * x := by linarith
  exact le_of_mul_le_mul_right hle hx

/-- For `f` concave on `(0, ∞)`, `s ≥ 1` and `0 < t ≤ T`, the increment of `f` over `[t, s * t]`,
divided by `t`, is at least its increment over `[T, s * T]`, divided by `T`. -/
theorem mul_sub_le_mul_sub {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {f : 𝕜 → 𝕜} {s t T : 𝕜} (hf : ConcaveOn 𝕜 (Ioi 0) f) (hs : 1 ≤ s) (ht : 0 < t)
    (htT : t ≤ T) : t * (f (s * T) - f T) ≤ T * (f (s * t) - f t) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  have hT : 0 < T := ht.trans_le htT
  have hst : t < s * t := lt_mul_of_one_lt_left ht hs
  have hsT : T < s * T := lt_mul_of_one_lt_left hT hs
  -- The secant slope of `f` from `t` decreases from `s * t` to `s * T`, and the secant slope
  -- from `s * T` decreases from `t` to `T`.
  have h₁ := hf.slope_anti (mem_Ioi.2 ht) ⟨mem_Ioi.2 (ht.trans hst), hst.ne'⟩
    ⟨mem_Ioi.2 (hT.trans hsT), (htT.trans_lt hsT).ne'⟩
    (mul_le_mul_of_nonneg_left htT (zero_le_one.trans hs.le))
  have h₂ := hf.slope_anti (mem_Ioi.2 (hT.trans hsT)) ⟨mem_Ioi.2 ht, (htT.trans_lt hsT).ne⟩
    ⟨mem_Ioi.2 hT, hsT.ne⟩ htT
  rw [slope_comm f (s * T) T, slope_comm f (s * T) t] at h₂
  have h := h₂.trans h₁
  rw [slope_def_field, slope_def_field, div_le_div_iff₀ (sub_pos.2 hsT) (sub_pos.2 hst)] at h
  have h' : (s - 1) * (t * (f (s * T) - f T)) ≤ (s - 1) * (T * (f (s * t) - f t)) := by
    linear_combination h
  exact le_of_mul_le_mul_left h' (sub_pos.2 hs)

end ConcaveOn
