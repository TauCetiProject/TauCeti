/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Order.Filter.IsBounded

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Slope
import Mathlib.Order.UpperLower.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Convex.Quasiconvex

/-!
# Monotonicity of convex and concave functions of one variable

Cutting off a convex function of one variable from below at a level `d` above its value at a point
`c ∈ s` produces a nondecreasing function on `s ∩ Ici c`: for `c ≤ a ≤ b` with `b ∈ s`, convexity
on the segment `[c, b]` bounds `Φ a ≤ max (Φ c) (Φ b) ≤ max (Φ b) d` via `ConvexOn.le_on_segment`.

A function convex on an upper set and eventually bounded above at `+∞` (for instance, one with a
finite limit there) is nonincreasing there: beyond an increase between two points it would lie
above a line of positive slope.

A quasiconvex function, for instance a convex one, is monotone towards each end of its domain: if
some value `f a` is smallest among the values to the left of `a`, then `f` is nonincreasing there,
and otherwise `f` is nondecreasing on the whole domain.

A concave function that is bounded below on a set unbounded above is nondecreasing there: such a
set, being convex, is an upper set, and the negated function is convex there and eventually bounded
above, so this is the previous statement applied to `-f`. In particular a nonnegative function
concave on `[0, ∞)` (or on `(0, ∞)`) is nondecreasing there.

A function concave and nonnegative on `(0, ∞)` lies above each of its chords from points near `0`,
where it is nonnegative; letting the left endpoint tend to `0` shows that `x ↦ f x / x` is
nonincreasing on `(0, ∞)`, that is, `f (s * x) ≤ s * f x` for `s ≥ 1` and `x > 0`. Comparing
secant slopes also shows that, for `s ≥ 1`, the increment `f (s * t) - f t` divided by `t`
decreases in `t > 0`.

## Main results

* `QuasiconvexOn.monotoneOn_or_exists_antitoneOn_inter_Iic`,
  `QuasiconvexOn.antitoneOn_or_exists_monotoneOn_inter_Ici`: a quasiconvex function on `s` is
  monotone towards the lower end, and towards the upper end, of `s`.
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
* `ConcaveOn.div_mul_min_le`: for such `f`, `f m / m * min t m ≤ f t` for `m, t > 0`.
* `ConcaveOn.mul_sub_le_mul_sub`: for `f` concave on `(0, ∞)`, `s ≥ 1` and `0 < t ≤ T`,
  `t * (f (s * T) - f T) ≤ T * (f (s * t) - f t)`.
-/

public section

open Filter Set

namespace QuasiconvexOn

variable {𝕜 β : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [LinearOrder β]
  {s : Set 𝕜} {f : 𝕜 → β}

/-- A quasiconvex function on `s` is monotone towards the lower end of `s`: it is nondecreasing on
`s`, or nonincreasing on the part of `s` to the left of some point. -/
theorem monotoneOn_or_exists_antitoneOn_inter_Iic (hf : QuasiconvexOn 𝕜 s f) :
    MonotoneOn f s ∨ ∃ a ∈ s, AntitoneOn f (s ∩ Iic a) := by
  by_cases! h : ∃ a ∈ s, ∀ x ∈ s, x ≤ a → f a ≤ f x
  · obtain ⟨a, ha, h⟩ := h
    exact .inr ⟨a, ha, fun x hx y hy hxy ↦
      (hf.le_max_of_mem_Icc hx.1 ha ⟨hxy, hy.2⟩).trans (max_le le_rfl (h x hx.1 hx.2))⟩
  · refine .inl fun x hx y hy hxy ↦ le_of_not_gt fun hlt ↦ ?_
    obtain ⟨z, hz, hzx, hfz⟩ := h x hx
    exact (hf.le_max_of_mem_Icc hz hy ⟨hzx, hxy⟩).not_gt (max_lt hfz hlt)

/-- A quasiconvex function on `s` is monotone towards the upper end of `s`: it is nonincreasing on
`s`, or nondecreasing on the part of `s` to the right of some point. -/
theorem antitoneOn_or_exists_monotoneOn_inter_Ici (hf : QuasiconvexOn 𝕜 s f) :
    AntitoneOn f s ∨ ∃ a ∈ s, MonotoneOn f (s ∩ Ici a) := by
  by_cases! h : ∃ a ∈ s, ∀ x ∈ s, a ≤ x → f a ≤ f x
  · obtain ⟨a, ha, h⟩ := h
    exact .inr ⟨a, ha, fun x hx y hy hxy ↦
      (hf.le_max_of_mem_Icc ha hy.1 ⟨hx.2, hxy⟩).trans (max_le (h y hy.1 hy.2) le_rfl)⟩
  · refine .inl fun x hx y hy hxy ↦ le_of_not_gt fun hlt ↦ ?_
    obtain ⟨z, hz, hyz, hfz⟩ := h y hy
    exact (hf.le_max_of_mem_Icc hx hz ⟨hxy, hyz⟩).not_gt (max_lt hlt hfz)

end QuasiconvexOn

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
  obtain ⟨x₀, hx₀⟩ := not_bddAbove_iff.1 hs 0 |>.imp fun _ h ↦ h.1
  -- a convex set that is not bounded above is an upper set
  have hS : IsUpperSet s := fun x y hxy hx ↦ by
    obtain ⟨z, hz, hyz⟩ := not_bddAbove_iff.1 hs y
    exact hf.1.segment_subset hx hz ((segment_eq_Icc (hxy.trans hyz.le)).symm ▸ ⟨hxy, hyz.le⟩)
  have hanti := hf.neg.antitoneOn_of_isBoundedUnder hS
    ⟨-c, eventually_map.2 (eventually_ge_atTop x₀ |>.mono fun x hx ↦
      neg_le_neg (hc ⟨x, hS hx hx₀, rfl⟩))⟩
  exact fun x hx y hy hxy ↦ neg_le_neg_iff.1 (hanti hx hy hxy)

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

/-- A function concave and nonnegative on `(0, ∞)` lies above the minimum of the constant `f m` and
the line through the origin and `(m, f m)`: `f m / m * min t m ≤ f t` for `m, t > 0`. -/
theorem div_mul_min_le {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {f : 𝕜 → 𝕜} {m t : 𝕜} (hf : ConcaveOn 𝕜 (Ioi 0) f) (hf₀ : ∀ x, 0 < x → 0 ≤ f x)
    (hm : 0 < m) (ht : 0 < t) : f m / m * min t m ≤ f t := by
  rcases le_total t m with htm | hmt
  · rw [min_eq_left htm, ← le_div_iff₀ ht]
    exact hf.antitoneOn_div_of_nonneg hf₀ (mem_Ioi.2 ht) (mem_Ioi.2 hm) htm
  · rw [min_eq_right hmt, div_mul_cancel₀ _ hm.ne']
    exact hf.monotoneOn_Ioi_of_nonneg hf₀ (mem_Ioi.2 hm) (mem_Ioi.2 ht) hmt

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
  have h := hf.neg.slope_le_slope (mem_Ioi.2 ht) (mem_Ioi.2 (hT.trans hsT)) hst hsT htT
    (mul_le_mul_of_nonneg_left htT (zero_le_one.trans hs.le))
  simp only [slope_def_field, Pi.neg_apply, neg_sub_neg] at h
  rw [div_le_div_iff₀ (sub_pos.2 hst) (sub_pos.2 hsT)] at h
  have h' : (s - 1) * (t * (f (s * T) - f T)) ≤ (s - 1) * (T * (f (s * t) - f t)) := by
    linear_combination h
  exact le_of_mul_le_mul_left h' (sub_pos.2 hs)

end ConcaveOn
