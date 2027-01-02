/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UnitInterval
import TauCeti.Analysis.Convex.Segment.Basic

/-!
# The piecewise linear radial profile

For `a < b < d` and any `c`, the function `radialProfile a b c d` is the identity outside
`[a, d]`, sends `b` to `c`, and is affine on `[a, b]` and on `[b, d]`. When also `a < c < d`, it is
inverted by `radialProfile a c b d`. When moreover `0 ≤ a`, using it as the profile of
`TauCeti.radialMap` pushes the ball of radius `b` onto the ball of radius `c` without moving points
outside the ball of radius `d`.

## Main definitions

* `TauCeti.radialProfile`: the piecewise linear profile.

## References

* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199.
* Ported from `Novikov/Microbundle/Kister.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu.
-/

public section

open Set

namespace TauCeti

variable {a b c d r : ℝ}

/-- The function `r ↦ r + (c - b) * max 0 (min ((r - a) / (b - a)) ((d - r) / (d - b)))`. For
`a < b < d` it is the identity outside `[a, d]`, sends `b` to `c`, and is affine on `[a, b]` and
on `[b, d]`. -/
noncomputable def radialProfile (a b c d r : ℝ) : ℝ :=
  r + (c - b) * max 0 (min ((r - a) / (b - a)) ((d - r) / (d - b)))

theorem radialProfile_def (a b c d r : ℝ) :
    radialProfile a b c d r = r + (c - b) * max 0 (min ((r - a) / (b - a)) ((d - r) / (d - b))) :=
  (rfl)

/-- Reversing the line exchanges the two affine pieces of a profile. -/
theorem radialProfile_neg (a b c d r : ℝ) :
    radialProfile (-d) (-b) (-c) (-a) (-r) = -radialProfile a b c d r := by
  have e₁ : (-r - -d) / (-b - -d) = (d - r) / (d - b) := by ring
  have e₂ : (-a - -r) / (-a - -b) = (r - a) / (b - a) := by ring
  rw [radialProfile_def, radialProfile_def, e₁, e₂, min_comm]
  ring

/-- If `a ≤ b`, the profile is the identity below `a`. -/
theorem radialProfile_of_le (hab : a ≤ b) (hr : r ≤ a) : radialProfile a b c d r = r := by
  have h : (r - a) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp [radialProfile_def, max_eq_left ((min_le_left _ _).trans h)]

/-- If `b ≤ d`, the profile is the identity above `d`. -/
theorem radialProfile_of_ge (hbd : b ≤ d) (hr : d ≤ r) : radialProfile a b c d r = r := by
  have h : (d - r) / (d - b) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp [radialProfile_def, max_eq_left ((min_le_right _ _).trans h)]

/-- The profile fixes `a`, whatever the knots. -/
@[simp]
theorem radialProfile_apply_left (a b c d : ℝ) : radialProfile a b c d a = a := by
  simp [radialProfile_def]

/-- The profile fixes `d`, whatever the knots. -/
@[simp]
theorem radialProfile_apply_right (a b c d : ℝ) : radialProfile a b c d d = d := by
  simp [radialProfile_def]

/-- A profile whose middle value is not moved is the identity. -/
@[simp]
theorem radialProfile_self (a b d r : ℝ) : radialProfile a b b d r = r := by
  simp [radialProfile_def]

/-- For `b < d` and `r ∈ [a, b]`, the profile is the affine function taking `a` to `a` and `b` to
`c` if `a < b`; if `a = b` the interval is the point `a`, which it fixes. -/
theorem radialProfile_of_mem_left (hbd : b < d) (h₁ : a ≤ r) (h₂ : r ≤ b) :
    radialProfile a b c d r = a + (r - a) * ((c - a) / (b - a)) := by
  rcases (h₁.trans h₂).eq_or_lt with rfl | hab
  · obtain rfl := le_antisymm h₂ h₁
    simp
  have hb : 0 < b - a := by linarith
  have hd : 0 < d - b := by linarith
  have h0 : 0 ≤ (r - a) / (b - a) := div_nonneg (by linarith) hb.le
  have h1 : (r - a) / (b - a) ≤ 1 := (div_le_one hb).mpr (by linarith)
  have h2 : 1 ≤ (d - r) / (d - b) := (one_le_div hd).mpr (by linarith)
  rw [radialProfile_def, min_eq_left (h1.trans h2), max_eq_right h0]
  field_simp
  ring

/-- For `a < b < d` and `r ∈ [b, d]`, the profile is the affine function taking `b` to `c` and `d`
to `d`. -/
theorem radialProfile_of_mem_right (hab : a < b) (hbd : b < d) (h₁ : b ≤ r) (h₂ : r ≤ d) :
    radialProfile a b c d r = c + (r - b) * ((d - c) / (d - b)) := by
  have h := radialProfile_of_mem_left (a := -d) (b := -b) (c := -c) (d := -a) (r := -r)
    (neg_lt_neg hab) (neg_le_neg h₂) (neg_le_neg h₁)
  rw [radialProfile_neg, neg_eq_iff_eq_neg] at h
  have hd : d - b ≠ 0 := (sub_pos.mpr hbd).ne'
  have hd' : -b - -d ≠ 0 := by rwa [neg_sub_neg]
  rw [h]
  field_simp
  ring

/-- The profile sends `b` to `c` if `b ≠ a` and `d ≠ b`. -/
@[simp]
theorem radialProfile_apply_knot (hab : b - a ≠ 0) (hbd : d - b ≠ 0) :
    radialProfile a b c d b = c := by
  simp [radialProfile_def, div_self hab, div_self hbd]

/-- For `b < d` and `r ∈ [a, b]`, the profile takes values between `a` and `c`. -/
theorem radialProfile_mem_uIcc_of_mem_left (hbd : b < d) (h₁ : a ≤ r) (h₂ : r ≤ b) :
    radialProfile a b c d r ∈ uIcc a c := by
  have h := lineMap_div_mem_uIcc (a := a) (b := c) (sub_nonneg.2 h₁) (sub_le_sub_right h₂ a)
  rw [AffineMap.lineMap_apply_ring'] at h
  rw [radialProfile_of_mem_left hbd h₁ h₂]
  convert h using 1
  ring

/-- For `a < b` and `r ∈ [b, d]`, the profile takes values between `c` and `d`. -/
theorem radialProfile_mem_uIcc_of_mem_right (hab : a < b) (h₁ : b ≤ r) (h₂ : r ≤ d) :
    radialProfile a b c d r ∈ uIcc c d := by
  have h := radialProfile_mem_uIcc_of_mem_left (a := -d) (b := -b) (c := -c) (d := -a) (r := -r)
    (neg_lt_neg hab) (neg_le_neg h₂) (neg_le_neg h₁)
  rw [radialProfile_neg] at h
  rw [uIcc_comm]
  simpa [mem_uIcc, neg_le_neg_iff, and_comm, or_comm] using h

private theorem radialProfile_radialProfile_of_mem_left (hab : a < b) (hbd : b < d) (hac : a < c)
    (hcd : c < d) (h₁ : a ≤ r) (h₂ : r ≤ b) :
    radialProfile a c b d (radialProfile a b c d r) = r := by
  -- on `[a, b]` the profile is the rescaling of `[a, b]` onto `[a, c]`
  let φ := (iccHomeoI a b hab).trans (iccHomeoI a c hac).symm
  have hφ (x : Icc a b) : radialProfile a b c d x = φ x := by
    rw [radialProfile_of_mem_left hbd x.property.1 x.property.2]
    simp [φ]
    ring
  have hψ (y : Icc a c) : radialProfile a c b d y = φ.symm y := by
    rw [radialProfile_of_mem_left hcd y.property.1 y.property.2]
    simp [φ]
    ring
  rw [hφ ⟨r, h₁, h₂⟩, hψ, φ.symm_apply_apply]

/-- For `a < b < d` and `a < c < d`, the profiles with `b` and `c` exchanged are inverse to one
another. -/
@[simp]
theorem radialProfile_radialProfile (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d)
    (r : ℝ) : radialProfile a c b d (radialProfile a b c d r) = r := by
  rcases le_total r a with h | h
  · rw [radialProfile_of_le hab.le h, radialProfile_of_le hac.le h]
  rcases le_total r b with h' | h'
  · exact radialProfile_radialProfile_of_mem_left hab hbd hac hcd h h'
  rcases le_total r d with h'' | h''
  · have key := radialProfile_radialProfile_of_mem_left (a := -d) (b := -b) (c := -c) (d := -a)
      (r := -r) (neg_lt_neg hbd) (neg_lt_neg hab) (neg_lt_neg hcd) (neg_lt_neg hac)
      (neg_le_neg h'') (neg_le_neg h')
    rw [radialProfile_neg, radialProfile_neg, neg_inj] at key
    exact key
  · rw [radialProfile_of_ge hbd.le h'', radialProfile_of_ge hcd.le h'']

/-- For `a ≤ b < d` and `a ≤ c`, the profile maps `(-∞, b]` into `(-∞, c]`. -/
theorem radialProfile_le_of_le (hab : a ≤ b) (hbd : b < d) (hac : a ≤ c) (hr : r ≤ b) :
    radialProfile a b c d r ≤ c := by
  rcases le_total r a with h | h
  · rw [radialProfile_of_le hab h]
    exact h.trans hac
  have := radialProfile_mem_uIcc_of_mem_left (c := c) hbd h hr
  rw [uIcc_of_le hac] at this
  exact this.2

/-- The profile vanishes at `0` if `0 ≤ a ≤ b`. -/
@[simp]
theorem radialProfile_zero (ha : 0 ≤ a) (hab : a ≤ b) : radialProfile a b c d 0 = 0 :=
  radialProfile_of_le hab ha

/-- The profile is positive on the positive reals if `0 ≤ a ≤ b ≤ d` and `0 < c`. -/
theorem radialProfile_pos (ha : 0 ≤ a) (hab : a ≤ b) (hbd : b ≤ d) (hc : 0 < c) (hr : 0 < r) :
    0 < radialProfile a b c d r := by
  rcases hbd.eq_or_lt with rfl | hbd
  · simpa [radialProfile_def] using hr
  rcases le_or_gt b c with hbc | hbc
  · rw [radialProfile_def]
    exact add_pos_of_pos_of_nonneg hr (mul_nonneg (sub_nonneg.2 hbc) (le_max_left _ _))
  rcases le_or_gt r a with h | h
  · rwa [radialProfile_of_le hab h]
  rcases le_total r b with h' | h'
  · have hba : 0 < b - a := by linarith
    have e : a + (r - a) * ((c - a) / (b - a)) = (a * (b - r) + c * (r - a)) / (b - a) := by
      field_simp
      ring
    rw [radialProfile_of_mem_left hbd h.le h', e]
    exact div_pos (add_pos_of_nonneg_of_pos (mul_nonneg ha (sub_nonneg.2 h'))
      (mul_pos hc (sub_pos.2 h))) hba
  · have hm : max 0 (min ((r - a) / (b - a)) ((d - r) / (d - b))) ≤ 1 :=
      max_le zero_le_one ((min_le_right _ _).trans ((div_le_one (sub_pos.2 hbd)).2 (by linarith)))
    have := mul_le_mul_of_nonpos_left hm (sub_nonpos.2 hbc.le)
    rw [radialProfile_def]
    linarith

end TauCeti

/-- The profile depends continuously on the four parameters and the argument, as long as the two
denominators do not vanish. -/
theorem Continuous.radialProfile {Q : Type*} [TopologicalSpace Q] {a b c d r : Q → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (hr : Continuous r) (hab : ∀ q, b q - a q ≠ 0) (hbd : ∀ q, d q - b q ≠ 0) :
    Continuous fun q => TauCeti.radialProfile (a q) (b q) (c q) (d q) (r q) := by
  simp only [TauCeti.radialProfile_def]
  exact hr.add ((hc.sub hb).mul (continuous_const.max
    (((hr.sub ha).div (hb.sub ha) hab).min ((hd.sub hr).div (hd.sub hb) hbd))))
