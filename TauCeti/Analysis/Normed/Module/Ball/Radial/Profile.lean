/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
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

/-- Below `a` the profile is the identity. -/
theorem radialProfile_of_le (hab : a ≤ b) (hr : r ≤ a) : radialProfile a b c d r = r := by
  have h : (r - a) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [radialProfile_def, max_eq_left ((min_le_left _ _).trans h), mul_zero, add_zero]

/-- Above `d` the profile is the identity. -/
theorem radialProfile_of_ge (hbd : b ≤ d) (hr : d ≤ r) : radialProfile a b c d r = r := by
  have h : (d - r) / (d - b) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [radialProfile_def, max_eq_left ((min_le_right _ _).trans h), mul_zero, add_zero]

/-- A profile whose middle value is not moved is the identity. -/
@[simp]
theorem radialProfile_self (a b d r : ℝ) : radialProfile a b b d r = r := by
  rw [radialProfile_def, sub_self, zero_mul, add_zero]

/-- On `[a, b]` with `a < b` the profile is the affine function taking `a` to `a` and `b` to `c`;
when `a = b` the interval is the point `a`, which it fixes. -/
theorem radialProfile_of_mem_left (hbd : b < d) (h₁ : a ≤ r) (h₂ : r ≤ b) :
    radialProfile a b c d r = a + (r - a) * ((c - a) / (b - a)) := by
  rcases (h₁.trans h₂).eq_or_lt with rfl | hab
  · obtain rfl := le_antisymm h₂ h₁
    rw [radialProfile_of_le le_rfl le_rfl, sub_self, zero_mul, add_zero]
  have hb : 0 < b - a := by linarith
  have hd : 0 < d - b := by linarith
  have h0 : 0 ≤ (r - a) / (b - a) := div_nonneg (by linarith) hb.le
  have h1 : (r - a) / (b - a) ≤ 1 := (div_le_one hb).mpr (by linarith)
  have h2 : 1 ≤ (d - r) / (d - b) := (one_le_div hd).mpr (by linarith)
  rw [radialProfile_def, min_eq_left (h1.trans h2), max_eq_right h0]
  field_simp
  ring

/-- On `[b, d]` the profile is the affine function from `c` to `d`. -/
theorem radialProfile_of_mem_right (hab : a < b) (hbd : b < d) (h₁ : b ≤ r) (h₂ : r ≤ d) :
    radialProfile a b c d r = c + (r - b) * ((d - c) / (d - b)) := by
  have hb : 0 < b - a := by linarith
  have hd : 0 < d - b := by linarith
  have h0 : 0 ≤ (d - r) / (d - b) := div_nonneg (by linarith) hd.le
  have h1 : (d - r) / (d - b) ≤ 1 := (div_le_one hd).mpr (by linarith)
  have h2 : 1 ≤ (r - a) / (b - a) := (one_le_div hb).mpr (by linarith)
  rw [radialProfile_def, min_eq_right (h1.trans h2), max_eq_right h0]
  field_simp
  ring

/-- The profile sends `b` to `c` if `b ≠ a` and `d ≠ b`. -/
@[simp]
theorem radialProfile_apply_knot (hab : b - a ≠ 0) (hbd : d - b ≠ 0) :
    radialProfile a b c d b = c := by
  rw [radialProfile_def, div_self hab, div_self hbd, min_self, max_eq_right zero_le_one, mul_one,
    add_sub_cancel]

/-- For `a ≤ c`, the profile maps `[a, b]` into `[a, c]`. -/
theorem radialProfile_mem_Icc_of_mem_left (hbd : b < d) (hac : a ≤ c) (h₁ : a ≤ r)
    (h₂ : r ≤ b) : radialProfile a b c d r ∈ Icc a c := by
  have h := lineMap_div_mem_uIcc (a := a) (b := c) (sub_nonneg.2 h₁) (sub_le_sub_right h₂ a)
  rw [uIcc_of_le hac, AffineMap.lineMap_apply_ring'] at h
  rw [radialProfile_of_mem_left hbd h₁ h₂]
  convert h using 1
  ring

/-- For `c ≤ d`, the profile maps `[b, d]` into `[c, d]`. -/
theorem radialProfile_mem_Icc_of_mem_right (hab : a < b) (hcd : c ≤ d) (h₁ : b ≤ r)
    (h₂ : r ≤ d) : radialProfile a b c d r ∈ Icc c d := by
  rcases (h₁.trans h₂).eq_or_lt with rfl | hbd
  · obtain rfl := le_antisymm h₂ h₁
    rw [radialProfile_of_ge le_rfl le_rfl]
    exact right_mem_Icc.2 hcd
  have h := lineMap_div_mem_uIcc (a := c) (b := d) (sub_nonneg.2 h₁) (sub_le_sub_right h₂ b)
  rw [uIcc_of_le hcd, AffineMap.lineMap_apply_ring'] at h
  rw [radialProfile_of_mem_right hab hbd h₁ h₂]
  convert h using 1
  ring

/-- The profiles with `b` and `c` exchanged are inverse to one another. -/
@[simp]
theorem radialProfile_radialProfile (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d)
    (r : ℝ) : radialProfile a c b d (radialProfile a b c d r) = r := by
  -- the four slopes are nonzero
  have : 0 < b - a := by linarith
  have : 0 < d - b := by linarith
  have : 0 < c - a := by linarith
  have : 0 < d - c := by linarith
  rcases le_total r a with h | h
  · rw [radialProfile_of_le hab.le h, radialProfile_of_le hac.le h]
  rcases le_total r b with h' | h'
  · obtain ⟨h₁, h₂⟩ := radialProfile_mem_Icc_of_mem_left (c := c) hbd hac.le h h'
    rw [radialProfile_of_mem_left hbd h h'] at h₁ h₂ ⊢
    rw [radialProfile_of_mem_left hcd h₁ h₂]
    field_simp
    ring
  rcases le_total r d with h'' | h''
  · obtain ⟨h₁, h₂⟩ := radialProfile_mem_Icc_of_mem_right (c := c) hab hcd.le h' h''
    rw [radialProfile_of_mem_right hab hbd h' h''] at h₁ h₂ ⊢
    rw [radialProfile_of_mem_right hac hcd h₁ h₂]
    field_simp
    ring
  · rw [radialProfile_of_ge hbd.le h'', radialProfile_of_ge hcd.le h'']

/-- For `a ≤ c`, the profile maps `(-∞, b]` into `(-∞, c]`. -/
theorem radialProfile_le_of_le (hab : a ≤ b) (hbd : b < d) (hac : a ≤ c) (hr : r ≤ b) :
    radialProfile a b c d r ≤ c := by
  rcases le_total r a with h | h
  · rw [radialProfile_of_le hab h]
    exact h.trans hac
  exact (radialProfile_mem_Icc_of_mem_left hbd hac h hr).2

/-- The profile vanishes at `0` if `0 ≤ a ≤ b`. -/
@[simp]
theorem radialProfile_zero (ha : 0 ≤ a) (hab : a ≤ b) : radialProfile a b c d 0 = 0 :=
  radialProfile_of_le hab ha

/-- The profile is positive on the positive reals if `0 ≤ a ≤ b ≤ d` and `0 < c`. -/
theorem radialProfile_pos (ha : 0 ≤ a) (hab : a ≤ b) (hbd : b ≤ d) (hc : 0 < c) (hr : 0 < r) :
    0 < radialProfile a b c d r := by
  rcases hbd.eq_or_lt with rfl | hbd
  · rwa [radialProfile_def, sub_self, div_zero, max_eq_left (min_le_right _ _), mul_zero, add_zero]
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
