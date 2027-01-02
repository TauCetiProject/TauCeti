/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The piecewise linear radial profile

For `a < b < d` and any `c`, the function `radialProfile a b c d` is the identity outside
`[a, d]`, sends `b` to `c`, and is affine on `[a, b]` and on `[b, d]`. When also `a < c < d`, it is
inverted by `radialProfile a c b d`. Used as the profile of `TauCeti.radialMap`, it pushes the ball
of radius `b` onto the ball of radius `c` without moving points outside the ball of radius `d`.

## Main definitions

* `TauCeti.radialProfile`: the piecewise linear profile.

## References

* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199.
* Ported from `Novikov/Microbundle/Kister.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu,
  and generalised from `ℝⁿ` with the supremum norm to finite dimensional real normed spaces.
-/

public section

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

/-- On `[a, b]` the profile is the affine function from `a` to `c`. -/
theorem radialProfile_of_mem_left (hab : a < b) (hbd : b < d) (h₁ : a ≤ r) (h₂ : r ≤ b) :
    radialProfile a b c d r = a + (r - a) * ((c - a) / (b - a)) := by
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

/-- The profile sends `b` to `c`. -/
@[simp]
theorem radialProfile_apply_knot (hab : a < b) (hbd : b < d) :
    radialProfile a b c d b = c := by
  rw [radialProfile_of_mem_left hab hbd hab.le le_rfl,
    mul_div_cancel₀ _ (sub_pos.mpr hab).ne', add_sub_cancel]

/-- The affine function on `[u, v]` with values `p` at `u` and `q` at `v` stays between them when
`p ≤ q`. -/
private theorem affine_mem_Icc {u v p q : ℝ} (huv : u < v) (hpq : p ≤ q) (h₁ : u ≤ r)
    (h₂ : r ≤ v) : p + (r - u) * ((q - p) / (v - u)) ∈ Set.Icc p q := by
  have hv : 0 < v - u := by linarith
  have hslope : 0 ≤ (q - p) / (v - u) := div_nonneg (by linarith) hv.le
  refine ⟨le_add_of_nonneg_right (mul_nonneg (by linarith) hslope), ?_⟩
  have := mul_le_mul_of_nonneg_right (show r - u ≤ v - u by linarith) hslope
  rw [mul_div_cancel₀ _ hv.ne'] at this
  linarith

/-- The profiles with `b` and `c` exchanged are inverse to one another. -/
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
  · obtain ⟨h₁, h₂⟩ := affine_mem_Icc hab hac.le h h'
    rw [radialProfile_of_mem_left hab hbd h h', radialProfile_of_mem_left hac hcd h₁ h₂]
    field_simp
    ring
  rcases le_total r d with h'' | h''
  · obtain ⟨h₁, h₂⟩ := affine_mem_Icc hbd hcd.le h' h''
    rw [radialProfile_of_mem_right hab hbd h' h'', radialProfile_of_mem_right hac hcd h₁ h₂]
    field_simp
    ring
  · rw [radialProfile_of_ge hbd.le h'', radialProfile_of_ge hcd.le h'']

/-- The profile maps `(-∞, b]` into `(-∞, c]`. -/
theorem radialProfile_le_of_le (hab : a < b) (hbd : b < d) (hac : a ≤ c) (hr : r ≤ b) :
    radialProfile a b c d r ≤ c := by
  rcases le_total r a with h | h
  · rw [radialProfile_of_le hab.le h]
    exact h.trans hac
  rw [radialProfile_of_mem_left hab hbd h hr]
  exact (affine_mem_Icc hab hac h hr).2

/-- The profile vanishes at `0` if `a` is nonnegative. -/
@[simp]
theorem radialProfile_zero (ha : 0 ≤ a) (hab : a ≤ b) : radialProfile a b c d 0 = 0 :=
  radialProfile_of_le hab ha

/-- The profile is positive on the positive reals. -/
theorem radialProfile_pos (ha : 0 ≤ a) (hab : a < b) (hbd : b < d) (hac : a < c) (hr : 0 < r) :
    0 < radialProfile a b c d r := by
  rcases le_total r a with h | h
  · rwa [radialProfile_of_le hab.le h]
  rcases le_total r b with h' | h'
  · rw [radialProfile_of_mem_left hab hbd h h']
    rcases ha.lt_or_eq with ha' | ha'
    · exact add_pos_of_pos_of_nonneg ha'
        (mul_nonneg (by linarith) (div_nonneg (by linarith) (by linarith)))
    · exact add_pos_of_nonneg_of_pos ha
        (mul_pos (by linarith) (div_pos (by linarith) (by linarith)))
  rcases le_total r d with h'' | h''
  · rcases le_total c d with hcd | hcd
    · rw [radialProfile_of_mem_right hab hbd h' h'']
      exact add_pos_of_pos_of_nonneg (by linarith)
        (mul_nonneg (by linarith) (div_nonneg (by linarith) (by linarith)))
    · rw [radialProfile_def]
      exact add_pos_of_pos_of_nonneg hr
        (mul_nonneg (by linarith) (le_max_left _ _))
  · rwa [radialProfile_of_ge hbd.le h'']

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
