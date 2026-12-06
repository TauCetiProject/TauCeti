/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Segment
import TauCeti.Analysis.Complex.NormSq

/-!
# The real part along a semicircular geodesic

A geodesic line of `ℍ` running from the real point `e₀` to the real point `e₁` is the semicircle
on the diameter `[e₀, e₁]`. This file records that description as an equation and draws the
consequences that make the real part a coordinate along the line.

* `TauCeti.UpperHalfPlane.mem_range_geodesicLine_iff_normSq_eq`: the line consists of the points
  `z` with `|z|² = (e₀ + e₁) Re z - e₀ e₁`, that is `(Re z - e₀) (Re z - e₁) + (Im z)² = 0`.
* `TauCeti.UpperHalfPlane.normSq_sub_eq_of_mem_range_geodesicLine`: along the line, the squared
  distance `|z - c|²` to a real point `c` is an affine function of `Re z`, with slope
  `e₀ + e₁ - 2 c`. So a circle centred at `c` meets the line in at most one point unless it is
  concentric with it, and the side of the circle a point of the line lies on is read off from
  its real part.
* `TauCeti.UpperHalfPlane.injOn_re_range_geodesicLine`: a point of the line is determined by its
  real part.
* `TauCeti.UpperHalfPlane.geodesicSegment_eq_setOf_re_mem_uIcc`: the geodesic segment between two
  points of the line consists of the points of the line whose real part lies between theirs.

These are the computations used to cut a geodesic along the unit semicircles bounding a Ford
polygon.
-/

public section

open Set UpperHalfPlane
open scoped MatrixGroups OnePoint

namespace TauCeti.UpperHalfPlane

variable {g : PSL(2, ℝ)} {e₀ e₁ : ℝ}

/-- **A geodesic line between two real points is a semicircle.** The geodesic line running from
`e₀` to `e₁` consists of the points `z` of `ℍ` with `|z|² = (e₀ + e₁) Re z - e₀ e₁`, that is, on
the circle with diameter `[e₀, e₁]`. -/
theorem mem_range_geodesicLine_iff_normSq_eq (h₀ : g • ((0 : ℝ) : OnePoint ℝ) = e₀)
    (h₁ : g • (∞ : OnePoint ℝ) = e₁) (z : ℍ) :
    z ∈ range (geodesicLine g) ↔ Complex.normSq (z : ℂ) = (e₀ + e₁) * z.re - e₀ * e₁ := by
  obtain ⟨κ, hκ, hs⟩ := exists_sideForm_eq_of_smul_zero_of_smul_infty h₀ h₁
  have he : e₁ - e₀ ≠ 0 := by
    rw [sub_ne_zero]
    rintro rfl
    exact OnePoint.coe_ne_infty 0 (smul_left_cancel g (h₀.trans h₁.symm))
  rw [mem_range_geodesicLine_iff_sideForm_eq_zero, hs, mul_eq_zero,
    or_iff_right (mul_ne_zero hκ.ne' he), Complex.normSq_sub_ofReal, Complex.normSq_apply,
    coe_re, coe_im]
  constructor <;> intro h <;> linear_combination (-1 : ℝ) * h

/-- Along the geodesic line from `e₀` to `e₁`, the squared distance to a real point `c` is an
affine function of the real part, with slope `e₀ + e₁ - 2 c`. -/
theorem normSq_sub_eq_of_mem_range_geodesicLine (h₀ : g • ((0 : ℝ) : OnePoint ℝ) = e₀)
    (h₁ : g • (∞ : OnePoint ℝ) = e₁) {z : ℍ} (hz : z ∈ range (geodesicLine g)) (c : ℝ) :
    Complex.normSq ((z : ℂ) - c) = (e₀ + e₁ - 2 * c) * z.re + c ^ 2 - e₀ * e₁ := by
  have h := (mem_range_geodesicLine_iff_normSq_eq h₀ h₁ z).1 hz
  rw [Complex.normSq_apply, coe_re, coe_im] at h
  rw [Complex.normSq_sub_ofReal, coe_re, coe_im]
  linear_combination h

/-- **The real part is a coordinate along a semicircular geodesic**: two points of the geodesic
line from the real point `e₀` to the real point `e₁` with the same real part coincide. -/
theorem injOn_re_range_geodesicLine (h₀ : g • ((0 : ℝ) : OnePoint ℝ) = e₀)
    (h₁ : g • (∞ : OnePoint ℝ) = e₁) : InjOn UpperHalfPlane.re (range (geodesicLine g)) := by
  intro z hz w hw hre
  have hz' := (mem_range_geodesicLine_iff_normSq_eq h₀ h₁ z).1 hz
  have hw' := (mem_range_geodesicLine_iff_normSq_eq h₀ h₁ w).1 hw
  rw [Complex.normSq_apply, coe_re, coe_im] at hz' hw'
  -- the heights have the same square, and both are positive
  have him : z.im = w.im := by
    have hsq : (z.im - w.im) * (z.im + w.im) = 0 := by
      linear_combination hz' - hw' + (e₀ + e₁ - z.re - w.re) * hre
    exact sub_eq_zero.1 ((mul_eq_zero.1 hsq).resolve_right (add_pos z.im_pos w.im_pos).ne')
  exact UpperHalfPlane.ext (Complex.ext hre him)

/-- **Segments of a semicircular geodesic are real-part intervals.** For two points `z`, `w` of
the geodesic line running from the real point `e₀` to the real point `e₁ > e₀`, the geodesic
segment from `z` to `w` consists of the points of the line whose real part lies between `Re z`
and `Re w`. -/
theorem geodesicSegment_eq_setOf_re_mem_uIcc (h₀ : g • ((0 : ℝ) : OnePoint ℝ) = e₀)
    (h₁ : g • (∞ : OnePoint ℝ) = e₁) (h : e₀ < e₁) {z w : ℍ} (hz : z ∈ range (geodesicLine g))
    (hw : w ∈ range (geodesicLine g)) :
    geodesicSegment z w = {u | u ∈ range (geodesicLine g) ∧ u.re ∈ uIcc z.re w.re} := by
  obtain ⟨s, rfl⟩ := hz
  obtain ⟨t, rfl⟩ := hw
  have hmono := strictMono_re_geodesicLine h₀ h₁ h
  -- along the line, the real part is a strictly monotone function of the parameter
  have key (r : ℝ) : (geodesicLine g r).re ∈ uIcc (geodesicLine g s).re (geodesicLine g t).re ↔
      r ∈ uIcc s t := by
    simp only [mem_uIcc]
    constructor <;> rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    exacts [Or.inl ⟨hmono.le_iff_le.1 h₁, hmono.le_iff_le.1 h₂⟩,
      Or.inr ⟨hmono.le_iff_le.1 h₁, hmono.le_iff_le.1 h₂⟩,
      Or.inl ⟨hmono.monotone h₁, hmono.monotone h₂⟩, Or.inr ⟨hmono.monotone h₁, hmono.monotone h₂⟩]
  rw [geodesicSegment_geodesicLine]
  ext u
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, rfl⟩, (key r).2 hr⟩
  · rintro ⟨⟨r, rfl⟩, hr⟩
    exact ⟨r, (key r).1 hr, rfl⟩

end TauCeti.UpperHalfPlane
