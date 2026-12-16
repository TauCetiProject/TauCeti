/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import TauCeti.Analysis.Complex.NormSq

/-!
# Heights and separation of semicircles centred on the real axis

A point at height at least one lies outside every open unit half-disc centred on the real axis.
Two closed unit half-discs with real centres at least two apart are disjoint in the upper
half-plane.

Let `z ∈ ℍ` lie on or above the semicircle of centre `m ∈ ℝ` and radius `ρ`, that is
`ρ² ≤ |z - m|²`. This file bounds the height `Im z` from below when `Re z` lies between `m` and an
endpoint of an arc of that semicircle.

* If the endpoint is a point `p ∈ ℍ` of the semicircle, then `Im p ≤ Im z`
  (`TauCeti.UpperHalfPlane.im_le_im_of_normSq_sub_le`).
* If the endpoint is the real point `x` where the semicircle meets `ℝ`, the height is not bounded
  below near `x`, but it satisfies `ρ |Re z - x| ≤ (Im z)²`. Hence it is bounded below outside a
  horodisc at `x`: if `Im z ≤ K |z - x|²`, then `min ρ (1 / (2K)) ≤ Im z`
  (`TauCeti.UpperHalfPlane.min_le_im_of_sq_sub_eq`).

These are the estimates that make a convex polygon truncated at its ideal vertices compact.
-/

public section

open UpperHalfPlane

namespace TauCeti.UpperHalfPlane

/-- A point at height at least one lies on or outside the unit semicircle about a real centre. -/
theorem one_le_normSq_sub_of_one_le_im {z : ℍ} (h : 1 ≤ z.im) (c : ℝ) :
    1 ≤ Complex.normSq ((z : ℂ) - c) := by
  rw [Complex.normSq_sub_ofReal, coe_re, coe_im]
  nlinarith [sq_nonneg (z.re - c)]

/-- A point at height greater than one lies strictly outside the unit semicircle about a real
centre. -/
theorem one_lt_normSq_sub_of_one_lt_im {z : ℍ} (h : 1 < z.im) (c : ℝ) :
    1 < Complex.normSq ((z : ℂ) - c) := by
  rw [Complex.normSq_sub_ofReal, coe_re, coe_im]
  nlinarith [sq_nonneg (z.re - c)]

/-- Closed unit half-discs about real centres at least two apart are disjoint in `ℍ`. -/
theorem disjoint_setOf_normSq_sub_le_one {a b : ℝ} (h : a + 2 ≤ b ∨ b + 2 ≤ a) :
    Disjoint {z : ℍ | Complex.normSq ((z : ℂ) - a) ≤ 1}
      {z : ℍ | Complex.normSq ((z : ℂ) - b) ≤ 1} := by
  rw [Set.disjoint_left]
  intro z ha hb
  simp only [Set.mem_ofPred_eq, Complex.normSq_sub_ofReal, coe_re, coe_im] at ha hb
  -- The positive height prevents the two discs from touching in the upper half-plane.
  rcases h with hab | hba <;> nlinarith [z.im_pos, sq_nonneg (z.re - a + (z.re - b))]

/-- A point in the closed unit half-disc about `b` lies strictly outside the unit half-disc about
`a` when the two real centres are at least two apart. -/
theorem one_lt_normSq_sub_of_normSq_sub_le_one {a b : ℝ} {z : ℍ}
    (h : a + 2 ≤ b ∨ b + 2 ≤ a) (hb : Complex.normSq ((z : ℂ) - b) ≤ 1) :
    1 < Complex.normSq ((z : ℂ) - a) :=
  lt_of_not_ge fun ha ↦ Set.disjoint_left.mp (disjoint_setOf_normSq_sub_le_one h) ha hb

/-- A point `z ∈ ℍ` at least as far from `m ∈ ℝ` as `p ∈ ℍ`, that is, on or above the semicircle of
centre `m` through `p`, and whose real part lies between `Re p` and `m`, is at least as high as
`p`. -/
theorem im_le_im_of_normSq_sub_le {m : ℝ} {p z : ℍ}
    (h : Complex.normSq ((p : ℂ) - m) ≤ Complex.normSq ((z : ℂ) - m))
    (hre : (z.re - p.re) * (z.re - m) ≤ 0) : p.im ≤ z.im := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero, coe_re, coe_im] at h
  -- `Re z` is at least as close to `m` as `Re p`
  have hsq : (z.re - m) ^ 2 ≤ (p.re - m) ^ 2 := by nlinarith
  nlinarith [p.im_pos, z.im_pos]

/-- Above a semicircle of centre `m` and radius `ρ` ending at the real point `x`, a point `z` whose
real part lies between `x` and `m`, and which lies outside the horodisc `Im z > K |z - x|²` at `x`,
has height at least `min ρ (1 / (2K))`. -/
theorem min_le_im_of_sq_sub_eq {m ρ x K : ℝ} {z : ℍ}
    (hx : (x - m) ^ 2 = ρ ^ 2) (hz : ρ ^ 2 ≤ Complex.normSq ((z : ℂ) - m))
    (hre : (z.re - x) * (z.re - m) ≤ 0) (hh : z.im ≤ K * Complex.normSq ((z : ℂ) - x)) :
    min ρ (1 / (2 * K)) ≤ z.im := by
  have hy := z.im_pos
  have hK : 0 < K := pos_of_mul_pos_left (hy.trans_le hh) (Complex.normSq_nonneg _)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero, coe_re, coe_im] at hz hh
  by_contra hlt
  obtain ⟨hyρ, hyK⟩ := lt_min_iff.1 (not_le.1 hlt)
  rw [lt_div_iff₀ (by positivity)] at hyK
  set u := z.re - x
  set y := z.im
  nlinarith

end TauCeti.UpperHalfPlane
