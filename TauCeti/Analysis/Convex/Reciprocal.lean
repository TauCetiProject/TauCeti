/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Concave functions with reciprocal symmetry

For a concave function satisfying `w t = t ^ p * w t⁻¹` at positive arguments,
reciprocal symmetry controls the secants ending at `1`. This gives the scalar lower bound
`p - 1 ≤ b` whenever `w` majorizes the power difference
`|(1 + t) / 2| ^ p - b ^ p * |(1 - t) / 2| ^ p`.

This is the one-variable obstruction used to obtain sharp lower bounds for martingale
transform constants. No differentiability of the concave majorant is assumed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, pp. 337–343.
* D. L. Burkholder, *Boundary value problems and sharp inequalities for martingale
  transforms*, Ann. Probab. 12 (1984), §§14–15.
-/

public section

open Set Filter
open scoped Topology

namespace ConcaveOn

private lemma reciprocal_secant_gap_nonneg {w : ℝ → ℝ} {p a t : ℝ}
    (hw : ConcaveOn ℝ univ w) (hs : ∀ t > 0, w t = t ^ p * w t⁻¹)
    (hat : a < t) (ht : t < 1) (ht₀ : 0 < t) :
    0 ≤ t ^ p * w 1 + slope w 1 a * (t ^ (p - 1) - t ^ p) -
      w 1 - slope w 1 a * (t - 1) := by
  have ha : a < 1 := hat.trans ht
  have hinv : 1 < t⁻¹ := (one_lt_inv₀ ht₀).2 ht
  -- The secant gives a lower bound inside [a, 1] and an upper bound beyond 1.
  have hleft := hw.slope_anti (mem_univ 1)
    (by simp [ha.ne]) (by simp [ht.ne]) hat.le
  have hright := hw.slope_anti (mem_univ 1)
    (by simp [ha.ne]) (by simp [hinv.ne']) (ha.trans hinv).le
  rw [slope_def_field] at hleft hright
  have hl := (div_le_iff_of_neg (sub_neg.2 ht)).1 hleft
  have hr := (div_le_iff₀ (sub_pos.2 hinv)).1 hright
  have hmul := mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg ht₀.le p)
  rw [mul_sub, ← hs t ht₀] at hmul
  have hpow : t ^ p * t⁻¹ = t ^ (p - 1) := by
    rw [Real.rpow_sub_one ht₀.ne', div_eq_mul_inv]
  have hrewrite : t ^ p * (slope w 1 a * (t⁻¹ - 1)) =
      slope w 1 a * (t ^ (p - 1) - t ^ p) := by
    linear_combination slope w 1 a * hpow
  rw [hrewrite] at hmul
  linarith

/-- Reciprocal symmetry bounds the power exponent by every secant ending at `1`.
The exponent is arbitrary; only positive arguments are needed in the symmetry identity. -/
theorem mul_le_two_mul_slope_of_reciprocal {w : ℝ → ℝ} {p a : ℝ}
    (hw : ConcaveOn ℝ univ w) (hs : ∀ t > 0, w t = t ^ p * w t⁻¹) (ha : a < 1) :
    p * w 1 ≤ 2 * slope w 1 a := by
  let m := slope w 1 a
  -- Reciprocity bounds this smooth gap below by zero immediately to the left of 1.
  let g : ℝ → ℝ := fun t ↦ t ^ p * w 1 + m * (t ^ (p - 1) - t ^ p) -
    w 1 - m * (t - 1)
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ p) p 1 := by
    simpa using (Real.hasDerivAt_rpow_const (p := p) (x := 1) (Or.inl one_ne_zero))
  have hp' : HasDerivAt (fun t : ℝ ↦ t ^ (p - 1)) (p - 1) 1 := by
    simpa using (Real.hasDerivAt_rpow_const (p := p - 1) (x := 1) (Or.inl one_ne_zero))
  have hg : HasDerivAt g (p * w 1 - 2 * m) 1 := by
    convert ((hp.mul_const (w 1)).add ((hp'.sub hp).const_mul m)).sub_const (w 1) |>.sub
      ((hasDerivAt_id 1).sub_const 1 |>.const_mul m) using 1
    · ext t
      dsimp [g]
    · ring
  have hg₁ : g 1 = 0 := by simp [g]
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).1
    (hg.hasDerivWithinAt (s := Iio 1))
  have hle : p * w 1 - 2 * m ≤ 0 := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds ha).filter_mono nhdsWithin_le_nhds,
      (eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with t ht hat ht₀
    rw [slope_def_field, hg₁, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos
      (reciprocal_secant_gap_nonneg hw hs hat ht ht₀) (sub_nonpos.2 ht.le)
  linarith

end ConcaveOn

namespace TauCeti

/-- A concave reciprocal majorant of the scalar power difference forces the sharp
lower bound `p - 1 ≤ b`. This does not assume differentiability or contact with the obstacle. -/
theorem sub_one_le_of_concaveOn_reciprocal_majorant {p b : ℝ} (hp : 1 < p) (hb : 0 ≤ b)
    {w : ℝ → ℝ} (hw : ConcaveOn ℝ univ w)
    (hdom : ∀ t : ℝ, |(1 + t) / 2| ^ p - b ^ p * |(1 - t) / 2| ^ p ≤ w t)
    (hs : ∀ t : ℝ, t ≠ 0 → w t = |t| ^ p * w t⁻¹) : p - 1 ≤ b := by
  have hp₀ : p ≠ 0 := by linarith
  have hw₁ : 1 ≤ w 1 := by simpa [Real.zero_rpow hp₀] using hdom 1
  -- The obstacle vanishes at a, whereas its value at 1 is one.
  let a := (b - 1) / (b + 1)
  have hb₁ : 0 < b + 1 := by positivity
  have ha : a < 1 := (div_lt_one hb₁).2 (by linarith)
  have hwa : 0 ≤ w a := by
    have h₁ : (1 + a) / 2 = b / (b + 1) := by dsimp [a]; field_simp; ring
    have h₂ : (1 - a) / 2 = 1 / (b + 1) := by dsimp [a]; field_simp; ring
    have h := hdom a
    rw [h₁, h₂, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
      Real.div_rpow hb hb₁.le, Real.div_rpow zero_le_one hb₁.le, Real.one_rpow] at h
    simpa [div_eq_mul_inv] using h
  have hsec := hw.mul_le_two_mul_slope_of_reciprocal
    (p := p) (fun t ht ↦ by simpa [abs_of_pos ht] using hs t ht.ne') ha
  rw [slope_comm, slope_def_field, ← mul_div_assoc] at hsec
  have hsec' := (le_div_iff₀ (sub_pos.2 ha)).1 hsec
  have hden : 1 - a = 2 / (b + 1) := by dsimp [a]; field_simp; ring
  rw [hden] at hsec'
  have hbound : p * w 1 ≤ (b + 1) * w 1 := by
    have hstep : p * w 1 * 2 / (b + 1) ≤ 2 * w 1 := by
      rw [mul_div_assoc]
      nlinarith [hsec']
    have := (div_le_iff₀ hb₁).1 hstep
    nlinarith
  nlinarith

end TauCeti
