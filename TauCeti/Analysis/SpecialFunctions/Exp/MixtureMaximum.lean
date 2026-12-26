/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.Deriv.MeanValue

/-!
# Certifying quadratic exponential mixture bounds

For positive `p` and `h`, consider `R(t) = exp (-t / 2) - p * exp (-h * t² / 2)`.
For `p ≥ 1/2`, two derivative tests certify an upper bound for `R` on `t ≥ 1/h`: if
`R'(z) ≥ 0` and `R'(Z) ≤ 0`, with `0 < z < Z`, then every value at `t ≥ 1/h`
is at most `exp (-z / 2) - p * exp (-h * Z² / 2)`. Thus a finite collection of
exponential inequalities controls the entire unbounded part of a mixture bound.
The tests do not assert that `R` has a local maximum on the positive half-line: for
`p = h = 1/2` and `z = 2` they hold for every `Z > 2`, but `R` is decreasing there.

The logarithm of the ratio of the two terms in `R'` is concave on the positive
half-line. Its superlevel interval controls the sign changes of `R'`, including
the possible initial local minimum. This avoids assuming that `R` is unimodal.

These certificates apply to Gaussian perimeter estimates with `p` the Gaussian
distribution function and `h` the square of the Mills ratio.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. 27 (1999), 1922–1938, proof of Lemma 11.
-/

public section

open Set

namespace Real

private noncomputable def mixtureGap (p h t : ℝ) : ℝ :=
  exp (-t / 2) - p * exp (-h * t ^ 2 / 2)

private noncomputable def mixtureSlope (p h t : ℝ) : ℝ :=
  log t + log (2 * p * h) + t / 2 - h * t ^ 2 / 2

private theorem hasDerivAt_mixtureGap (p h t : ℝ) :
    HasDerivAt (mixtureGap p h)
      (-exp (-t / 2) / 2 + p * h * t * exp (-h * t ^ 2 / 2)) t := by
  unfold mixtureGap
  convert (((hasDerivAt_id t).neg.div_const 2).exp).sub
    (((((hasDerivAt_pow 2 t).const_mul (-h)).div_const 2).exp).const_mul p) using 1
  · ext s
    simp only [Pi.sub_apply]
    congr 2
  · simp only [Pi.neg_apply, id_eq]
    ring

private theorem concaveOn_mixtureSlope (p : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    ConcaveOn ℝ (Ioi 0) (mixtureSlope p h) := by
  have hlin : ConcaveOn ℝ (Ioi (0 : ℝ)) (fun t ↦ t / 2) := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm, id_eq] using
      (concaveOn_id (convex_Ioi (0 : ℝ))).smul (c := (2 : ℝ)⁻¹) (by positivity)
  have hquad : ConvexOn ℝ (Ioi (0 : ℝ)) (fun t ↦ h * t ^ 2 / 2) := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      ((convexOn_pow (𝕜 := ℝ) 2).subset Ioi_subset_Ici_self (convex_Ioi _)).smul
        (c := h / 2) (by positivity)
  exact ((strictConcaveOn_log_Ioi.concaveOn.add_const _).add hlin).sub hquad

private theorem deriv_mixtureGap_eq (hp : 0 < p) (hh : 0 < h) {t : ℝ} (ht : 0 < t) :
    deriv (mixtureGap p h) t =
      exp (-t / 2) / 2 * (exp (mixtureSlope p h t) - 1) := by
  rw [(hasDerivAt_mixtureGap p h t).deriv]
  have he : exp (-t / 2) * exp (mixtureSlope p h t) =
      2 * p * h * t * exp (-h * t ^ 2 / 2) := by
    rw [← exp_add]
    calc
      _ = exp (log t + log (2 * p * h) + (-h * t ^ 2 / 2)) := by
        congr 1
        unfold mixtureSlope
        ring
      _ = _ := by
        rw [exp_add, exp_add, exp_log ht, exp_log (by positivity : 0 < 2 * p * h)]
        ring
  nlinarith [he]

private theorem deriv_mixtureGap_nonneg_iff (hp : 0 < p) (hh : 0 < h) {t : ℝ}
    (ht : 0 < t) : 0 ≤ deriv (mixtureGap p h) t ↔ 0 ≤ mixtureSlope p h t := by
  rw [deriv_mixtureGap_eq hp hh ht, mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg,
    one_le_exp_iff]

private theorem deriv_mixtureGap_nonpos_iff (hp : 0 < p) (hh : 0 < h) {t : ℝ}
    (ht : 0 < t) : deriv (mixtureGap p h) t ≤ 0 ↔ mixtureSlope p h t ≤ 0 := by
  rw [deriv_mixtureGap_eq hp hh ht, ← mul_zero (exp (-t / 2) / 2),
    mul_le_mul_iff_right₀ (by positivity), sub_nonpos, exp_le_one_iff]
  simp only [mul_zero]

private theorem mixtureGap_le_of_le (hp : 0 < p) (hh : 0 < h) {u z t : ℝ}
    (hu : 0 < u) (hdu : 0 ≤ deriv (mixtureGap p h) u)
    (hdz : 0 ≤ deriv (mixtureGap p h) z) (hut : u ≤ t) (htz : t ≤ z) :
    mixtureGap p h t ≤ mixtureGap p h z := by
  have hz : 0 < z := hu.trans_le (hut.trans htz)
  have hu' := (deriv_mixtureGap_nonneg_iff hp hh hu).1 hdu
  have hz' := (deriv_mixtureGap_nonneg_iff hp hh hz).1 hdz
  have hmono : MonotoneOn (mixtureGap p h) (Icc u z) := by
    refine TauCeti.monotoneOn_of_hasDerivAt_nonneg (f' := deriv (mixtureGap p h))
      (convex_Icc _ _)
      (fun s _ ↦ (hasDerivAt_mixtureGap p h s).differentiableAt.hasDerivAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    apply (deriv_mixtureGap_nonneg_iff hp hh (hu.trans hs.1)).2
    exact (((concaveOn_mixtureSlope p hh.le).convex_ge 0).ordConnected.out
      ⟨hu, hu'⟩ ⟨hz, hz'⟩ ⟨hs.1.le, hs.2.le⟩).2
  exact hmono ⟨hut, htz⟩ (right_mem_Icc.2 (hut.trans htz)) htz

private theorem mixtureGap_le_of_ge (hp : 0 < p) (hh : 0 < h) {z Z t : ℝ}
    (hz : 0 < z) (hzZ : z < Z) (hdz : 0 ≤ deriv (mixtureGap p h) z)
    (hdZ : deriv (mixtureGap p h) Z ≤ 0) (hZt : Z ≤ t) :
    mixtureGap p h t ≤ mixtureGap p h Z := by
  have hz' := (deriv_mixtureGap_nonneg_iff hp hh hz).1 hdz
  have hZ' := (deriv_mixtureGap_nonpos_iff hp hh (hz.trans hzZ)).1 hdZ
  have hanti : AntitoneOn (mixtureGap p h) (Ici Z) := by
    refine TauCeti.antitoneOn_of_hasDerivAt_nonpos (f' := deriv (mixtureGap p h))
      (convex_Ici _)
      (fun s _ ↦ (hasDerivAt_mixtureGap p h s).differentiableAt.hasDerivAt) ?_
    intro s hs
    rw [interior_Ici] at hs
    apply (deriv_mixtureGap_nonpos_iff hp hh ((hz.trans hzZ).trans hs)).2
    exact ((concaveOn_mixtureSlope p hh.le).right_le_of_le_left'' hz
      ((hz.trans hzZ).trans hs) hzZ hs.le (hZ'.trans hz')).trans hZ'
  exact hanti (mem_Ici.mpr le_rfl) hZt hZt

/-- **A two-point upper bound for a quadratic exponential gap.** For `p ≥ 1/2`,
two derivative tests at `0 < z < Z` force `h > 0` and bound
`exp (-t/2) - p exp (-h t²/2)` for every `t ≥ 1/h` by the rectangle with corners `z,Z`.
No assertion about the derivative between or outside the test points is assumed. -/
theorem exp_neg_div_two_sub_mul_exp_neg_mul_sq_div_two_le_of_bounds {p h z Z : ℝ}
    (hp : 1 / 2 ≤ p) (hz : 0 < z) (hzZ : z < Z)
    (hdz : exp (-z / 2) / 2 ≤ p * h * z * exp (-h * z ^ 2 / 2))
    (hdZ : p * h * Z * exp (-h * Z ^ 2 / 2) ≤ exp (-Z / 2) / 2)
    {t : ℝ} (ht : h⁻¹ ≤ t) :
    exp (-t / 2) - p * exp (-h * t ^ 2 / 2) ≤
      exp (-z / 2) - p * exp (-h * Z ^ 2 / 2) := by
  have hp0 : 0 < p := by linarith
  have hh : 0 < h := (mul_pos_iff_of_pos_left hp0).1 <|
    (mul_pos_iff_of_pos_right hz).1 <|
      (mul_pos_iff_of_pos_right (exp_pos _)).1 ((half_pos (exp_pos _)).trans_le hdz)
  have hz' : 0 ≤ deriv (mixtureGap p h) z := by
    rw [(hasDerivAt_mixtureGap p h z).deriv]
    linarith
  have hZ' : deriv (mixtureGap p h) Z ≤ 0 := by
    rw [(hasDerivAt_mixtureGap p h Z).deriv]
    linarith
  have hu : 0 ≤ deriv (mixtureGap p h) h⁻¹ := by
    rw [(hasDerivAt_mixtureGap p h h⁻¹).deriv]
    have heq : -h * h⁻¹ ^ 2 / 2 = -h⁻¹ / 2 := by field_simp [hh.ne']
    rw [heq]
    rw [mul_assoc p h h⁻¹, mul_inv_cancel₀ hh.ne', mul_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (exp_pos (-h⁻¹ / 2)).le]
  have hrect {s : ℝ} (hsz : z ≤ s) (hsZ : s ≤ Z) :
      mixtureGap p h s ≤ exp (-z / 2) - p * exp (-h * Z ^ 2 / 2) := by
    have hs0 : 0 ≤ s := hz.le.trans hsz
    unfold mixtureGap
    apply sub_le_sub
    · exact exp_le_exp.2 (by linarith)
    · apply mul_le_mul_of_nonneg_left _ hp0.le
      apply exp_le_exp.2
      have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hsZ 2) hh.le
      linarith
  suffices hgap : mixtureGap p h t ≤ exp (-z / 2) - p * exp (-h * Z ^ 2 / 2) by
    simpa only [mixtureGap] using hgap
  rcases le_or_gt t z with htz | hzt
  · exact (mixtureGap_le_of_le hp0 hh (inv_pos.2 hh) hu hz' ht htz).trans
      (hrect le_rfl hzZ.le)
  · rcases le_or_gt t Z with htZ | hZt
    · exact hrect hzt.le htZ
    · exact (mixtureGap_le_of_ge hp0 hh hz hzZ hz' hZ' hZt.le).trans
        (hrect hzZ.le le_rfl)

end Real
