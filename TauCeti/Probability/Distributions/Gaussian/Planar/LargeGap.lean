/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Planar.Deformation
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Pi
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic
import TauCeti.Analysis.Convex.Quasiconvex
import TauCeti.Analysis.Convex.Subdifferential.Nonempty
import TauCeti.Probability.Distributions.Gaussian.MassDensity
import TauCeti.Probability.Distributions.Gaussian.MillsRatio
import TauCeti.Probability.Distributions.Gaussian.Planar.Mass
import TauCeti.Probability.Distributions.Gaussian.Planar.Tangent
import TauCeti.Probability.Distributions.Gaussian.Planar.TangentRadius

/-!
# Excluding large radial gaps in the planar Gaussian perimeter comparison

Fill the vertical lines over `(-x, x)` in the even hypograph of a profile on `(-w, w)`, and let `a`
be the half-width of the centered strip with the resulting Gaussian mass. At a point `(x, y)` of
the graph with `y ≥ 3/2`, the exponential comparison that controls the boundary terms is restricted
to `a² - x² ≤ y² + 3/2`. This file proves that bound for concave profiles when the strip with the
mass of the original hypograph has half-width `p` with `w² ≤ p² + log 4`.

Suppose the bound fails. The mass balance between the strips of half-widths `x`, `a` and `w`
bounds `x` from below in terms of `d = w² - x² - y²`. A supporting line at `(x, y)`, whose
half-plane contains the hypograph, bounds `x` from above in terms of `d`. The two bounds are
incompatible on the whole range `3/2 ≤ d ≤ 2 log 4`. This is an inequality in one variable, checked
by bisection and dyadic interval arithmetic in place of the table in the source.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. 27 (1999), 1922–1938, the claim in the proof of Theorem 2, pp. 1935–1938.
-/

public section

open ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace TauCeti.Probability

/-- The one-variable inequality that contradicts the tail estimate for `x² ≥ 1/2`. -/
private theorem tail_mul_exp_sub_lt_of_le_chord {x d : ℝ} (hx : 0 ≤ x) (hd : 3 / 2 ≤ d)
    (hd' : d ≤ 2 * log 4) (hxd : x ≤ √(2 * log 4 - d) + √(-2 * log (2 - 4 * exp (-d / 2)))) :
    √(2 * π) * (√(x ^ 2 + 4) + x) * (exp (-(3 / 4)) - exp (-d / 2)) <
      2 * (1 - exp (-(15 / 8))) := by
  have he : 0 ≤ exp (-(3 / 4)) - exp (-d / 2) := sub_nonneg.2 (exp_le_exp.2 (by linarith))
  have hd₁ : 1.5 ≤ d := by linarith
  have hd₂ : d ≤ 2.7726 := by
    rw [log_four_eq] at hd'
    linarith [log_two_lt_d9]
  refine lt_of_le_of_lt (b := √(2 * π) * (√((√(2 * log 4 - d) +
    √(-2 * log (2 - 4 * exp (-d / 2)))) ^ 2 + 4) + (√(2 * log 4 - d) +
      √(-2 * log (2 - 4 * exp (-d / 2))))) * (exp (-(3 / 4)) - exp (-d / 2))) (by gcongr) ?_
  clear he hd hd' hxd hx
  dyadic_interval +kernel [prec := 20, binSplit := 7]

/-- The version of the one-variable inequality used for `x² ≤ 1/2`. -/
private theorem tail_mul_exp_sub_lt_of_le {x d : ℝ} (hx : x ≤ 0.7072) (hx0 : 0 ≤ x)
    (hd : 1 / 4 ≤ exp (-d / 2)) :
    √(2 * π) * (√(x ^ 2 + 4) + x) * (exp (-(3 / 4)) - exp (-d / 2)) <
      0.9393 * (2 * (1 - exp (-(15 / 8)))) := by
  generalize exp (-d / 2) = e at *
  dyadic_interval +kernel [prec := 20]

/-- The Birnbaum–Komatu lower bound for the Gaussian tail, with the difference of square root and
argument rationalized. -/
private theorem two_div_mul_gaussianPDFReal_le (x : ℝ) :
    2 / (√(x ^ 2 + 4) + x) * gaussianPDFReal 0 1 x ≤ 1 - cdf (gaussianReal 0 1) x := by
  have hpos : 0 < √(x ^ 2 + 4) + x := by
    have : |x| < √(x ^ 2 + 4) := lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
    linarith [neg_abs_le x]
  have hs : √(x ^ 2 + 4) ^ 2 = x ^ 2 + 4 := sq_sqrt (by positivity)
  have h : 2 / (√(x ^ 2 + 4) + x) = (√(x ^ 2 + 4) - x) / 2 := by
    rw [div_eq_div_iff hpos.ne' two_ne_zero]
    linear_combination -hs
  rw [h, ← millsRatio_mul_gaussianPDFReal]
  exact mul_le_mul_of_nonneg_right (sqrt_sq_add_four_sub_div_two_lt_millsRatio x).le
    (gaussianPDFReal_nonneg 0 1 x)

/-- If `a² ≥ x² + 15/4`, the interval `(x, a)` carries a definite fraction of the Gaussian tail
beyond `x`. -/
private theorem one_sub_cdf_mul_one_sub_exp_le {x a : ℝ} (hxa : x ≤ a)
    (hgap : x ^ 2 + 15 / 4 ≤ a ^ 2) :
    (1 - cdf (gaussianReal 0 1) x) * (1 - exp (-(15 / 8))) ≤
      cdf (gaussianReal 0 1) a - cdf (gaussianReal 0 1) x := by
  have h := one_sub_cdf_mul_gaussianPDFReal_sub_le hxa le_rfl
  have hφ : gaussianPDFReal 0 1 a ≤ exp (-(15 / 8)) * gaussianPDFReal 0 1 x := by
    simp only [gaussianPDFReal_zero_one]
    rw [mul_left_comm, ← exp_add]
    gcongr
    linarith
  have hT := sub_pos.2 (cdf_gaussianReal_lt_one 0 one_ne_zero x)
  refine le_of_mul_le_mul_right ?_ (gaussianPDFReal_pos 0 1 x one_ne_zero)
  nlinarith [mul_le_mul_of_nonneg_left hφ hT.le]

/-- The tail estimate at a point `(x, y)` with a large radial gap. -/
private theorem two_mul_div_mul_le_of_cdf_sub_le {x y a w : ℝ} (hx : 0 ≤ x)
    (hy : 3 / 2 ≤ y) (ha : 0 < a) (haw : a ≤ w) (hgap : x ^ 2 + y ^ 2 + 3 / 2 ≤ a ^ 2)
    (hmass : (1 - cdf (gaussianReal 0 1) y) *
      (cdf (gaussianReal 0 1) a - cdf (gaussianReal 0 1) x) ≤
        cdf (gaussianReal 0 1) w - cdf (gaussianReal 0 1) a) :
    2 * a / (√(y ^ 2 + 4) + y) * (2 * (1 - exp (-(15 / 8)))) ≤
      √(2 * π) * (√(x ^ 2 + 4) + x) *
        (exp (-(3 / 4)) - exp (-(w ^ 2 - x ^ 2 - y ^ 2) / 2)) := by
  have hxa : x ≤ a := le_of_sq_le_sq (by nlinarith) ha.le
  have hB : 0 < √(x ^ 2 + 4) + x := by positivity
  have hφx := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hφy := gaussianPDFReal_pos 0 1 y one_ne_zero
  have hE : 0 ≤ 1 - exp (-(15 / 8)) := sub_nonneg.2 (exp_le_one_iff.2 (by norm_num))
  have h1 := one_sub_cdf_mul_one_sub_exp_le hxa (by nlinarith)
  have h2 : a * (2 / (√(y ^ 2 + 4) + y) * gaussianPDFReal 0 1 y *
      (2 / (√(x ^ 2 + 4) + x) * gaussianPDFReal 0 1 x * (1 - exp (-(15 / 8))))) ≤
      gaussianPDFReal 0 1 a - gaussianPDFReal 0 1 w := by
    refine le_trans ?_ (mul_cdf_sub_le_gaussianPDFReal_sub haw)
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hmass) ha.le
    refine mul_le_mul (two_div_mul_gaussianPDFReal_le y) (le_trans ?_ h1) (by positivity)
      (sub_nonneg.2 (cdf_le_one _ _))
    exact mul_le_mul_of_nonneg_right (two_div_mul_gaussianPDFReal_le x) hE
  have hφw : gaussianPDFReal 0 1 w = √(2 * π) * gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y *
      exp (-(w ^ 2 - x ^ 2 - y ^ 2) / 2) := by
    simp only [gaussianPDFReal_zero_one]
    field_simp
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  have hφa : gaussianPDFReal 0 1 a ≤ √(2 * π) * gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y *
      exp (-(3 / 4)) := by
    simp only [gaussianPDFReal_zero_one]
    field_simp
    rw [← exp_add, ← exp_add, exp_le_exp]
    linarith
  rw [hφw] at h2
  have h3 := h2.trans (sub_le_sub_right hφa _)
  refine le_of_mul_le_mul_right ?_ (mul_pos hφx hφy)
  calc
    _ = (√(x ^ 2 + 4) + x) * (a * (2 / (√(y ^ 2 + 4) + y) * gaussianPDFReal 0 1 y *
      (2 / (√(x ^ 2 + 4) + x) * gaussianPDFReal 0 1 x * (1 - exp (-(15 / 8)))))) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 hB.le
    _ = _ := by ring

/-- A tangent whose half-plane has enough mass bounds the abscissa of its contact point. -/
private theorem le_chord_bound {x y s u p w k : ℝ} (hs : s = k * x + y)
    (hu : u = s / √(1 + k ^ 2)) (hd : log 4 < w ^ 2 - x ^ 2 - y ^ 2)
    (hstrip : w ^ 2 ≤ p ^ 2 + log 4)
    (hmix : 1 ≤ exp ((u ^ 2 - s ^ 2) / 2) / 2 + exp ((u ^ 2 - p ^ 2) / 2)) :
    w ^ 2 - x ^ 2 - y ^ 2 ≤ 2 * log 4 ∧
    x ≤ √(2 * log 4 - (w ^ 2 - x ^ 2 - y ^ 2)) +
      √(-2 * log (2 - 4 * exp (-(w ^ 2 - x ^ 2 - y ^ 2) / 2))) := by
  have hk : 0 < √(1 + k ^ 2) := by positivity
  have hk2 : √(1 + k ^ 2) ^ 2 = 1 + k ^ 2 := sq_sqrt (by positivity)
  have hu2 : u ^ 2 * (1 + k ^ 2) = s ^ 2 := by rw [hu, div_pow, hk2]; field_simp
  constructor
  · have he : exp ((u ^ 2 - s ^ 2) / 2) ≤ 1 :=
      exp_le_one_iff.mpr (by nlinarith [sq_nonneg (u * k)])
    have hl := (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 1 / 2)).mpr
      (show (1 / 2 : ℝ) ≤ exp ((u ^ 2 - p ^ 2) / 2) by linarith)
    rw [log_div (by norm_num) (by norm_num), log_one] at hl
    have huxy : u ^ 2 ≤ x ^ 2 + y ^ 2 := by
      refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 1 + k ^ 2)
      rw [hu2, hs]
      nlinarith [sq_nonneg (x - k * y)]
    rw [log_four_eq] at hstrip ⊢
    linarith
  · let ν : ℂ := ⟨k / √(1 + k ^ 2), 1 / √(1 + k ^ 2)⟩
    have hν : ‖ν‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
      field_simp
      rw [hk2]; ring
    have ha : ⟪(⟨x, y⟩ : ℂ), ν⟫ = u := by
      rw [Complex.inner]; simp [ν, hu, hs]; ring
    have hb : ⟪(⟨0, s⟩ : ℂ), ν⟫ = u := by
      rw [Complex.inner]; simp [ν, hu]; ring
    have h := norm_sub_le_of_tangent_exp_comparison hν (ha.trans hb.symm) hd hstrip
      (a := ⟨x, y⟩) (b := ⟨0, s⟩) (by rw [Complex.sq_norm, Complex.normSq_mk]; linarith)
      (by rw [ha, Complex.sq_norm, Complex.normSq_mk]; simpa [sq] using hmix)
    refine le_trans ?_ h
    simpa using (le_abs_self _).trans (Complex.abs_re_le_norm ((⟨x, y⟩ : ℂ) - ⟨0, s⟩))

/-- Comparison of the strip radius with the Mills ratio bound at height `y`. -/
private theorem le_two_mul_div {x y a : ℝ} (hy : 3 / 2 ≤ y) (ha : 0 < a)
    (hgap : x ^ 2 + y ^ 2 + 3 / 2 ≤ a ^ 2) :
    0.9393 ≤ 2 * a / (√(y ^ 2 + 4) + y) ∧
      (1 / 2 ≤ x ^ 2 → 1 ≤ 2 * a / (√(y ^ 2 + 4) + y)) := by
  have hA : 0 < √(y ^ 2 + 4) + y := by positivity
  have hs : √(y ^ 2 + 4) ^ 2 = y ^ 2 + 4 := sq_sqrt (by positivity)
  have hA2 : (√(y ^ 2 + 4) + y) ^ 2 ≤ 4 * (y ^ 2 + 2) := by
    nlinarith [sq_nonneg (√(y ^ 2 + 4) - y)]
  rw [le_div_iff₀ hA, le_div_iff₀ hA]
  refine ⟨le_of_sq_le_sq ?_ (by positivity), fun hx ↦ le_of_sq_le_sq ?_ (by positivity)⟩ <;>
    nlinarith

/-- **Exclusion of large radial gaps.** Write `Φ` for the standard normal distribution function.
Let `(x, y)` with `x ≥ 0` and `y ≥ 3/2` lie on the line of slope `-k` with vertical
intercept `s = k x + y ≥ 0`, at distance `u = s / √(1 + k²)` from the origin. Suppose
`2 Φ(p) - 1 ≤ 2 Φ(u) - Φ(s)`, the mass bound for a symmetric set below that line, and
`Φ(a) ≤ Φ(y) Φ(w) + (1 - Φ(y)) Φ(x)` with `0 ≤ a ≤ w`. If `w² ≤ p² + log 4`, then
`a² - x² ≤ y² + 3/2`. -/
theorem sq_sub_sq_le_sq_add_three_halves_of_tangent {x y a w p k : ℝ} (hx : 0 ≤ x)
    (hy : 3 / 2 ≤ y) (ha : 0 ≤ a) (haw : a ≤ w) (hp : 0 ≤ p) (hs0 : 0 ≤ k * x + y)
    (hstrip : w ^ 2 ≤ p ^ 2 + log 4)
    (hmass : cdf (gaussianReal 0 1) a ≤ cdf (gaussianReal 0 1) y * cdf (gaussianReal 0 1) w +
      (1 - cdf (gaussianReal 0 1) y) * cdf (gaussianReal 0 1) x)
    (htangent : 2 * cdf (gaussianReal 0 1) p - 1 ≤
      2 * cdf (gaussianReal 0 1) ((k * x + y) / √(1 + k ^ 2)) -
        cdf (gaussianReal 0 1) (k * x + y)) :
    a ^ 2 - x ^ 2 ≤ y ^ 2 + 3 / 2 := by
  by_contra! hgap
  have ha' : 0 < a := by nlinarith [sq_nonneg y, sq_nonneg x]
  have haw2 := pow_le_pow_left₀ ha haw 2
  have hlog : log 4 < 3 / 2 := by
    rw [log_four_eq]
    linarith [log_two_lt_d9]
  set s := k * x + y with hs
  have hus : s / √(1 + k ^ 2) ≤ s :=
    div_le_self hs0 (one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg k)))
  have hmix : 1 ≤ exp (((s / √(1 + k ^ 2)) ^ 2 - s ^ 2) / 2) / 2 +
      exp (((s / √(1 + k ^ 2)) ^ 2 - p ^ 2) / 2) := by
    have h := gaussianPDFReal_le_add_mul_of_one_sub_cdf_le (K := 1 / 2) hp hus (by norm_num)
      (by linarith)
    have hφ (v : ℝ) : gaussianPDFReal 0 1 v = gaussianPDFReal 0 1 (s / √(1 + k ^ 2)) *
        exp (((s / √(1 + k ^ 2)) ^ 2 - v ^ 2) / 2) := by
      simp only [gaussianPDFReal_zero_one]
      rw [mul_assoc, ← exp_add]
      congr 2
      ring
    rw [hφ p, hφ s] at h
    refine le_of_mul_le_mul_left ?_ (gaussianPDFReal_pos 0 1 (s / √(1 + k ^ 2)) one_ne_zero)
    linarith
  obtain ⟨hd, hchord⟩ := le_chord_bound hs rfl (w := w) (by linarith) hstrip hmix
  have hy1 := cdf_le_one (gaussianReal 0 1) y
  have hside := two_mul_div_mul_le_of_cdf_sub_le hx hy ha' haw (by linarith) (by
    nlinarith [monotone_cdf (gaussianReal 0 1) haw])
  obtain ⟨hr, hr'⟩ := le_two_mul_div (x := x) hy ha' (by linarith)
  have hE : 0 ≤ 2 * (1 - exp (-(15 / 8))) :=
    mul_nonneg zero_le_two (sub_nonneg.2 (exp_le_one_iff.2 (by norm_num)))
  rcases le_total (1 / 2) (x ^ 2) with hx2 | hx2
  · have h := tail_mul_exp_sub_lt_of_le_chord hx (by linarith) hd hchord
    nlinarith [mul_le_mul_of_nonneg_right (hr' hx2) hE]
  · have h := tail_mul_exp_sub_lt_of_le (x := x) (d := w ^ 2 - x ^ 2 - y ^ 2)
      (le_of_sq_le_sq (by norm_num; linarith) (by norm_num)) hx (by
        have : exp (-log 4) = 1 / 4 := by rw [exp_neg, exp_log (by norm_num)]; norm_num
        rw [← this, exp_le_exp]; linarith)
    nlinarith [mul_le_mul_of_nonneg_right hr hE]

namespace GaussianPlanar

/-- **Radial gaps of a concave profile.** Let `f` be an even concave profile on `(-w, w)` and let
`p = stripRadius w f 0` be the half-width of the centered strip with the Gaussian mass of its
hypograph. If `w² ≤ p² + log 4`, then at every `x ∈ [0, w)` with `f(x) ≥ 3/2`, the strip radius
`a` after filling the vertical lines over `(-x, x)` satisfies `a² - x² ≤ f(x)² + 3/2`. The
profile need not be differentiable. -/
theorem stripRadius_sq_sub_sq_le_of_concaveOn {w x : ℝ} {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioo (-w) w) f) (heven : ∀ t ∈ Ioo (-w) w, f (-t) = f t)
    (hx : x ∈ Ico 0 w) (hy : 3 / 2 ≤ f x) (hstrip : w ^ 2 ≤ stripRadius w f 0 ^ 2 + log 4) :
    stripRadius w f x ^ 2 - x ^ 2 ≤ f x ^ 2 + 3 / 2 := by
  have hw : 0 < w := hx.1.trans_lt hx.2
  have hsymm (t : ℝ) (ht : t ∈ Ioo (-w) w) : -t ∈ Ioo (-w) w :=
    ⟨neg_lt_neg ht.2, neg_lt.1 ht.1⟩
  have hsub (t : ℝ) (ht : t ∈ Ico 0 w) : t ∈ Ioo (-w) w := ⟨by linarith [ht.1], ht.2⟩
  have hanti : AntitoneOn f (Ico 0 w) := (hconc.quasiconcaveOn.antitoneOn_of_even hsymm heven).mono
    fun t ht ↦ ⟨hsub t ht, ht.1⟩
  have hcont := hconc.continuousOn isOpen_Ioo
  -- A supporting line at `x`, of slope `ℓ 1`, bounds the mass of the hypograph.
  obtain ⟨ℓ, hℓ⟩ := hconc.exists_continuousLinearMap_le_add (isOpen_Ioo.mem_nhds (hsub x hx))
    (hcont.continuousAt (isOpen_Ioo.mem_nhds (hsub x hx)))
  have hline (t : ℝ) (ht : t ∈ Ioo (-w) w) : f t ≤ f x + ℓ 1 * (t - x) := by
    have h : ℓ (t - x) = (t - x) * ℓ 1 := by simpa using ℓ.map_smul (t - x) 1
    linarith [hℓ t ht]
  have hmass := measureReal_prod_gaussianReal_le_of_reflection_of_halfPlane
    (A := {z : ℝ × ℝ | z.1 ∈ Ioo (-w) w ∧ z.2 ≤ f z.1}) (k := -ℓ 1) (s := -ℓ 1 * x + f x)
    (fun z hz ↦ ⟨hsymm _ hz.1, hz.2.trans_eq (heven _ hz.1).symm⟩)
    (fun z hz ↦ by linarith [hline _ hz.1, hz.2])
  rw [measureReal_prod_gaussianReal_even_hypograph one_ne_zero hw.le
    (hcont.aemeasurable measurableSet_Ioo)
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo heven)] at hmass
  have hr := stripRadius_mem_Icc f hx.2.le
  refine sq_sub_sq_le_sq_add_three_halves_of_tangent (k := -ℓ 1) hx.1 hy (hx.1.trans hr.1) hr.2
    (stripRadius_mem_Icc f hw.le).1 ?_ hstrip ?_ ?_
  · linarith [hline 0 (hsub 0 ⟨le_rfl, hw⟩), hanti ⟨le_rfl, hw⟩ hx hx.1]
  · rw [cdf_stripRadius]
    exact stripLevel_le_of_antitoneOn hx.2.le (hanti.mono (Ico_subset_Ico_left hx.1))
  · rw [cdf_stripRadius, stripLevel_def]
    linarith [cdf_gaussianReal_self 0 one_ne_zero]

end GaussianPlanar

end TauCeti.Probability
