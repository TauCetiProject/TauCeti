/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Convex.LogConcave
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.Exp.FirstMoment
import TauCeti.MeasureTheory.Measure.LogConcave

/-!
# The density at the barycenter of a one-dimensional log-concave function

A log-concave function `g` on `ℝ` with finite integral, such that `g(x) dx` has barycenter `0`,
satisfies `e⁻¹ ess sup g ≤ g(0)`. This is the one-dimensional case of Fradelizi's theorem on
the density at the barycenter. It is sharp: the exponential density moved to its barycenter,
`e^{-(x+1)} 1_{x ≥ -1}`, attains it.

## Proof

If the integral of `g` is `0`, then `ess sup g = 0`. Otherwise, let `x₁ > 0`; the case `x₁ < 0`
follows by reflection. The claim `g(x₁) ≤ e g(0)` is trivial when `g(x₁) ≤ g(0)`, so suppose
`g(0) < g(x₁)`. Then `g(0) > 0`: otherwise `g` would vanish on `(-∞, 0]`, by convexity of its
support, and the barycenter condition would force `g = 0` almost everywhere. With
`0 < g(0) < g(x₁)`, log-concavity bounds `g` below by the exponential `g(0)^{1 - x/x₁} g(x₁)^{x/x₁}`
on `[0, x₁]` and above by the same exponential on `(-∞, 0]`. If `g(x₁) > e g(0)`, the rate `a` of
that exponential exceeds `1/x₁`, and comparing the first moments of the positive and negative parts
gives `∫ x⁻ g < ∫ x⁺ g`, which contradicts the barycenter being `0`. Hence `g(x₁) ≤ e g(0)` for
every `x₁`, so `ess sup g ≤ e g(0)`.

## Main results

* `TauCeti.LogConcave.exp_neg_one_mul_essSup_le`: if `g(x) dx` has barycenter `0`, then
  `e⁻¹ ess sup g ≤ g(0)`.

## References

* M. Fradelizi, *Sections of convex bodies through their centroid*, Arch. Math. 69 (1997),
  515–522.
* S. Brazitikos, A. Giannopoulos, P. Valettas and B.-H. Vritsiou, *Geometry of Isotropic Convex
  Bodies*, Mathematical Surveys and Monographs 196, American Mathematical Society, 2014,
  Section 2.5.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.LogConcave

variable {g : ℝ → ℝ≥0∞}

/-- Log-concavity along the segment from `s < 0` to `x₁ > 0`, evaluated at `0`. -/
private theorem toReal_rpow_mul_toReal_rpow_le_zero (hg : LogConcave g) (hfin : ∀ x, g x ≠ ∞)
    {x₁ s : ℝ} (hx₁ : 0 < x₁) (hs : s < 0) :
    (g s).toReal ^ (x₁ / (x₁ - s)) * (g x₁).toReal ^ (-s / (x₁ - s)) ≤ (g 0).toReal := by
  have hxs : 0 < x₁ - s := by linarith
  have h := hg.toReal_rpow_mul_toReal_rpow_le (x := s) (y := x₁) (a := x₁ / (x₁ - s))
    (b := -s / (x₁ - s)) (div_pos hx₁ hxs).le (div_nonneg (by linarith) hxs.le)
    (by field_simp; ring) (hfin _)
  rwa [smul_eq_mul, smul_eq_mul,
    show x₁ / (x₁ - s) * s + -s / (x₁ - s) * x₁ = 0 by field_simp; ring] at h

/-- If a log-concave function on `ℝ` with nonzero integral has no larger first moment on the right
of `0` than on the left, and `g(0) < g(x₁)` for some `x₁ > 0`, then `g(0) ≠ 0`: otherwise `g`
would vanish on `(-∞, 0]` by convexity of its support, hence have no first moment there, hence
vanish almost everywhere. -/
private theorem ne_zero_of_lt (hg : LogConcave g) (h0 : ∫⁻ x, g x ≠ 0)
    (hE : ∫⁻ x, g x * ENNReal.ofReal x ≤ ∫⁻ x, g x * ENNReal.ofReal (-x))
    {x₁ : ℝ} (hx₁ : 0 < x₁) (hlt : g 0 < g x₁) : g 0 ≠ 0 := by
  intro hm0
  have hgm := hg.measurable
  have hneg (s : ℝ) (hs : s ≤ 0) : g s = 0 := by
    by_contra hs0
    exact Function.mem_support.1 (hg.convex_support.ordConnected.out
      (Function.mem_support.2 hs0) (Function.mem_support.2 (pos_of_gt hlt).ne') ⟨hs, hx₁.le⟩) hm0
  have hE0 : ∫⁻ x, g x * ENNReal.ofReal x = 0 := by
    refine le_antisymm (hE.trans_eq (lintegral_eq_zero_iff (by fun_prop) |>.2
      (.of_forall fun x ↦ ?_))) zero_le
    rcases le_or_gt x 0 with hx | hx
    · simp [hneg x hx]
    · simp [ENNReal.ofReal_of_nonpos (by linarith : -x ≤ 0)]
  have hae : ∀ᵐ x, g x = 0 := by
    filter_upwards [(lintegral_eq_zero_iff (by fun_prop)).1 hE0] with x hx
    rcases le_or_gt x 0 with hx0 | hx0
    · exact hneg x hx0
    · simpa [ENNReal.ofReal_eq_zero, not_le.2 hx0] using hx
  exact h0 (by simp [lintegral_congr_ae hae])

/-- On `(-∞, 0]`, a finite log-concave function lies below the exponential `m e^{a s}` through
its values `m = g(0) > 0` and `g(x₁)` at `0` and `x₁ > 0`. -/
private theorem le_ofReal_mul_exp_of_nonpos (hg : LogConcave g) (hfin : ∀ x, g x ≠ ∞)
    {x₁ s : ℝ} (hx₁ : 0 < x₁) (hm : 0 < (g 0).toReal) (hM : 0 < (g x₁).toReal) (hs : s ≤ 0) :
    g s ≤ ENNReal.ofReal ((g 0).toReal *
      Real.exp (Real.log ((g x₁).toReal / (g 0).toReal) / x₁ * s)) := by
  set m := (g 0).toReal
  set M := (g x₁).toReal
  set a := Real.log (M / m) / x₁ with ha_def
  rcases hs.eq_or_lt with rfl | hs
  · simp [m, ENNReal.ofReal_toReal (hfin 0)]
  rw [← ENNReal.ofReal_toReal (hfin s)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases (g s).toReal_nonneg.eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  have hxs : 0 < x₁ - s := by linarith
  have h := Real.log_le_log (by positivity) (toReal_rpow_mul_toReal_rpow_le_zero hg hfin hx₁ hs)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hpos, Real.log_rpow hM] at h
  rw [← Real.exp_log hpos, ← Real.exp_log hm, ← Real.exp_add, Real.exp_le_exp]
  have key : x₁ / (x₁ - s) *
      (Real.log (g s).toReal - (Real.log m + a * s)) =
      x₁ / (x₁ - s) * Real.log (g s).toReal + -s / (x₁ - s) * Real.log M - Real.log m := by
    rw [ha_def, Real.log_div hM.ne' hm.ne']
    field_simp
    ring
  have hcoef : 0 < x₁ / (x₁ - s) := div_pos hx₁ hxs
  nlinarith

/-- On `[0, x₁]`, a finite log-concave function lies above the exponential `m e^{a t}` through
its values `m = g(0) > 0` and `g(x₁)` at `0` and `x₁ > 0`. -/
private theorem ofReal_mul_exp_le_of_mem_Icc (hg : LogConcave g) (hfin : ∀ x, g x ≠ ∞)
    {x₁ t : ℝ} (hx₁ : 0 < x₁) (hm : 0 < (g 0).toReal) (hM : 0 < (g x₁).toReal)
    (ht : t ∈ Icc 0 x₁) :
    ENNReal.ofReal ((g 0).toReal *
      Real.exp (Real.log ((g x₁).toReal / (g 0).toReal) / x₁ * t)) ≤ g t := by
  set m := (g 0).toReal
  set M := (g x₁).toReal
  set θ := t / x₁
  have hθ0 : 0 ≤ θ := div_nonneg ht.1 hx₁.le
  have hθ1 : θ ≤ 1 := (div_le_one hx₁).2 ht.2
  have h := hg.toReal_rpow_mul_toReal_rpow_le (x := 0) (y := x₁) (sub_nonneg.2 hθ1) hθ0
    (by ring) (hfin _)
  rw [smul_eq_mul, smul_eq_mul,
    show (1 - θ) * 0 + θ * x₁ = t by simp only [θ]; field_simp; ring] at h
  rw [← ENNReal.ofReal_toReal (hfin t)]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) h)
  rw [Real.rpow_def_of_pos hm, Real.rpow_def_of_pos hM, ← Real.exp_add,
    ← Real.exp_log hm, ← Real.exp_add, Real.exp_log hm]
  congr 1
  rw [Real.log_div hM.ne' hm.ne']
  simp only [θ]
  field_simp
  ring

/-- **The one-dimensional comparison with exponential densities.** Let `g` be a log-concave
function on `ℝ` with finite nonzero integral, whose mass on the right of `0` has no larger first
moment than its mass on the left. Then `g(x₁) ≤ e g(0)` for every `x₁ > 0`.

If `L = log (g(x₁) / g(0)) > 0`, log-concavity gives `g(t) ≥ g(0) e^{L t / x₁}` on `[0, x₁]` and
`g(s) ≤ g(0) e^{L s / x₁}` for `s ≤ 0`, so the two first moments compare as
`g(0) (x₁ / L)² ((L - 1) e^L + 1) ≤ g(0) (x₁ / L)²`, which forces `L ≤ 1`. -/
private theorem le_exp_one_mul_of_pos (hg : LogConcave g) (h0 : ∫⁻ x, g x ≠ 0)
    (htop : ∫⁻ x, g x ≠ ∞) (hE : ∫⁻ x, g x * ENNReal.ofReal x ≤ ∫⁻ x, g x * ENNReal.ofReal (-x))
    {x₁ : ℝ} (hx₁ : 0 < x₁) : g x₁ ≤ ENNReal.ofReal (Real.exp 1) * g 0 := by
  have hfin := hg.ne_top h0 htop
  rcases le_or_gt (g x₁) (g 0) with h | hlt
  · exact h.trans (le_mul_of_one_le_left zero_le
      (ENNReal.one_le_ofReal.2 (Real.one_le_exp zero_le_one)))
  -- Now `0 < g(0) < g(x₁) < ∞`; set `L = log (g(x₁) / g(0))` and `a = L / x₁`.
  have hm : 0 < (g 0).toReal := ENNReal.toReal_pos (ne_zero_of_lt hg h0 hE hx₁ hlt) (hfin 0)
  have hmM : (g 0).toReal < (g x₁).toReal := ENNReal.toReal_strict_mono (hfin x₁) hlt
  have hM := hm.trans hmM
  have hL : 0 < Real.log ((g x₁).toReal / (g 0).toReal) :=
    Real.log_pos ((one_lt_div hm).2 hmM)
  have ha : 0 < Real.log ((g x₁).toReal / (g 0).toReal) / x₁ := div_pos hL hx₁
  -- Comparing the two first moments forces `L ≤ 1`.
  have hcmp := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    (((ofReal_le_lintegral_mul_ofReal_of_mul_exp_le hx₁.le <|
      ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
        ofReal_mul_exp_le_of_mem_Icc hg hfin hx₁ hm hM ht).trans hE).trans
      (lintegral_mul_ofReal_neg_le_of_le_mul_exp ha <|
        ae_restrict_of_forall_mem measurableSet_Iic fun s hs ↦
          le_ofReal_mul_exp_of_nonpos hg hfin hx₁ hm hM hs))
  set m := (g 0).toReal
  set M := (g x₁).toReal
  set L := Real.log (M / m)
  set a := L / x₁
  have hax : a * x₁ = L := by simp only [a]; field_simp
  rw [hax] at hcmp
  have hL1 : L ≤ 1 := by
    have h2 : (x₁ / a - 1 / a ^ 2) * Real.exp L ≤ 0 := by nlinarith
    have h3 := sub_nonpos.1 (nonpos_of_mul_nonpos_left h2 (Real.exp_pos L))
    rw [div_le_div_iff₀ ha (by positivity)] at h3
    nlinarith
  have hMm : M ≤ Real.exp 1 * m := by
    have := Real.exp_le_exp.2 hL1
    rwa [Real.exp_log (div_pos hM hm), div_le_iff₀ hm] at this
  rw [← ENNReal.ofReal_toReal (hfin x₁), ← ENNReal.ofReal_toReal (hfin 0),
    ← ENNReal.ofReal_mul (Real.exp_pos 1).le]
  exact ENNReal.ofReal_le_ofReal hMm

/-- **The density at the barycenter, in dimension one.** A log-concave function `g` on `ℝ` with
finite integral, such that the measure `g(x) dx` has barycenter `0`, satisfies
`e⁻¹ ess sup g ≤ g(0)`. The inequality is homogeneous in `g`, so no normalization is needed.
Equality holds for the exponential density `e^{-(x+1)} 1_{x ≥ -1}`, whose barycenter is `0`
(`TauCeti.exponentialPDF_inv_eq_exp_neg_one_mul_essSup`). -/
theorem exp_neg_one_mul_essSup_le (hg : LogConcave g) (htop : ∫⁻ x, g x ≠ ∞)
    (hbar : ∫ x, x ∂volume.withDensity g = 0) :
    ENNReal.ofReal (Real.exp (-1)) * essSup g volume ≤ g 0 := by
  have hgm := hg.measurable
  rcases eq_or_ne (∫⁻ x, g x) 0 with h0 | h0
  · simp [ENNReal.essSup_eq_zero_iff.2 ((lintegral_eq_zero_iff hgm).1 h0)]
  have := isFiniteMeasure_withDensity htop
  have hint : Integrable id (volume.withDensity g) :=
    ((Measure.HasLogConcaveDensity.of_withDensity hgm hg).memLp_id 2
      ENNReal.ofNat_ne_top).integrable one_le_two
  -- The barycenter condition says that the first moments on both sides of `0` agree.
  have hE : ∫⁻ x, g x * ENNReal.ofReal x = ∫⁻ x, g x * ENNReal.ofReal (-x) := by
    have h0 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint
    simp only [id] at h0
    rw [h0, sub_eq_zero,
      ENNReal.toReal_eq_toReal_iff' (by simpa using hint.lintegral_lt_top.ne)
        (by simpa using hint.neg.lintegral_lt_top.ne),
      lintegral_withDensity_eq_lintegral_mul₀ hgm.aemeasurable (by fun_prop),
      lintegral_withDensity_eq_lintegral_mul₀ hgm.aemeasurable (by fun_prop)] at hbar
    exact hbar
  -- The reflected density `x ↦ g (-x)` satisfies the same hypotheses.
  have hg' : LogConcave fun x ↦ g (-x) := by
    simpa [Function.comp_def] using hg.comp_affineMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ).toAffineMap
  have h0' : ∫⁻ x, g (-x) ≠ 0 := by rwa [lintegral_neg_eq_self]
  have htop' : ∫⁻ x, g (-x) ≠ ∞ := by rwa [lintegral_neg_eq_self]
  have hE' : ∫⁻ x, g (-x) * ENNReal.ofReal x = ∫⁻ x, g (-x) * ENNReal.ofReal (-x) := by
    calc ∫⁻ x, g (-x) * ENNReal.ofReal x = ∫⁻ x, g x * ENNReal.ofReal (-x) := by
          rw [← lintegral_neg_eq_self]
          simp
      _ = ∫⁻ x, g x * ENNReal.ofReal x := hE.symm
      _ = ∫⁻ x, g (-x) * ENNReal.ofReal (-x) := by
          rw [← lintegral_neg_eq_self]
  have hle (x₁ : ℝ) : g x₁ ≤ ENNReal.ofReal (Real.exp 1) * g 0 := by
    rcases lt_trichotomy x₁ 0 with hx | rfl | hx
    · simpa using le_exp_one_mul_of_pos hg' h0' htop' hE'.le (neg_pos.2 hx)
    · exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 (Real.one_le_exp zero_le_one))
    · exact le_exp_one_mul_of_pos hg h0 htop hE.le hx
  calc ENNReal.ofReal (Real.exp (-1)) * essSup g volume
      ≤ ENNReal.ofReal (Real.exp (-1)) * (ENNReal.ofReal (Real.exp 1) * g 0) :=
        mul_le_mul_right (essSup_le_of_ae_le _ (.of_forall hle)) _
    _ = g 0 := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        simp

end TauCeti.LogConcave
