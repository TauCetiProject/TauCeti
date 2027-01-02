/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Beta.Basic
-- `TauCeti.Analysis.SpecialFunctions.Pow.Integral` is imported privately: it supplies the
-- substitution `TauCeti.setLIntegral_comp_mul_left_mul_rpow`, used only inside the proof of
-- `TauCeti.lintegral_ofReal_add_rpow_neg_mul_rpow`.
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Beta integrals as lower integrals

`TauCeti.integral_rpow_mul_one_add_rpow` evaluates Euler's second beta integral
`∫₀^∞ x ^ (a - 1) (1 + x) ^ (-(a + b)) dx = Β(a, b)` as a Bochner integral. Layer cake arguments
in `ℝ≥0∞` need it as a lower integral and with the shift `1` replaced by an arbitrary scale
`l > 0`: substituting `t = l x` gives

`∫₀^∞ (l + t) ^ (-p) t ^ (s - 1) dt = Β(s, p - s) l ^ (s - p)` for `0 < s < p`.

This is the integral to which the layer cake formula reduces the moment `∫ (g - l)₊ ^ s dμ` of
the part of a function above the height `l`, when the superlevel sets of `g` decay like
`t ^ (-p)`.

Euler's first beta integral
`∫_c^w (s - c) ^ (a - 1) (w - s) ^ (b - 1) ds = Β(a, b) (w - c) ^ (a + b - 1)` gives, by Tonelli's
theorem and the substitution `w = s + t`, the **beta convolution** of two powers against any
measurable `g ≥ 0`:

`∫₀^∞ ∫₀^∞ s ^ (a - 1) t ^ (b - 1) g(s + t) dt ds = Β(a, b) ∫₀^∞ w ^ (a + b - 1) g(w) dw`.

It is the identity behind semigroup laws `I^a I^b = I^{a+b}` of fractional integrals of
nonnegative functions, with no integrability hypotheses; for instance it composes two averages
of the heat semigroup in the composition formula for Riesz kernels.

## Main statements

* `TauCeti.lintegral_ofReal_add_rpow_neg_mul_rpow`: Euler's second beta integral at scale `l`, as
  a lower integral.
* `TauCeti.lintegral_Ioo_sub_rpow_mul_sub_rpow`: Euler's beta integral on an interval, as a lower
  integral.
* `TauCeti.lintegral_Ioo_rpow_mul_one_sub_rpow_ne_top_iff`: on `(0, 1)` that lower integral is
  finite exactly when both parameters are positive.
* `TauCeti.lintegral_rpow_mul_rpow_mul_add`: the beta convolution of two powers.
-/

public section

namespace TauCeti

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- **Euler's second beta integral at scale `l`**, as a lower integral: for `0 < s < p` and
`l > 0`,

`∫₀^∞ (l + t) ^ (-p) t ^ (s - 1) dt = Β(s, p - s) l ^ (s - p)`. -/
theorem lintegral_ofReal_add_rpow_neg_mul_rpow {s p l : ℝ} (hs : 0 < s) (hsp : s < p)
    (hl : 0 < l) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((l + t) ^ (-p)) * ENNReal.ofReal (t ^ (s - 1)) =
      ENNReal.ofReal (beta s (p - s) * l ^ (s - p)) := by
  -- At unit scale this is `TauCeti.integral_rpow_mul_one_add_rpow`.
  have hunit : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 + x) ^ (-p)) * ENNReal.ofReal (x ^ (s - 1)) =
      ENNReal.ofReal (beta s (p - s)) := by
    have hint := integrableOn_rpow_mul_one_add_rpow hs (sub_pos.2 hsp)
    rw [add_sub_cancel] at hint
    rw [← integral_rpow_mul_one_add_rpow hs (sub_pos.2 hsp), add_sub_cancel,
      ofReal_integral_eq_lintegral_ofReal hint]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx : 0 < x := hx
      rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx : 0 < x := hx
      positivity
  -- The substitution `t = l x` costs the factor `l ^ (-s)`.
  have hscale := setLIntegral_comp_mul_left_mul_rpow (fun t => ENNReal.ofReal ((l + t) ^ (-p))) hl
    (S := Ioi 0) (T := Ioi 0) (fun x => by simp [mul_pos_iff_of_pos_left hl]) (s - 1)
  have hleft : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((l + l * x) ^ (-p)) *
      ENNReal.ofReal (x ^ (s - 1)) =
        ENNReal.ofReal (l ^ (-p)) * ENNReal.ofReal (beta s (p - s)) := by
    rw [← hunit, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx : 0 < x := hx
    rw [show l + l * x = l * (1 + x) by ring, Real.mul_rpow hl.le (by positivity),
      ENNReal.ofReal_mul (by positivity), mul_assoc]
  rw [hleft, sub_add_cancel] at hscale
  have hinv : ENNReal.ofReal (l ^ s) * ENNReal.ofReal (l ^ (-s)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hl]
    simp
  calc _ = ENNReal.ofReal (l ^ s) * (ENNReal.ofReal (l ^ (-s)) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((l + t) ^ (-p)) * ENNReal.ofReal (t ^ (s - 1))) := by
        rw [← mul_assoc, hinv, one_mul]
    _ = _ := by
      rw [← hscale, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [sub_eq_add_neg s p, Real.rpow_add hl]
      ring

/-- **Euler's beta integral on an interval**, as a lower integral: for `0 < a`, `0 < b` and
`c < w`, `∫_c^w (s - c) ^ (a - 1) (w - s) ^ (b - 1) ds = Β(a, b) (w - c) ^ (a + b - 1)`. -/
theorem lintegral_Ioo_sub_rpow_mul_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {c w : ℝ}
    (hcw : c < w) :
    ∫⁻ s in Ioo c w, ENNReal.ofReal ((s - c) ^ (a - 1)) * ENNReal.ofReal ((w - s) ^ (b - 1)) =
      ENNReal.ofReal (beta a b * (w - c) ^ (a + b - 1)) := by
  rw [← integral_Ioo_sub_rpow_mul_sub_rpow ha hb hcw,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioo_sub_rpow_mul_sub_rpow ha hb c w)]
  · refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (sub_pos.2 hs.1).le _)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg (Real.rpow_nonneg (sub_pos.2 hs.1).le _)
      (Real.rpow_nonneg (sub_pos.2 hs.2).le _)

/-- The lower integral `∫₀¹ t ^ (a - 1) (1 - t) ^ (b - 1) dt` is finite if and only if `0 < a` and
`0 < b`. This is `TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff` for the lower integral. -/
theorem lintegral_Ioo_rpow_mul_one_sub_rpow_ne_top_iff {a b : ℝ} :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (a - 1)) * ENNReal.ofReal ((1 - t) ^ (b - 1)) ≠ ⊤ ↔
      0 < a ∧ 0 < b := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ t ^ (a - 1) * (1 - t) ^ (b - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_pos.2 ht.2).le _)
  rw [← integrableOn_rpow_mul_one_sub_rpow_iff, IntegrableOn,
    ← lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hnonneg]
  refine not_congr (Eq.congr_left (setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_))
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]

/-- **The beta convolution of two powers**, as a lower integral: for `0 < a`, `0 < b` and a
measurable `g : ℝ → ℝ≥0∞`,

`∫₀^∞ ∫₀^∞ s ^ (a - 1) t ^ (b - 1) g(s + t) dt ds = Β(a, b) ∫₀^∞ w ^ (a + b - 1) g(w) dw`.

No integrability is assumed: both sides may be infinite. This is the identity behind the
semigroup laws of fractional integrals of nonnegative functions. -/
theorem lintegral_rpow_mul_rpow_mul_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (s ^ (a - 1)) * ENNReal.ofReal (t ^ (b - 1)) * g (s + t) =
      ENNReal.ofReal (beta a b) * ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (a + b - 1)) * g w := by
  -- The integrand in the variables `(s, w) = (s, s + t)`, supported on `s < w`.
  set F : ℝ → ℝ → ℝ≥0∞ := fun s w ↦
    ENNReal.ofReal (s ^ (a - 1)) * ENNReal.ofReal ((w - s) ^ (b - 1)) * g w with hF
  set K : ℝ → ℝ → ℝ≥0∞ := fun s w ↦ if s < w then F s w else 0 with hK
  have hKm : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) measurable_const
  -- For fixed `s > 0`, the substitution `w = t + s` in the inner integral.
  have hleft : ∀ s ∈ Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (s ^ (a - 1)) * ENNReal.ofReal (t ^ (b - 1)) * g (s + t) =
        ∫⁻ w in Ioi (0 : ℝ), K s w := by
    intro s (hs : 0 < s)
    have hsub := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioi (a := (0 : ℝ)))
      (f := fun t ↦ t + s) (fun t _ ↦ ((hasDerivAt_id t).add_const s).hasDerivWithinAt)
      (add_left_injective s).injOn (F s)
    rw [image_add_const_Ioi, zero_add] at hsub
    have hKs : K s = (Ioi s).indicator (F s) := by
      ext w
      simp only [hK, indicator_apply, mem_Ioi]
    rw [hKs, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Ioi_inter_Ioi, max_eq_left hs.le, hsub]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [hF, abs_one, ENNReal.ofReal_one, one_mul, add_sub_cancel_right, add_comm s t]
  -- For fixed `w > 0`, the inner integral over `0 < s < w` is Euler's beta integral.
  have hright : ∀ w ∈ Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), K s w =
      ENNReal.ofReal (beta a b) * (ENNReal.ofReal (w ^ (a + b - 1)) * g w) := by
    intro w (hw : 0 < w)
    have hKw : (fun s ↦ K s w) = (Iio w).indicator (fun s ↦ F s w) := by
      ext s
      simp only [hK, indicator_apply, mem_Iio]
    rw [hKw, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, lintegral_mul_const _ (by fun_prop), ← mul_assoc,
      ← ENNReal.ofReal_mul (beta_pos ha hb).le]
    simpa only [sub_zero] using congrArg (· * g w) (lintegral_Ioo_sub_rpow_mul_sub_rpow ha hb hw)
  calc _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ w in Ioi (0 : ℝ), K s w :=
        setLIntegral_congr_fun measurableSet_Ioi hleft
    _ = ∫⁻ w in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), K s w :=
        lintegral_lintegral_swap hKm.aemeasurable
    _ = ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (beta a b) *
          (ENNReal.ofReal (w ^ (a + b - 1)) * g w) :=
        setLIntegral_congr_fun measurableSet_Ioi hright
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end TauCeti
