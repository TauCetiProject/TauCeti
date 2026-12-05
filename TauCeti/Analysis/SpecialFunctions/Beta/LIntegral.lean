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
# Euler's second beta integral at an arbitrary scale, as a lower integral

`TauCeti.integral_rpow_mul_one_add_rpow` evaluates Euler's second beta integral
`∫₀^∞ x ^ (a - 1) (1 + x) ^ (-(a + b)) dx = Β(a, b)` as a Bochner integral. Layer cake arguments
in `ℝ≥0∞` need it as a lower integral and with the shift `1` replaced by an arbitrary scale
`l > 0`: substituting `t = l x` gives

`∫₀^∞ (l + t) ^ (-p) t ^ (s - 1) dt = Β(s, p - s) l ^ (s - p)` for `0 < s < p`.

This is the integral to which the layer cake formula reduces the moment `∫ (g - l)₊ ^ s dμ` of
the part of a function above the height `l`, when the superlevel sets of `g` decay like
`t ^ (-p)`.

The lemma sits in its own file rather than in `TauCeti.Analysis.SpecialFunctions.Beta.Basic`
because that file is close to the length limit and does not import the lower-integral
substitution API it uses.

## Main statements

* `TauCeti.lintegral_ofReal_add_rpow_neg_mul_rpow`: Euler's second beta integral at scale `l`, as
  a lower integral.
-/

public section

namespace TauCeti

open MeasureTheory ProbabilityTheory Set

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
    (S := Ioi 0) (T := Ioi 0) measurableSet_Ioi (fun x => by simp [mul_pos_iff_of_pos_left hl])
    Ioi_subset_Ici_self (s - 1)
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

end TauCeti
