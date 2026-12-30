/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.VerticalStrip.PoissonKernel.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A common majorant for translates of the strip Poisson kernel

Let `P(u, t) = sin (π u) / (2 (cosh (π t) - cos (π u)))` be the Poisson kernel of the unit strip
(`TauCeti.Complex.HadamardThreeLines.stripPoissonKernel`). As `u` ranges over a compact subset of
`(0, 1)`, each kernel can be translated so that all of them lie below one integrable function whose
integral is explicit.

In the half-plane coordinate `σ = exp (π t)`, the density `P(u, t) dt` is a Cauchy density centred
at `cos (π u)` of width `sin (π u)`. A translation in `t` is a dilation in `σ`, and it can bring the
width to any prescribed value. If the width is between `1 / A` and `1` and the centre is at most `τ`
times the width, the density is at most `A / π` for `σ ≤ τ`, and at most `A` times the Cauchy
density of width one centred at `τ` for `σ ≥ τ`.

* `TauCeti.Complex.HadamardThreeLines.stripPoissonMajorant`: the majorant in the coordinate `t`,
  the function `A exp (π t) / (1 + max (exp (π t) - τ) 0 ^ 2)`.
* `TauCeti.Complex.HadamardThreeLines.stripPoissonKernel_add_le`: it lies above the translate
  `P(u, · + s)` for `0 < u < 1` with `cos (π u) ≤ τ sin (π u)` and all `s` with
  `sin (π u) ≤ exp (π s) ≤ A sin (π u)`.
* `TauCeti.Complex.HadamardThreeLines.exists_int_forall_stripPoissonKernel_add_le`: if the
  translations are restricted to an arithmetic progression of step `δ > 0`, one of them has the
  required size with `A = exp (π δ)`. The same translation serves the kernels `P(u, ·)` and
  `P(1 - u, ·)` of the two boundary lines, and `τ = tan (π α)` serves all `u` with
  `|u - 1 / 2| ≤ α < 1 / 2`.
* `TauCeti.Complex.HadamardThreeLines.stripPoissonMajorant_nonneg` and
  `TauCeti.Complex.HadamardThreeLines.continuous_stripPoissonMajorant`: the majorant is nonnegative
  for `0 ≤ A`, and continuous.
* `TauCeti.Complex.HadamardThreeLines.integrable_stripPoissonMajorant` and
  `TauCeti.Complex.HadamardThreeLines.lintegral_stripPoissonMajorant`: the majorant is integrable,
  and for `0 ≤ τ` its integral is `A (1 / 2 + τ / π)`.

So a Poisson integral over the boundary of the strip is an average, with weights below a fixed
integrable function, of the boundary values along arithmetic progressions
(`TauCeti.Complex.HadamardThreeLines.exists_int_forall_eq_integral_add_integral_horizontal`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 8.5.9, pp. 222–224.
-/

public section

open MeasureTheory Real Set
open scoped ENNReal

namespace TauCeti.Complex.HadamardThreeLines

/-- The function `t ↦ A exp (π t) / (1 + max (exp (π t) - τ) 0 ^ 2)`, a common majorant for
translates of the strip Poisson kernels `P(u, ·)` with `cos (π u) ≤ τ sin (π u)`
(`TauCeti.Complex.HadamardThreeLines.stripPoissonKernel_add_le`). -/
noncomputable def stripPoissonMajorant (τ A t : ℝ) : ℝ :=
  A * (exp (π * t) / (1 + max (exp (π * t) - τ) 0 ^ 2))

/-- The defining formula of `TauCeti.Complex.HadamardThreeLines.stripPoissonMajorant`. -/
theorem stripPoissonMajorant_def (τ A t : ℝ) :
    stripPoissonMajorant τ A t = A * (exp (π * t) / (1 + max (exp (π * t) - τ) 0 ^ 2)) := by
  rw [stripPoissonMajorant]

/-- For `0 ≤ A` the majorant `stripPoissonMajorant τ A` is nonnegative. -/
theorem stripPoissonMajorant_nonneg {A : ℝ} (hA : 0 ≤ A) (τ t : ℝ) :
    0 ≤ stripPoissonMajorant τ A t := by
  rw [stripPoissonMajorant_def]
  positivity

/-- The majorant `stripPoissonMajorant τ A` is continuous, for all `τ` and `A`. -/
@[fun_prop]
theorem continuous_stripPoissonMajorant (τ A : ℝ) : Continuous (stripPoissonMajorant τ A) := by
  rw [funext (stripPoissonMajorant_def τ A)]
  exact continuous_const.mul (.div (by fun_prop) (by fun_prop) fun t ↦ by positivity)

/-- **A common majorant for translates of the strip Poisson kernel.** Let `0 < u < 1` with
`cos (π u) ≤ τ sin (π u)`, and let `s` satisfy `sin (π u) ≤ exp (π s) ≤ A sin (π u)`. Then the
translate `t ↦ P(u, t + s)` of the kernel is at most `stripPoissonMajorant τ A`, which depends on
`u` and `s` only through `τ` and `A`. -/
theorem stripPoissonKernel_add_le {u s τ A : ℝ} (hu : u ∈ Ioo 0 1)
    (hτ : cos (π * u) ≤ τ * sin (π * u)) (hs : sin (π * u) ≤ exp (π * s))
    (hA : exp (π * s) ≤ A * sin (π * u)) (t : ℝ) :
    stripPoissonKernel u (t + s) ≤ stripPoissonMajorant τ A t := by
  have hS : 0 < sin (π * u) := sin_pi_mul_pos_of_pos_of_lt_one hu.1 hu.2
  -- In the coordinate `exp (π t)`, the translate is a Cauchy density of width `1 / ρ` centred at
  -- `c / ρ`, where `1 ≤ ρ ≤ A`.
  set ρ := exp (π * s) / sin (π * u) with hρ
  set c := cos (π * u) / sin (π * u) with hc
  set e := exp (π * t)
  have he₀ : 0 < e := exp_pos _
  have hρ₁ : 1 ≤ ρ := (one_le_div hS).2 hs
  have hρA : ρ ≤ A := (div_le_iff₀ hS).2 hA
  have hA₀ : 0 ≤ A := zero_le_one.trans (hρ₁.trans hρA)
  have hcτ : c ≤ τ := (div_le_iff₀ hS).2 hτ
  have hexp : exp (π * (t + s)) = e * exp (π * s) := by rw [mul_add, exp_add]
  have hcauchy : stripPoissonKernel u (t + s) = π * exp (π * (t + s)) / sin (π * u) *
      (π * (1 + ((exp (π * (t + s)) - cos (π * u)) / sin (π * u)) ^ 2))⁻¹ := by
    simpa only [stripPoissonKernel_def, cosh_eq, exp_neg, one_mul, add_comm] using
      (mul_div_mul_one_add_sq_inv (exp_ne_zero (π * (t + s))) pi_ne_zero (one_pow 2)
        (sin_sq_add_cos_sq (π * u))).symm
  have hker : stripPoissonKernel u (t + s) = ρ * e / (1 + (ρ * e - c) ^ 2) := by
    rw [hcauchy, hexp, hρ, hc]
    field_simp
  rw [hker, stripPoissonMajorant_def, mul_div_assoc']
  refine div_le_div₀ (by positivity) (by gcongr) (by positivity) ?_
  gcongr 1 + ?_
  refine sq_le_sq' ?_ ?_ |>.trans_eq (sq_abs _)
  · exact (neg_nonpos.2 (abs_nonneg _)).trans (le_max_right _ _)
  · refine max_le ((?_ : e - τ ≤ ρ * e - c).trans (le_abs_self _)) (abs_nonneg _)
    nlinarith [mul_nonneg (sub_nonneg.2 hρ₁) he₀.le]

/-- **Translates along an arithmetic progression.** Let `|u - 1 / 2| ≤ α < 1 / 2` and `0 < δ`. For
every real `v` there is an integer `k` such that the translates by `k δ - v` of the two kernels
`P(u, ·)` and `P(1 - u, ·)` are at most `stripPoissonMajorant (tan (π α)) (exp (π δ))`, which
depends only on `α` and `δ`. -/
theorem exists_int_forall_stripPoissonKernel_add_le {u α δ : ℝ} (hu : |u - 1 / 2| ≤ α)
    (hα : α < 1 / 2) (hδ : 0 < δ) (v : ℝ) :
    ∃ k : ℤ, ∀ t : ℝ,
      stripPoissonKernel u (t + (k * δ - v)) ≤
          stripPoissonMajorant (tan (π * α)) (exp (π * δ)) t ∧
        stripPoissonKernel (1 - u) (t + (k * δ - v)) ≤
          stripPoissonMajorant (tan (π * α)) (exp (π * δ)) t := by
  obtain ⟨hu₁, hu₂⟩ := abs_lt.1 (hu.trans_lt hα)
  have hu₀₁ : u ∈ Ioo 0 1 := ⟨by linarith, by linarith⟩
  have hS : 0 < sin (π * u) := sin_pi_mul_pos_of_pos_of_lt_one hu₀₁.1 hu₀₁.2
  -- In terms of the angle `π (u - 1 / 2)`, the centre is at most `tan (π α)` times the width.
  have hτ : |cos (π * u)| ≤ tan (π * α) * sin (π * u) := by
    have hβ : |π * (u - 1 / 2)| ≤ π * α := by
      rw [abs_mul, abs_of_pos pi_pos]
      exact mul_le_mul_of_nonneg_left hu pi_pos.le
    have hlt : π * α < π / 2 := by nlinarith [pi_pos]
    have hcos : 0 < cos |π * (u - 1 / 2)| :=
      cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg (π * (u - 1 / 2)), pi_pos], hβ.trans_lt hlt⟩
    have hu' : π * u = π * (u - 1 / 2) + π / 2 := by ring
    rw [hu', cos_add_pi_div_two, sin_add_pi_div_two, abs_neg,
      abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [pi_pos]), ← cos_abs, ← div_le_iff₀ hcos,
      ← tan_eq_sin_div_cos]
    exact strictMonoOn_tan.monotoneOn
      ⟨by linarith [abs_nonneg (π * (u - 1 / 2)), pi_pos], hβ.trans_lt hlt⟩
      ⟨by linarith [(abs_nonneg _).trans hβ, pi_pos], hlt⟩ hβ
  -- The multiple of `δ` in the interval of length `δ` starting at `v + log (sin (π u)) / π`.
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico hδ 0 (v + log (sin (π * u)) / π)
  simp only [zero_add, zsmul_eq_mul, mem_Ico] at hk
  obtain ⟨hk₁, hk₂⟩ := hk
  have hlog : π * (log (sin (π * u)) / π) = log (sin (π * u)) := mul_div_cancel₀ _ pi_ne_zero
  have hs : sin (π * u) ≤ exp (π * (k * δ - v)) := by
    rw [← log_le_iff_le_exp hS]
    nlinarith [pi_pos]
  have hA : exp (π * (k * δ - v)) ≤ exp (π * δ) * sin (π * u) := by
    rw [← le_log_iff_exp_le (by positivity), log_mul (exp_ne_zero _) hS.ne', log_exp]
    nlinarith [pi_pos]
  have hsin : sin (π * (1 - u)) = sin (π * u) := by rw [mul_one_sub, sin_pi_sub]
  have hcos : cos (π * (1 - u)) = -cos (π * u) := by rw [mul_one_sub, cos_pi_sub]
  exact ⟨k, fun t ↦ ⟨stripPoissonKernel_add_le hu₀₁ ((le_abs_self _).trans hτ) hs hA t,
    stripPoissonKernel_add_le (Ioo.one_sub_mem hu₀₁)
      (by rw [hsin, hcos]; exact (neg_le_abs _).trans hτ) (by rwa [hsin]) (by rwa [hsin]) t⟩⟩

/-- The integral of `stripPoissonMajorant τ 1`: in the coordinate `exp (π t)` the density is the
constant `1 / π` up to `τ`, and then half of a Cauchy density. -/
private theorem lintegral_exp_div_one_add_max_sq {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫⁻ t : ℝ, ENNReal.ofReal (exp (π * t) / (1 + max (exp (π * t) - τ) 0 ^ 2)) =
      ENNReal.ofReal (1 / 2 + τ / π) := by
  set g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (1 + max (x - τ) 0 ^ 2)⁻¹ with hg
  -- The integral over the half-line, split at `τ`.
  have hleft : ∫⁻ x in Ioc 0 τ, g x = ENNReal.ofReal τ := by
    rw [setLIntegral_congr_fun (g := 1) measurableSet_Ioc fun x hx ↦ by
      simp [hg, max_eq_right (sub_nonpos.2 hx.2)]]
    simp
  have hright : ∫⁻ x in Ioi τ, g x = ENNReal.ofReal (π / 2) := by
    have h := (measurePreserving_sub_right volume τ).setLIntegral_comp_preimage_emb
      (measurableEmbedding_subRight τ) (fun x ↦ ENNReal.ofReal (1 + x ^ 2)⁻¹) (Ioi 0)
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq.integrableOn
      (ae_of_all _ fun x ↦ by positivity), integral_Ioi_inv_one_add_sq, arctan_zero, sub_zero,
      preimage_sub_const_Ioi, zero_add] at h
    rw [← h]
    exact setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      simp [hg, max_eq_left (sub_nonneg.2 (mem_Ioi.1 hx).le)]
  have hsum : ∫⁻ x in Ioi 0, g x = ENNReal.ofReal (τ + π / 2) := by
    rw [← Ioc_union_Ioi_eq_Ioi hτ, lintegral_union measurableSet_Ioi
      (Ioc_disjoint_Ioi le_rfl), hleft, hright, ← ENNReal.ofReal_add hτ (by positivity)]
  -- The substitution `x = exp (π t)`.
  have himg : (fun t : ℝ ↦ exp (π * t)) '' univ = Ioi 0 := by
    rw [image_univ, ← range_exp]
    exact (mul_left_surjective₀ pi_ne_zero).range_comp exp
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ) MeasurableSet.univ
    (f := fun t : ℝ ↦ exp (π * t)) (f' := fun t ↦ π * exp (π * t))
    (fun t _ ↦ (((hasDerivAt_id t).const_mul π).exp.congr_deriv
      (by simp [mul_comm])).hasDerivWithinAt)
    (fun x _ y _ h ↦ mul_left_cancel₀ pi_ne_zero (exp_injective h)) g
  rw [himg, hsum, setLIntegral_univ] at hsub
  have hint : (∫⁻ t : ℝ, ENNReal.ofReal |π * exp (π * t)| * g (exp (π * t))) =
      ENNReal.ofReal π *
        ∫⁻ t : ℝ, ENNReal.ofReal (exp (π * t) / (1 + max (exp (π * t) - τ) 0 ^ 2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun t ↦ ?_
    rw [hg, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul pi_pos.le,
      abs_of_pos (by positivity), div_eq_mul_inv, mul_assoc]
  rw [hint] at hsub
  rw [← ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 pi_pos).ne' ENNReal.ofReal_ne_top, ← hsub,
    ← ENNReal.ofReal_mul pi_pos.le]
  congr 1
  field_simp
  ring

/-- For `0 ≤ τ`, the integral of `stripPoissonMajorant τ A` is `A (1 / 2 + τ / π)`. For `A < 0` both
sides are zero. -/
theorem lintegral_stripPoissonMajorant {τ : ℝ} (hτ : 0 ≤ τ) (A : ℝ) :
    ∫⁻ t, ENNReal.ofReal (stripPoissonMajorant τ A t) = ENNReal.ofReal (A * (1 / 2 + τ / π)) := by
  have h (t : ℝ) : ENNReal.ofReal (stripPoissonMajorant τ A t) = ENNReal.ofReal A *
      ENNReal.ofReal (exp (π * t) / (1 + max (exp (π * t) - τ) 0 ^ 2)) := by
    rw [stripPoissonMajorant_def, ENNReal.ofReal_mul' (by positivity)]
  simp only [h]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_div_one_add_max_sq hτ,
    ← ENNReal.ofReal_mul' (by positivity)]

/-- The majorant `stripPoissonMajorant τ A` is integrable. -/
theorem integrable_stripPoissonMajorant (τ A : ℝ) : Integrable (stripPoissonMajorant τ A) := by
  -- The majorant increases with `τ`, and for `0 ≤ τ` and `A = 1` its integral is known.
  have h : Integrable (stripPoissonMajorant (max τ 0) 1) := by
    refine ⟨(continuous_stripPoissonMajorant _ _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (stripPoissonMajorant_nonneg zero_le_one _)),
      lintegral_stripPoissonMajorant (le_max_right _ _)]
    exact ENNReal.ofReal_lt_top
  refine (h.const_mul A).mono (continuous_stripPoissonMajorant τ A).aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  rw [stripPoissonMajorant_def, stripPoissonMajorant_def, one_mul, norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg A)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  gcongr
  exact le_max_left _ _

end TauCeti.Complex.HadamardThreeLines
