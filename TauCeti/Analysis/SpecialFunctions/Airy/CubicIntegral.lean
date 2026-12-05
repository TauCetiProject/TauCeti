/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Real
import TauCeti.Analysis.SpecialFunctions.Bessel.KIntegral
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The cubic integral for `Ai` and its consequences on `[0, ∞)`

For `|arg z| ≤ π/6`, where `Re z³ ≥ 0`, Airy's function has the representation with a positive
integrand on the real axis (DLMF 9.5.6)

`Ai(z) = (√3/(2π)) ∫₀^∞ exp(-t³/3 - z³/(3t³)) dt`.

For `x > 0` the substitution `s = t³/3` turns the integral into `∫₀^∞ s^{-2/3} e^{-s - X/s} ds`
with `X = x³/9`, which is evaluated as a combination of `₀F₁` series by
`Complex.integral_cpow_mul_exp_neg_add_div_Ioi`
(`TauCeti/Analysis/SpecialFunctions/Bessel/KIntegral.lean`); that combination is the defining
series of `Ai`. At `x = 0` the integral is a Gamma integral and the
identity is the reflection formula `Γ(1/3) Γ(2/3) = 2π/√3`. The identity theorem extends the
formula from the positive axis to the open sector, and dominated convergence to its closure.

On `[0, ∞)` the integrand is positive and decreasing in `x`, which gives:

* `Ai(x) > 0` for `x ≥ 0`;
* `Ai(x) → 0` as `x → ∞`, by dominated convergence;
* `Ai′(x) < 0` for `x ≥ 0`: `Ai′` is nondecreasing on `[0, ∞)` since `Ai′′ = x Ai ≥ 0`, so
  `Ai′(x) ≥ 0` would keep `Ai ≥ Ai(x) > 0` on `[x, ∞)`;
* `∫₀^∞ Ai = 1/3` (DLMF 9.10.11), by Fubini, with
  `∫₀^∞ exp(-x³/(3t³)) dx = 3^{-2/3} Γ(1/3) t`, `∫₀^∞ t exp(-t³/3) dt = 3^{-1/3} Γ(2/3)` and the
  reflection formula.

## Main results

* `TauCeti.airyAi_eq_cubic_integral`: DLMF 9.5.6 for `|arg z| ≤ π/6`.
* `Real.airyAi_eq_cubic_integral`: its real form for `x ≥ 0`.
* `Real.airyAi_pos`, `Real.deriv_airyAi_neg`: `Ai > 0` and `Ai′ < 0` on `[0, ∞)`.
* `Real.tendsto_airyAi_atTop`: `Ai(x) → 0` as `x → ∞`.
* `Real.integrableOn_airyAi_Ioi`, `Real.integral_airyAi_Ioi`: `Ai` is integrable on `(0, ∞)`,
  with integral `1/3`.

## References

* NIST Digital Library of Mathematical Functions, 9.5.6 and 9.10.11,
  <https://dlmf.nist.gov/9.5>, <https://dlmf.nist.gov/9.10>.

The cubic integral is adapted from the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>),
file `DLMF/Airy/IntegralRepresentations.lean` (`IntegralRepresentation.cubic_real`,
`IntegralRepresentation.norm_cubic_le`, `IntegralRepresentation.re_cube_nonneg`,
`airyAi_cubic_integral`), with the Schläfli integral for `K_{1/3}` used there replaced by the
`₀F₁` evaluation above and the sector written as the image of a strip under `exp`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-- The moments of `exp(-t³/3)`: `∫₀^∞ t^q exp(-t³/3) dt = 3^{(q-2)/3} Γ((q+1)/3)` for
`q > -1`. This is `integral_rpow_mul_exp_neg_mul_rpow` at `p = 3`, `b = 1/3`. -/
private theorem integral_rpow_mul_exp_neg_cube_div_three {q : ℝ} (hq : -1 < q) :
    ∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (-(t ^ 3 / 3)) =
      3 ^ ((q - 2) / 3) * Real.Gamma ((q + 1) / 3) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 3) (b := 1 / 3) (by norm_num) hq
    (by norm_num)
  have h3 : ((1 : ℝ) / 3) ^ (-(q + 1) / 3) * (1 / 3) = 3 ^ ((q - 2) / 3) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
      ← Real.rpow_neg_one, ← Real.rpow_add (by norm_num)]
    ring_nf
  rw [← h3, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [Real.rpow_ofNat]
  ring_nf

/-- `t^q exp(-t³/3)` is integrable on `(0, ∞)` for `q > -1`. -/
private theorem integrableOn_rpow_mul_exp_neg_cube_div_three {q : ℝ} (hq : -1 < q) :
    IntegrableOn (fun t : ℝ => t ^ q * Real.exp (-(t ^ 3 / 3))) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 3) (b := 1 / 3) hq (by norm_num)
    (by norm_num)).congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_ofNat]
  ring_nf

/-- `3^{-2/3} = (3^{2/3})⁻¹`. -/
private theorem three_rpow_neg_two_thirds : (3 : ℝ) ^ (-2 / 3 : ℝ) = (3 ^ (2 / 3 : ℝ))⁻¹ := by
  rw [← Real.rpow_neg (by norm_num)]
  norm_num

/-- The substitution `s = t³/3`: `∫₀^∞ exp(-t³/3 - x³/(3t³)) dt` is `3^{-2/3}` times
`∫₀^∞ s^{-2/3} exp(-s - (x³/9)/s) ds`. -/
private theorem integral_cubic_eq_mul_integral (x : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 3 / 3) - x ^ 3 / (3 * t ^ 3)) =
      3 ^ (-2 / 3 : ℝ) *
        ∫ s in Ioi (0 : ℝ), s ^ ((1 / 3 : ℝ) - 1) * Real.exp (-(s + x ^ 3 / 9 / s)) := by
  set G : ℝ → ℝ := fun s => s ^ ((1 / 3 : ℝ) - 1) * Real.exp (-(s + x ^ 3 / 9 / s))
  have e1 := integral_comp_mul_left_Ioi G 0 (b := 3⁻¹) (by norm_num)
  have e2 := integral_comp_rpow_Ioi (fun y => G (3⁻¹ * y)) (p := 3) (by norm_num)
  rw [mul_zero, inv_inv, smul_eq_mul] at e1
  have hpt : ∀ t ∈ Ioi (0 : ℝ), (|(3 : ℝ)| * t ^ ((3 : ℝ) - 1)) • G (3⁻¹ * t ^ (3 : ℝ)) =
      (3 * 3 ^ (2 / 3 : ℝ)) * Real.exp (-(t ^ 3 / 3) - x ^ 3 / (3 * t ^ 3)) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have key : t ^ ((3 : ℝ) - 1) * (t ^ (3 : ℝ)) ^ ((1 / 3 : ℝ) - 1) = 1 := by
      rw [← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
      norm_num
    have k3 : ((3 : ℝ)⁻¹) ^ ((1 / 3 : ℝ) - 1) = 3 ^ (2 / 3 : ℝ) := by
      rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      norm_num
    have harg : -(3⁻¹ * t ^ (3 : ℝ) + x ^ 3 / 9 / (3⁻¹ * t ^ (3 : ℝ))) =
        -(t ^ 3 / 3) - x ^ 3 / (3 * t ^ 3) := by
      rw [Real.rpow_ofNat]
      field_simp
      ring
    simp only [G, smul_eq_mul]
    rw [Real.mul_rpow (by norm_num) (by positivity), harg, k3,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linear_combination (3 * 3 ^ (2 / 3 : ℝ) * Real.exp (-(t ^ 3 / 3) - x ^ 3 / (3 * t ^ 3))) *
      key
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, e1] at e2
  have h3 : (0 : ℝ) < 3 ^ (2 / 3 : ℝ) := by positivity
  rw [three_rpow_neg_two_thirds, eq_comm, ← div_eq_inv_mul, div_eq_iff h3.ne']
  linarith

/-- `(x³/9)^{1/3} = 3^{-2/3} x` for `x ≥ 0`, as a principal complex power. -/
private theorem ofReal_cube_div_nine_cpow_one_third {x : ℝ} (hx : 0 ≤ x) :
    ((x ^ 3 / 9 : ℝ) : ℂ) ^ ((1 / 3 : ℝ) : ℂ) = ((x * 3 ^ (-2 / 3 : ℝ) : ℝ) : ℂ) := by
  rw [← ofReal_cpow (by positivity)]
  congr 1
  have hx3 := Real.pow_rpow_inv_natCast hx (n := 3) (by norm_num)
  have h9 : (9 : ℝ) ^ (1 / 3 : ℝ) = 3 ^ (2 / 3 : ℝ) := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  push_cast at hx3
  rw [Real.div_rpow (by positivity) (by norm_num), one_div, hx3, ← one_div, h9,
    three_rpow_neg_two_thirds, div_eq_mul_inv]

/-- The complex integral `∫₀^∞ s^{-2/3} e^{-s-X/s} ds` with a real integrand is the cast of the
real integral. -/
private theorem integral_cpow_mul_exp_eq_ofReal (X : ℝ) :
    ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (((1 / 3 : ℝ) : ℂ) - 1) * Real.exp (-(s + X / s)) =
      ((∫ s in Ioi (0 : ℝ), s ^ ((1 / 3 : ℝ) - 1) * Real.exp (-(s + X / s)) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  rw [ofReal_mul, ofReal_cpow (le_of_lt hs), ofReal_sub, ofReal_one]

/-- **The cubic integral for `Ai` on `[0, ∞)`** (DLMF 9.5.6): for `x ≥ 0`,
`Ai(x) = (√3/(2π)) ∫₀^∞ exp(-t³/3 - x³/(3t³)) dt`. -/
theorem _root_.Real.airyAi_eq_cubic_integral {x : ℝ} (hx : 0 ≤ x) :
    Real.airyAi x = √3 / (2 * π) *
      ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 3 / 3) - x ^ 3 / (3 * t ^ 3)) := by
  rcases hx.eq_or_lt with rfl | hx
  · -- At `x = 0` the integral is `3^{-2/3} Γ(1/3)`.
    have h0 := integral_rpow_mul_exp_neg_cube_div_three (q := 0) (by norm_num)
    rw [show ((0 : ℝ) - 2) / 3 = -2 / 3 by norm_num, show ((0 : ℝ) + 1) / 3 = 1 / 3 by norm_num]
      at h0
    simp only [Real.rpow_zero, one_mul] at h0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero]
    rw [h0, realAiryAi_zero, div_eq_iff (Real.Gamma_pos_of_pos (by norm_num)).ne',
      show √3 / (2 * π) * (3 ^ (-2 / 3 : ℝ) * Real.Gamma (1 / 3)) * Real.Gamma (2 / 3) =
        √3 / (2 * π) * 3 ^ (-2 / 3 : ℝ) * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) by ring,
      Real.Gamma_one_third_mul_Gamma_two_thirds]
    field_simp
  -- For `x > 0`, the `₀F₁` evaluation of `∫₀^∞ s^{-2/3} e^{-s-X/s} ds` at `X = x³/9`.
  have h := Complex.integral_cpow_mul_exp_neg_add_div_Ioi (p := 1 / 3) (by norm_num)
    (by norm_num) (by positivity : 0 < x ^ 3 / 9)
  have hsin : π / Real.sin (π * (1 / 3)) = 2 * π / √3 := by
    rw [show π * (1 / 3) = π / 3 by ring, Real.sin_pi_div_three]
    field_simp
  have c1 : (((3 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) : ℂ) = (3 : ℂ) ^ (-2 / 3 : ℂ) := by
    rw [ofReal_cpow (by norm_num)]
    push_cast
    ring_nf
  have c2 : (((3 : ℝ) ^ (-2 / 3 : ℝ) * 3 ^ (-2 / 3 : ℝ) : ℝ) : ℂ) = (3 : ℂ) ^ (-4 / 3 : ℂ) := by
    rw [← Real.rpow_add (by norm_num), ofReal_cpow (by norm_num)]
    push_cast
    ring_nf
  rw [integral_cpow_mul_exp_eq_ofReal, hsin, ofReal_cube_div_nine_cpow_one_third hx.le,
    show (1 : ℂ) - ((1 / 3 : ℝ) : ℂ) = 2 / 3 by push_cast; norm_num,
    show (1 : ℂ) + ((1 / 3 : ℝ) : ℂ) = 4 / 3 by push_cast; norm_num,
    show ((x ^ 3 / 9 : ℝ) : ℂ) = (x : ℂ) ^ 3 / 9 by push_cast; ring] at h
  apply ofReal_injective
  rw [integral_cubic_eq_mul_integral, Real.ofReal_real_airyAi, airyAi_def, ← c1, ← c2]
  push_cast at h ⊢
  rw [h]
  have hs3 : (√3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- The cubic integrand is dominated by `exp(-t³/3)` for `x ≥ 0` and `t > 0`. -/
private theorem exp_cubic_le {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    Real.exp (-(t ^ 3 / 3) - x ^ 3 / (3 * t ^ 3)) ≤ Real.exp (-(t ^ 3 / 3)) := by
  gcongr
  have : 0 ≤ x ^ 3 / (3 * t ^ 3) := by positivity
  linarith

/-- `exp(-t³/3)` is integrable on `(0, ∞)`. -/
private theorem integrableOn_exp_neg_cube_div_three :
    IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 3 / 3))) (Ioi 0) := by
  simpa using integrableOn_rpow_mul_exp_neg_cube_div_three (q := 0) (by norm_num)

/-- The cubic integrand is integrable on `(0, ∞)` for `x ≥ 0`. -/
private theorem integrableOn_exp_cubic {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 3 / 3) - x ^ 3 / (3 * t ^ 3))) (Ioi 0) := by
  refine integrableOn_exp_neg_cube_div_three.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_cubic_le hx ht

/-- `Ai(x) > 0` for `x ≥ 0`. -/
theorem _root_.Real.airyAi_pos {x : ℝ} (hx : 0 ≤ x) : 0 < Real.airyAi x := by
  have : NeZero (volume.restrict (Ioi (0 : ℝ))) := ⟨by simp⟩
  rw [Real.airyAi_eq_cubic_integral hx]
  exact mul_pos (by positivity) (integral_exp_pos (integrableOn_exp_cubic hx))

/-- `Ai(x) → 0` as `x → ∞`. -/
theorem _root_.Real.tendsto_airyAi_atTop : Tendsto Real.airyAi atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => ∫ t in Ioi (0 : ℝ),
      Real.exp (-(t ^ 3 / 3) - x ^ 3 / (3 * t ^ 3))) atTop (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => Real.exp (-(t ^ 3 / 3)))
      (Eventually.of_forall fun x => (by fun_prop : Measurable _).aestronglyMeasurable) ?_
      integrableOn_exp_neg_cube_div_three ?_
    · filter_upwards [eventually_ge_atTop 0] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact exp_cubic_le hx ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      refine Real.tendsto_exp_atBot.comp ?_
      simp only [sub_eq_add_neg]
      refine tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp ?_)
      exact (tendsto_pow_atTop (by norm_num)).atTop_div_const (by positivity)
  rw [integral_zero] at h
  simpa using (h.const_mul (√3 / (2 * π))).congr' ((eventually_ge_atTop 0).mono fun x hx =>
    (Real.airyAi_eq_cubic_integral hx).symm)

/-- `Ai′(x) < 0` for `x ≥ 0`. -/
theorem _root_.Real.deriv_airyAi_neg {x : ℝ} (hx : 0 ≤ x) : deriv Real.airyAi x < 0 := by
  -- `Ai′` is nondecreasing on `[0, ∞)`, since `Ai′′ = x Ai ≥ 0` there. If `Ai′(x) ≥ 0`, then `Ai`
  -- is nondecreasing on `[x, ∞)`, so `Ai ≥ Ai(x) > 0` there, against `Ai → 0`.
  by_contra! h
  have hd : Differentiable ℝ (deriv Real.airyAi) := fun y =>
    (Real.hasDerivAt_deriv_airyAi y).differentiableAt
  have hmono' : MonotoneOn (deriv Real.airyAi) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hd.continuous.continuousOn
      hd.differentiableOn fun y hy => ?_
    rw [interior_Ici] at hy
    rw [(Real.hasDerivAt_deriv_airyAi y).deriv]
    exact mul_nonneg (le_of_lt hy) (Real.airyAi_pos (le_of_lt hy)).le
  have hmono : MonotoneOn Real.airyAi (Ici x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici x)
      Real.differentiable_airyAi.continuous.continuousOn
      Real.differentiable_airyAi.differentiableOn fun y hy => ?_
    rw [interior_Ici] at hy
    exact h.trans (hmono' hx (hx.trans (le_of_lt hy)) (le_of_lt hy))
  obtain ⟨y, hy, hxy⟩ := ((Real.tendsto_airyAi_atTop.eventually
    (gt_mem_nhds (Real.airyAi_pos hx))).and (eventually_ge_atTop x)).exists
  exact (hmono (mem_Ici.2 le_rfl) hxy hxy).not_gt hy

/-- The integral of the cubic integrand over `x ∈ (0, ∞)` at fixed `t > 0`:
`∫₀^∞ exp(-t³/3 - x³/(3t³)) dx = 3^{-2/3} Γ(1/3) t exp(-t³/3)`, with integrability. -/
private theorem integral_exp_cubic_left {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : ℝ => Real.exp (-(t ^ 3 / 3) - x ^ 3 / (3 * t ^ 3))) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), Real.exp (-(t ^ 3 / 3) - x ^ 3 / (3 * t ^ 3)) =
        3 ^ (-2 / 3 : ℝ) * Real.Gamma (1 / 3) * (t * Real.exp (-(t ^ 3 / 3))) := by
  have hpt : ∀ x : ℝ, Real.exp (-(t ^ 3 / 3) - x ^ 3 / (3 * t ^ 3)) =
      Real.exp (-(t ^ 3 / 3)) * Real.exp (-((t⁻¹ * x) ^ 3 / 3)) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  simp_rw [hpt]
  have hint := (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ => Real.exp (-(u ^ 3 / 3))) 0
    (inv_pos.2 ht)).2 (by simpa using integrableOn_exp_neg_cube_div_three)
  refine ⟨hint.const_mul _, ?_⟩
  have h0 := integral_rpow_mul_exp_neg_cube_div_three (q := 0) (by norm_num)
  rw [show ((0 : ℝ) - 2) / 3 = -2 / 3 by norm_num, show ((0 : ℝ) + 1) / 3 = 1 / 3 by norm_num]
    at h0
  simp only [Real.rpow_zero, one_mul] at h0
  rw [integral_const_mul, integral_comp_mul_left_Ioi (fun u : ℝ => Real.exp (-(u ^ 3 / 3))) 0
    (inv_pos.2 ht), mul_zero, inv_inv, smul_eq_mul, h0]
  ring

/-- The cubic integrand as a function on `(0, ∞) × (0, ∞)`, in the variables `(x, t)`, is
integrable. -/
private theorem integrable_exp_cubic_prod :
    Integrable (Function.uncurry fun x t : ℝ => Real.exp (-(t ^ 3 / 3) - x ^ 3 / (3 * t ^ 3)))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  refine (integrable_prod_iff' (by fun_prop : Measurable _).aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (integral_exp_cubic_left ht).1
  · refine ((integrableOn_rpow_mul_exp_neg_cube_div_three (q := 1) (by norm_num)).const_mul
      (3 ^ (-2 / 3 : ℝ) * Real.Gamma (1 / 3))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.rpow_one]
    exact (integral_exp_cubic_left ht).2.symm

/-- `Ai` is integrable on `(0, ∞)`. -/
theorem _root_.Real.integrableOn_airyAi_Ioi : IntegrableOn Real.airyAi (Ioi 0) := by
  refine (integrable_exp_cubic_prod.integral_prod_left.const_mul (√3 / (2 * π))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (Real.airyAi_eq_cubic_integral (le_of_lt hx)).symm

/-- **The integral of `Ai` over the positive half-line** (DLMF 9.10.11):
`∫₀^∞ Ai(x) dx = 1/3`. -/
theorem _root_.Real.integral_airyAi_Ioi : ∫ x in Ioi (0 : ℝ), Real.airyAi x = 3⁻¹ := by
  have h1 := integral_rpow_mul_exp_neg_cube_div_three (q := 1) (by norm_num)
  rw [show ((1 : ℝ) - 2) / 3 = -1 / 3 by norm_num, show ((1 : ℝ) + 1) / 3 = 2 / 3 by norm_num]
    at h1
  simp only [Real.rpow_one] at h1
  calc ∫ x in Ioi (0 : ℝ), Real.airyAi x
      = ∫ x in Ioi (0 : ℝ), √3 / (2 * π) *
          ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 3 / 3) - x ^ 3 / (3 * t ^ 3)) :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx =>
          Real.airyAi_eq_cubic_integral (le_of_lt hx)
    _ = √3 / (2 * π) * ∫ t in Ioi (0 : ℝ),
          ∫ x in Ioi (0 : ℝ), Real.exp (-(t ^ 3 / 3) - x ^ 3 / (3 * t ^ 3)) := by
        rw [integral_const_mul, integral_integral_swap integrable_exp_cubic_prod]
    _ = √3 / (2 * π) * (3 ^ (-2 / 3 : ℝ) * Real.Gamma (1 / 3) *
          ∫ t in Ioi (0 : ℝ), t * Real.exp (-(t ^ 3 / 3))) := by
        rw [setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) =>
          (integral_exp_cubic_left ht).2, integral_const_mul]
    _ = √3 / (2 * π) * (3 ^ (-2 / 3 : ℝ) * 3 ^ (-1 / 3 : ℝ)) *
          (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) := by
        rw [h1]
        ring
    _ = 3⁻¹ := by
        rw [← Real.rpow_add (by norm_num), Real.Gamma_one_third_mul_Gamma_two_thirds,
          show (-2 / 3 : ℝ) + -1 / 3 = -1 by norm_num, Real.rpow_neg_one]
        field_simp

/-- For `Re w³ ≥ 0` and `t > 0` the complex cubic integrand is dominated by `exp(-t³/3)`. -/
private theorem norm_cexp_cubic_le {w : ℂ} (hw : 0 ≤ (w ^ 3).re) {t : ℝ} (ht : 0 < t) :
    ‖cexp (-(t : ℂ) ^ 3 / 3 - w ^ 3 / (3 * (t : ℂ) ^ 3))‖ ≤ Real.exp (-(t ^ 3 / 3)) := by
  have hre : (-(t : ℂ) ^ 3 / 3 - w ^ 3 / (3 * (t : ℂ) ^ 3)).re =
      -(t ^ 3 / 3) - (w ^ 3).re / (3 * t ^ 3) := by
    rw [show (3 * (t : ℂ) ^ 3) = ((3 * t ^ 3 : ℝ) : ℂ) by push_cast; ring, sub_re, div_ofReal_re,
      show -(t : ℂ) ^ 3 / 3 = ((-(t ^ 3 / 3) : ℝ) : ℂ) by push_cast; ring, ofReal_re]
  rw [norm_exp, hre]
  gcongr
  have : 0 ≤ (w ^ 3).re / (3 * t ^ 3) := by positivity
  linarith

/-- The complex form of the cubic integral on `[0, ∞)`. -/
private theorem airyAi_ofReal_eq_cubic_integral {x : ℝ} (hx : 0 ≤ x) :
    airyAi x = √3 / (2 * π) *
      ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 3 / 3 - (x : ℂ) ^ 3 / (3 * (t : ℂ) ^ 3)) := by
  rw [← Real.ofReal_real_airyAi, Real.airyAi_eq_cubic_integral hx, ofReal_mul,
    ← integral_complex_ofReal]
  push_cast
  simp only [neg_div]

/-- The image under `exp` of the strip `|Im v| < π/6`, which is the open sector `|arg w| < π/6`
without the origin. -/
private def cubicSector : Set ℂ := cexp '' (im ⁻¹' Ioo (-(π / 6)) (π / 6))

/-- On the closure of the sector `|arg w| < π/6`, `Re w³ ≥ 0`. -/
private theorem re_cube_nonneg_of_mem_closure {w : ℂ} (hw : w ∈ closure cubicSector) :
    0 ≤ (w ^ 3).re := by
  refine closure_minimal (fun w hw => ?_) (isClosed_le continuous_const
    (by fun_prop : Continuous fun w : ℂ => (w ^ 3).re)) hw
  obtain ⟨v, hv, rfl⟩ := hw
  rw [mem_ofPred_eq, ← exp_natCast_mul, exp_re]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) <;>
    simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero] <;>
    push_cast <;> nlinarith [hv.1, hv.2]

/-- The cubic integral agrees with `Ai` on the open sector `|arg w| < π/6`, by the identity
theorem from the positive real axis. -/
private theorem eqOn_airyAi_cubic_integral : EqOn airyAi (fun w => √3 / (2 * π) *
    ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 3 / 3 - w ^ 3 / (3 * (t : ℂ) ^ 3))) cubicSector := by
  have hU : IsOpen cubicSector := isOpenMap_exp _ (isOpen_Ioo.preimage continuous_im)
  have hUc : IsPreconnected cubicSector :=
    ((convex_Ioo _ _).linear_preimage imLm).isPreconnected.image _ continuous_exp.continuousOn
  have hint : AnalyticOnNhd ℂ (fun w => ∫ t in Ioi (0 : ℝ),
      cexp (-(t : ℂ) ^ 3 / 3 - w ^ 3 / (3 * (t : ℂ) ^ 3))) cubicSector := by
    refine analyticOnNhd_integral_of_dominated hU
      (fun w _ => (by fun_prop : Measurable _).aestronglyMeasurable)
      (fun w hw => ⟨cubicSector, hU.mem_nhds hw, fun t => Real.exp (-(t ^ 3 / 3)),
        integrableOn_exp_neg_cube_div_three, ?_⟩)
      (Eventually.of_forall fun t => (by fun_prop : Differentiable ℂ _).differentiableOn)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
    exact norm_cexp_cubic_le (re_cube_nonneg_of_mem_closure (subset_closure hy)) ht
  have hlim : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun x hx => by
      simpa using (show (1 : ℝ) < x from hx).ne'
  refine (differentiable_airyAi.differentiableOn.analyticOnNhd
    hU).eqOn_of_preconnected_of_frequently_eq (analyticOnNhd_const.mul hint) hUc
    ⟨0, by simp [Real.pi_pos], exp_zero⟩ (hlim.frequently (Eventually.frequently ?_))
  filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
  exact airyAi_ofReal_eq_cubic_integral (by linarith)

/-- **The cubic integral for `Ai`** (DLMF 9.5.6): for `|arg z| ≤ π/6`,
`Ai(z) = (√3/(2π)) ∫₀^∞ exp(-t³/3 - z³/(3t³)) dt`. On this closed sector `Re z³ ≥ 0`, so the
integrand is bounded by `exp(-t³/3)`. -/
theorem airyAi_eq_cubic_integral {z : ℂ} (hz : |arg z| ≤ π / 6) :
    airyAi z = √3 / (2 * π) *
      ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 3 / 3 - z ^ 3 / (3 * (t : ℂ) ^ 3)) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simpa using airyAi_ofReal_eq_cubic_integral le_rfl
  have hzU : z ∈ closure cubicSector := by
    refine image_closure_subset_closure_image continuous_exp ⟨log z, ?_, exp_log hz0⟩
    rw [closure_preimage_im, closure_Ioo (by linarith [Real.pi_pos])]
    simpa [log_im] using abs_le.mp hz
  refine eqOn_airyAi_cubic_integral.of_subset_closure differentiable_airyAi.continuous.continuousOn
    (continuousOn_const.mul ?_) subset_closure le_rfl hzU
  refine continuousOn_of_dominated (fun w _ => (by fun_prop : Measurable _).aestronglyMeasurable)
    (fun w hw => ?_) integrableOn_exp_neg_cube_div_three
    (Eventually.of_forall fun t => (by fun_prop : Continuous _).continuousOn)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_cexp_cubic_le (re_cube_nonneg_of_mem_closure hw) ht

end TauCeti
