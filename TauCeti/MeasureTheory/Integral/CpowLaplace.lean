/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.MellinTransform
import TauCeti.MeasureTheory.Integral.RpowLaplace
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Complex powers as Gamma mixtures of exponentials

For a complex exponent `α` with `-1 < Re α` and `0 < x`, Euler's integral gives
`x ^ (-(α + 1)) = Γ(α + 1)⁻¹ * ∫ s in Ioi 0, s ^ α * exp (-(x * s))`, with principal powers of
positive real bases. Substituting this into a power-weighted half-line integral and exchanging
the two integrals turns it into a power-weighted integral of the Laplace transform of the
integrand:

`∫ x in Ioi 0, x ^ (-(α + 1)) • g x =
  Γ(α + 1)⁻¹ • ∫ s in Ioi 0, s ^ α • ∫ x in Ioi 0, exp (-(x * s)) • g x`.

For `-1 < Re α`, the only additional hypothesis is integrability of the left-hand integrand.
By Tonelli's theorem this is exactly the absolute integrability needed for Fubini's theorem,
since `‖x ^ (-(α + 1))‖ = x ^ (-(Re α + 1))`.
The product and exchange proofs follow `TauCeti.integrable_rpow_mul_exp_neg_mul_smul_prod`
and `TauCeti.integral_Ioi_rpow_neg_smul` in `RpowLaplace.lean`. The finite-interval formula
adapts B. Braams's `integral_rpow_mul_eq` from `lean-DLMF`,
`DLMF/Gamma/IntegralRepresentations/PrymAndOscillatory.lean`.

## Main results

* `Complex.integral_cpow_mul_eq_integral_laplace_on_interval`: the finite-interval exchange.
* `Complex.integral_Ioi_cpow_mul_exp_neg_mul`: Euler's integral
  `∫ s in Ioi 0, s ^ α * exp (-(x * s)) = x ^ (-(α + 1)) * Γ(α + 1)`.
* `Complex.integrable_cpow_mul_exp_neg_mul_smul_prod`: the joint integrand of the Gamma-mixture
  representation is integrable on the product of two half-lines.
* `Complex.integral_Ioi_cpow_neg_smul`: the exchange identity displayed above.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {α : ℂ} {g : ℝ → E}

/-- **Euler's integral with a complex exponent**: for `-1 < Re α` and `0 ≤ x`,
`∫ s in Ioi 0, s ^ α * exp (-(x * s)) = x ^ (-(α + 1)) * Γ(α + 1)`. At `x = 0` both sides are `0`:
the integral diverges, and `0 ^ (-(α + 1)) = 0`. -/
theorem integral_Ioi_cpow_mul_exp_neg_mul (hα : -1 < α.re) {x : ℝ} (hx : 0 ≤ x) :
    ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ α * (Real.exp (-(x * s)) : ℂ) =
      (x : ℂ) ^ (-(α + 1)) * Gamma (α + 1) := by
  have h := TauCeti.integral_multHaar_cpow_mul_exp_neg_mul hx (z := α + 1) (by simp; linarith)
  have hm := TauCeti.integral_multHaar_cpow_smul (fun s ↦ (Real.exp (-(x * s)) : ℂ)) (α + 1)
  simp only [mellin, add_sub_cancel_right, smul_eq_mul] at hm
  exact hm.symm.trans h

/-- For `-1 < Re α`, the joint integrand `(x, s) ↦ s ^ α exp (-x s) • g x` is
integrable on the product of two positive half-lines whenever `x ↦ x ^ (-(α + 1)) • g x` is
integrable on the positive half-line. -/
theorem integrable_cpow_mul_exp_neg_mul_smul_prod (hα : -1 < α.re)
    (hint : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (-(α + 1)) • g x) (Ioi 0)) :
    Integrable (Function.uncurry fun x s : ℝ ↦ ((s : ℂ) ^ α * (Real.exp (-(x * s)) : ℂ)) • g x)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hg : AEStronglyMeasurable g (volume.restrict (Ioi 0)) := by
    refine (aestronglyMeasurable_fun_smul_iff₀
      (by fun_prop : Measurable fun x : ℝ ↦ (x : ℂ) ^ (-(α + 1))).aestronglyMeasurable
      ?_).mp hint.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    exact cpow_ne_zero_iff.2 (Or.inl (ofReal_ne_zero.2 hx.ne'))
  have hr : IntegrableOn (fun x : ℝ ↦ x ^ (-(α.re + 1)) • g x) (Ioi 0) := by
    refine Integrable.congr' hint
      ((by fun_prop : Measurable fun x : ℝ ↦ x ^ (-(α.re + 1))).aestronglyMeasurable.smul hg) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [norm_smul, norm_smul, norm_cpow_eq_rpow_re_of_pos hx, neg_re, add_re, one_re,
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
  refine (TauCeti.integrable_rpow_mul_exp_neg_mul_smul_prod hα hr).congr'
    ((Measurable.aestronglyMeasurable (by fun_prop)).smul hg.comp_fst) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)]
    with ⟨x, s⟩ (hs : 0 < s)
  simp only [Function.uncurry_apply_pair, norm_smul, norm_mul, norm_cpow_eq_rpow_re_of_pos hs,
    norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs.le _)]

/-- **Complex powers as Gamma mixtures of exponentials.** For `-1 < Re α`, if the weighted integrand
on the left is integrable on `(0, ∞)`, its integral equals the weighted Laplace integral
`∫ x in Ioi 0, x ^ (-(α + 1)) • g x =
  Γ(α + 1)⁻¹ • ∫ s in Ioi 0, s ^ α • ∫ x in Ioi 0, exp (-(x * s)) • g x`. -/
theorem integral_Ioi_cpow_neg_smul (hα : -1 < α.re)
    (hint : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (-(α + 1)) • g x) (Ioi 0)) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (-(α + 1)) • g x =
      (Gamma (α + 1))⁻¹ •
        ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ α • ∫ x in Ioi (0 : ℝ), Real.exp (-(x * s)) • g x := by
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  have hΓ : Gamma (α + 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  calc
    _ = ∫ x in Ioi (0 : ℝ), (Gamma (α + 1))⁻¹ •
          ∫ s in Ioi (0 : ℝ), ((s : ℂ) ^ α * (Real.exp (-(x * s)) : ℂ)) • g x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      rw [integral_smul_const, integral_Ioi_cpow_mul_exp_neg_mul hα hx.le, smul_smul,
        mul_left_comm, inv_mul_cancel₀ hΓ, mul_one]
    _ = (Gamma (α + 1))⁻¹ • ∫ s in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ),
          ((s : ℂ) ^ α * (Real.exp (-(x * s)) : ℂ)) • g x := by
      rw [integral_smul, integral_integral_swap
        (integrable_cpow_mul_exp_neg_mul_smul_prod hα hint)]
    _ = _ := by
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      simp only [mul_smul, coe_smul, integral_smul]

/-- For `Re z < 1`, `R ≥ 0` and `t^(z-1) g t` integrable on `(0, R]`, the Gamma mixture
`t^(z-1) = Γ(1 - z)⁻¹ ∫₀^∞ s^(-z) e^(-ts) ds` gives
`∫₀^R t^(z-1) g t dt = Γ(1 - z)⁻¹ ∫₀^∞ s^(-z) ∫₀^R e^(-ts) g t dt ds`. -/
theorem integral_cpow_mul_eq_integral_laplace_on_interval {z : ℂ} (hz : z.re < 1)
    {R : ℝ} (hR : 0 ≤ R) {g : ℝ → ℝ}
    (hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * g t) (Ioc 0 R)) :
    ∫ t in (0 : ℝ)..R, (t : ℂ) ^ (z - 1) * g t = (Gamma (1 - z))⁻¹ *
      ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (-z) *
        ((∫ t in (0 : ℝ)..R, Real.exp (-(t * s)) * g t : ℝ) : ℂ) := by
  set G : ℝ → ℂ := (Ioc 0 R).indicator fun t ↦ (g t : ℂ)
  have he : -(-z + 1) = z - 1 := by ring
  have hset : Ioi (0 : ℝ) ∩ Ioc 0 R = Ioc 0 R := inter_eq_right.2 Ioc_subset_Ioi_self
  have hG : (fun t : ℝ ↦ (t : ℂ) ^ (-(-z + 1)) • G t) =
      (Ioc 0 R).indicator fun t ↦ (t : ℂ) ^ (z - 1) * g t := by
    rw [← indicator_smul (Ioc 0 R) (fun t : ℝ ↦ (t : ℂ) ^ (-(-z + 1)))]
    simp only [he, smul_eq_mul]
  have h := integral_Ioi_cpow_neg_smul (α := -z) (g := G) (by simpa using hz)
    (by rw [hG]; exact ((integrable_indicator_iff measurableSet_Ioc).2 hint).integrableOn)
  rw [hG, setIntegral_indicator measurableSet_Ioc, hset, neg_add_eq_sub,
    smul_eq_mul] at h
  rw [intervalIntegral.integral_of_le hR, h]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  have hI : (fun x : ℝ ↦ Real.exp (-(x * s)) • G x) =
      (Ioc 0 R).indicator fun x ↦ ((Real.exp (-(x * s)) * g x : ℝ) : ℂ) := by
    rw [← indicator_smul (Ioc 0 R) (fun x ↦ Real.exp (-(x * s)))]
    simp only [ofReal_mul, real_smul]
  rw [smul_eq_mul, hI, setIntegral_indicator measurableSet_Ioc, hset,
    intervalIntegral.integral_of_le hR, integral_complex_ofReal]

end Complex
