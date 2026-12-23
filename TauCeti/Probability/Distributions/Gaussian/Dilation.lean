/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Convex.Thickening
import TauCeti.Analysis.SpecialFunctions.Gaussian.RadialMoments
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gaussian measures of dilations

Let `γ` be the standard Gaussian measure on a finite-dimensional real inner product space `E` of
dimension `d`. For `t > 0` the dilate `t • s` of any set `s` has measure

`γ (t • s) = ∫ x in s, (2π)^(-d/2) t^d exp (-t² ‖x‖² / 2) dx`

(`TauCeti.Probability.measureReal_smul_set_stdGaussian`), by the change of variables `y = t • x`
(`TauCeti.Probability.setIntegral_smul_set_stdGaussian`). Differentiating under the integral sign
shows that `t ↦ γ (t • s)` is differentiable at every `t > 0`, with derivative

`t⁻¹ ∫ y in t • s, (d - ‖y‖²) dγ(y)`

(`TauCeti.Probability.hasDerivAt_measureReal_smul_set_stdGaussian`). No measurability of `s` is
needed.

For a convex set `C` containing the ball of radius `w > 0` about the origin, comparing the closed
`h`-thickenings of `C` with its dilates
(`Convex.mul_le_of_hasDerivWithinAt_measureReal_cthickening`) bounds the right derivative `D` of
`h ↦ γ (cthickening h C)` at `0`, the outer Gaussian Minkowski content of `C` when it exists, by

`w * D ≤ ∫ y in C, (d - ‖y‖²) dγ(y)`

(`Convex.mul_le_integral_of_hasDerivWithinAt_stdGaussian_cthickening`). These are the two analytic
inputs relating perimeter and dilation in the dilation inequality for Gaussian measures of
symmetric convex sets.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. 27 (1999), 1922–1938, proof of Theorem 1.
-/

public section

open Filter Metric MeasureTheory ProbabilityTheory Real Set Topology
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TauCeti.Probability

/-- For `t > 0`, the image of the standard Gaussian under `y ↦ t⁻¹ • y` has density
`(2π)^(-d/2) t^d exp (-t² ‖x‖² / 2)`. -/
private theorem map_inv_smul_stdGaussian {t : ℝ} (ht : 0 < t) :
    (stdGaussian E).map (t⁻¹ • ·) =
      volume.withDensity fun x ↦ ENNReal.ofReal
        ((2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * t ^ Module.finrank ℝ E *
          exp (-(t ^ 2 * ‖x‖ ^ 2) / 2)) := by
  rw [map_smul_stdGaussian_eq_withDensity_norm E (inv_ne_zero ht.ne')]
  refine withDensity_congr_ae (.of_forall fun x ↦ congrArg ENNReal.ofReal ?_)
  have hpow : (2 * π * t⁻¹ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) =
      (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * t ^ Module.finrank ℝ E := by
    rw [Real.mul_rpow (by positivity) (by positivity), inv_pow, Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), neg_div, neg_neg, ← Real.rpow_natCast t 2,
      ← Real.rpow_mul ht.le, ← Real.rpow_natCast t (Module.finrank ℝ E)]
    congr 2
    push_cast
    ring
  rw [hpow]
  congr 2
  field_simp

/-- **Change of variables for a dilate under the standard Gaussian.** For `t > 0`, every set `s`
and every function `g`, the integral of `g` over `t • s` against the standard Gaussian is the
integral over `s` of `g (t • x)` against the density `(2π)^(-d/2) t^d exp (-t² ‖x‖² / 2)`. -/
theorem setIntegral_smul_set_stdGaussian {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} (ht : 0 < t) (s : Set E) (g : E → F) :
    ∫ y in t • s, g y ∂stdGaussian E =
      ∫ x in s, ((2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * t ^ Module.finrank ℝ E *
        exp (-(t ^ 2 * ‖x‖ ^ 2) / 2)) • g (t • x) := by
  let e : E ≃ᵐ E := MeasurableEquiv.smul₀ t⁻¹ (inv_ne_zero ht.ne')
  have he : ⇑e = (t⁻¹ • ·) := MeasurableEquiv.coe_smul₀ _
  have hpre : e ⁻¹' s = t • s := by rw [he, Set.preimage_smul_inv₀ ht.ne']
  calc ∫ y in t • s, g y ∂stdGaussian E = ∫ y in e ⁻¹' s, g (t • e y) ∂stdGaussian E := by
        rw [hpre]
        congr 1 with y
        simp [he, smul_smul, ht.ne']
    _ = ∫ x in s, g (t • x) ∂(stdGaussian E).map e :=
        (setIntegral_map_equiv e (fun x ↦ g (t • x)) s).symm
    _ = _ := by
        rw [he, map_inv_smul_stdGaussian ht, setIntegral_withDensity_eq_setIntegral_toReal_smul' s
          (by fun_prop) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        congr 1 with x
        rw [ENNReal.toReal_ofReal (by positivity)]

/-- **Gaussian measure of a dilate.** For `t > 0` and every set `s`,
`γ (t • s) = ∫ x in s, (2π)^(-d/2) t^d exp (-t² ‖x‖² / 2) dx`. -/
theorem measureReal_smul_set_stdGaussian {t : ℝ} (ht : 0 < t) (s : Set E) :
    (stdGaussian E).real (t • s) =
      ∫ x in s, (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * t ^ Module.finrank ℝ E *
        exp (-(t ^ 2 * ‖x‖ ^ 2) / 2) := by
  simpa using setIntegral_smul_set_stdGaussian ht s fun _ ↦ (1 : ℝ)

/-- The derivative in `τ > 0` of the dilated Gaussian density `c τ^d exp (-τ² r / 2)`. -/
private theorem hasDerivAt_mul_pow_mul_exp (c r : ℝ) (d : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun τ ↦ c * τ ^ d * exp (-(τ ^ 2 * r) / 2))
      (τ⁻¹ * (c * τ ^ d * exp (-(τ ^ 2 * r) / 2) * (d - τ ^ 2 * r))) τ := by
  have h1 := ((hasDerivAt_pow d τ).const_mul c).mul
    ((((hasDerivAt_pow 2 τ).mul_const r).neg.div_const 2).exp)
  convert h1 using 1
  have hpow : (d : ℝ) * τ ^ (d - 1) * τ = d * τ ^ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · simp [h]
    · rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel h]
  simp only [Pi.neg_apply]
  generalize exp (-(τ ^ 2 * r) / 2) = X
  field_simp
  linear_combination (-(2 : ℝ)) * c * X * hpow

/-- For `t / 2 < τ < 3 t / 2`, the derivative of the dilated Gaussian density is dominated by
`2 / t * c * (3 t / 2)^d * exp (-(t² / 8) r) * (d + (3 t / 2)² r)`. -/
private theorem abs_inv_mul_mul_pow_mul_exp_le {c r t τ : ℝ} (d : ℕ) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hτ1 : t / 2 < τ) (hτ2 : τ < 3 * t / 2) :
    |τ⁻¹ * (c * τ ^ d * exp (-(τ ^ 2 * r) / 2) * (d - τ ^ 2 * r))| ≤
      2 / t * c * (3 * t / 2) ^ d * exp (-(t ^ 2 / 8) * r) * (d + (3 * t / 2) ^ 2 * r) := by
  have ht : 0 < t := by linarith [hτ1.trans hτ2]
  have hτ0 : 0 < τ := by linarith
  have hinv : τ⁻¹ ≤ 2 / t := by
    rw [← inv_div]
    exact inv_anti₀ (by positivity) hτ1.le
  have hexp : exp (-(τ ^ 2 * r) / 2) ≤ exp (-(t ^ 2 / 8) * r) := by
    have hsq : t ^ 2 / 4 ≤ τ ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right hsq hr
    gcongr
    linarith
  have habs : |(d : ℝ) - τ ^ 2 * r| ≤ d + (3 * t / 2) ^ 2 * r := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    gcongr
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hτ0),
    abs_of_nonneg (by positivity : 0 ≤ c * τ ^ d * exp (-(τ ^ 2 * r) / 2)), ← mul_assoc]
  calc τ⁻¹ * (c * τ ^ d * exp (-(τ ^ 2 * r) / 2)) * |(d : ℝ) - τ ^ 2 * r|
      ≤ 2 / t * (c * (3 * t / 2) ^ d * exp (-(t ^ 2 / 8) * r)) *
          (d + (3 * t / 2) ^ 2 * r) := by gcongr
    _ = _ := by ring

/-- For `b > 0`, the function `x ↦ K * exp (-b ‖x‖²) * (a + M ‖x‖²)` is integrable. -/
private theorem integrable_mul_exp_neg_mul_sq_norm_mul_add {b : ℝ} (hb : 0 < b) (K a M : ℝ) :
    Integrable fun x : E ↦ K * exp (-b * ‖x‖ ^ 2) * (a + M * ‖x‖ ^ 2) := by
  have h := TauCeti.integrable_norm_pow_two_mul_mul_exp_neg_mul_norm_sq (E := E) hb
  refine ((h 0).const_mul (K * a)).add ((h 1).const_mul (K * M)) |>.congr (.of_forall fun x ↦ ?_)
  simp only [mul_zero, pow_zero, mul_one, Pi.add_apply]
  ring

/-- **Differentiability of the Gaussian measure of dilates.** For every set `s` and `t > 0`, the
function `τ ↦ γ (τ • s)` is differentiable at `t`, with derivative
`t⁻¹ ∫ y in t • s, (d - ‖y‖²) dγ(y)`, where `d` is the dimension. -/
theorem hasDerivAt_measureReal_smul_set_stdGaussian {t : ℝ} (ht : 0 < t) (s : Set E) :
    HasDerivAt (fun τ ↦ (stdGaussian E).real (τ • s))
      (t⁻¹ * ∫ y in t • s, ((Module.finrank ℝ E : ℝ) - ‖y‖ ^ 2) ∂stdGaussian E) t := by
  set d := Module.finrank ℝ E
  set c : ℝ := (2 * π) ^ (-(d : ℝ) / 2)
  set F : ℝ → E → ℝ := fun τ x ↦ c * τ ^ d * exp (-(τ ^ 2 * ‖x‖ ^ 2) / 2) with hF
  set F' : ℝ → E → ℝ := fun τ x ↦ τ⁻¹ * (F τ x * (d - τ ^ 2 * ‖x‖ ^ 2)) with hF'
  have hpos : ∀ τ ∈ ball t (t / 2), t / 2 < τ ∧ τ < 3 * t / 2 := fun τ hτ ↦ by
    rw [Real.ball_eq_Ioo] at hτ
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hF_int : Integrable (F t) := by
    refine (integrable_mul_exp_neg_mul_sq_norm_mul_add (E := E) (b := t ^ 2 / 2) (by positivity)
      (c * t ^ d) 1 0).congr (.of_forall fun x ↦ ?_)
    simp only [hF, zero_mul, add_zero, mul_one]
    congr 2
    ring
  -- Differentiate under the integral sign, dominating the derivative for `τ` near `t`.
  obtain ⟨-, hD⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict s)
    (F := F) (F' := F') (x₀ := t) (ball_mem_nhds t (half_pos ht))
    (.of_forall fun τ ↦ by simp only [hF]; fun_prop) hF_int.integrableOn
    (by simp only [hF', hF]; fun_prop)
    (.of_forall fun x τ hτ ↦ abs_inv_mul_mul_pow_mul_exp_le d (by positivity) (sq_nonneg ‖x‖)
      (hpos τ hτ).1 (hpos τ hτ).2)
    (integrable_mul_exp_neg_mul_sq_norm_mul_add (by positivity) _ _ _).integrableOn
    (.of_forall fun x τ hτ ↦ hasDerivAt_mul_pow_mul_exp c _ d (by linarith [(hpos τ hτ).1]))
  have heq : (fun τ ↦ (stdGaussian E).real (τ • s)) =ᶠ[𝓝 t] fun τ ↦ ∫ x in s, F τ x := by
    filter_upwards [lt_mem_nhds ht] with τ hτ
    exact measureReal_smul_set_stdGaussian hτ s
  have hval : ∫ x in s, F' t x =
      t⁻¹ * ∫ y in t • s, ((d : ℝ) - ‖y‖ ^ 2) ∂stdGaussian E := by
    rw [setIntegral_smul_set_stdGaussian ht s, ← integral_const_mul]
    congr 1 with x
    rw [hF', norm_smul, Real.norm_of_nonneg ht.le, mul_pow, smul_eq_mul]
  exact hval ▸ hD.congr_of_eventuallyEq heq

end TauCeti.Probability

/-- **Perimeter against dilation for the standard Gaussian.** Let `C` be a convex set containing
the ball of radius `w > 0` about the origin. If `h ↦ γ (cthickening h C)` has right derivative `D`
at `0`, then `w * D ≤ ∫ y in C, (d - ‖y‖²) dγ(y)`, the derivative of `t ↦ γ (t • C)` at `t = 1`;
here `d` is the dimension. -/
theorem Convex.mul_le_integral_of_hasDerivWithinAt_stdGaussian_cthickening {C : Set E}
    (hC : Convex ℝ C) {w : ℝ} (hw : 0 < w) (hball : ball (0 : E) w ⊆ C) {D : ℝ}
    (hD : HasDerivWithinAt (fun h ↦ (stdGaussian E).real (Metric.cthickening h C)) D (Ici 0) 0) :
    w * D ≤ ∫ y in C, ((Module.finrank ℝ E : ℝ) - ‖y‖ ^ 2) ∂stdGaussian E := by
  have h := (TauCeti.Probability.hasDerivAt_measureReal_smul_set_stdGaussian one_pos C
    (E := E)).hasDerivWithinAt (s := Ici 1)
  simp only [inv_one, one_mul, one_smul] at h
  exact hC.mul_le_of_hasDerivWithinAt_measureReal_cthickening hw hball _ hD h
