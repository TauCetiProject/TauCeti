/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional
import TauCeti.Probability.Distributions.VonMisesFisher.Normalizer

/-!
# The zonal Bessel functions

The zonal Bessel function of `ℝⁿ` is
`Ω_n(λ, r) = Γ(n/2) ∑ₖ (-λ²r²/4)ᵏ / (k! Γ(k + n/2))`, entire in `λ` and `r`
(Vilenkin–Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2, §9.3.2 (8)–(10),
p. 48, and §9.3.3 (1)–(3), pp. 48–49; DLMF 10.9.4). It is `Γ(n/2) ₀F₁(; n/2; -(λr)²/4)`, the
normalized Bessel function `Γ(n/2) (2/(λr))^{n/2-1} J_{n/2-1}(λr)`, the mean of the plane wave
`e^{iλ⟨a, ξ⟩}` over the unit sphere when `r = |a|`, and the solution of the radial equation
`Ω'' + ((n - 1)/r) Ω' = -λ² Ω` regular at the origin.

## Main definitions and results

* `TauCeti.besselZonal n λ r`: the zonal Bessel function `Ω_n(λ, r)`.
* `TauCeti.besselZonal_eq_regularizedHGFun`: `Ω_n(λ, r) = Γ(n/2) ₀F₁(; n/2; -(λr)²/4)`.
* `TauCeti.besselZonal_eq_besselJ`: the Bessel form, for `λ` in the slit plane and `r > 0`.
* `TauCeti.besselZonal_eq_integral_sphere`: `Ω_n(λ, |a|)` is the mean of `e^{iλ⟨a, ξ⟩}` over
  the unit sphere of `ℝⁿ`, for every `n` and every complex `λ`.
* `TauCeti.contDiff_besselZonal`: `Ω_n(λ, ·)` is real analytic.
* `TauCeti.besselZonal_ode`: the radial equation.
* `TauCeti.besselZonal_zero_right`, `TauCeti.besselZonal_one`: `Ω_n(λ, 0) = 1` for `n ≥ 1`, and
  `Ω₁(λ, r) = cos(λr)`.

## Implementation notes

The sphere mean is proved for real imaginary frequencies `λ = -it` from the von Mises–Fisher
normalizer `TauCeti.Probability.integral_exp_inner_uniformSphereMeasure_eq_regularizedHGFun`
(for `n ≥ 2`) and from the Rademacher law of a coordinate of the two-point sphere (for `n = 1`),
and extended to every complex `λ` by the identity theorem, both sides being entire.

The definition and the proofs are adapted from lean-SFVK
(<https://github.com/bjbraams/lean-SFVK>): `SFVK/MotionGroups/Basic/Zonal.lean`
(`SFVK.MotionGroups.besselZonal`) and `SFVK/MotionGroups/Spherical.lean`
(`besselZonal_eq_besselJ`, `besselZonal_zero_right`, `besselZonal_eq_integral_sphere`,
`contDiff_besselZonal`, `besselZonal_ode`).
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real InnerProductSpace Topology ContDiff Nat

namespace TauCeti

/-- The zonal Bessel function `Ω_n(λ, r) = Γ(n/2) ∑ₖ (-λ²r²/4)ᵏ / (k! Γ(k + n/2))`, entire in
`λ` and `r`. -/
noncomputable def besselZonal (n : ℕ) (lam : ℂ) (r : ℝ) : ℂ :=
  Complex.Gamma (n / 2) *
    ∑' k : ℕ, (-(lam ^ 2) * r ^ 2 / 4) ^ k / ((k.factorial : ℂ) * Complex.Gamma (k + n / 2))

/-- The defining series of `besselZonal`. -/
theorem besselZonal_def (n : ℕ) (lam : ℂ) (r : ℝ) :
    besselZonal n lam r =
      Complex.Gamma (n / 2) *
        ∑' k : ℕ, (-(lam ^ 2) * r ^ 2 / 4) ^ k /
          ((k.factorial : ℂ) * Complex.Gamma (k + n / 2)) := by
  rw [besselZonal]

/-- The zonal Bessel function is the regularized hypergeometric function
`Γ(n/2) ₀F₁(; n/2; -(λr)²/4)`. -/
theorem besselZonal_eq_regularizedHGFun (n : ℕ) (lam : ℂ) (r : ℝ) :
    besselZonal n lam r =
      Gamma (n / 2) * regularizedHGFun 0 {(n : ℂ) / 2} (-(lam * r) ^ 2 / 4) := by
  rw [besselZonal_def,
    ← (hasSum_regularizedHGFun (a := 0) (b := {(n : ℂ) / 2}) (by simp) _).tsum_eq]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [regularizedHGFunCoeff_zero_singleton, add_comm ((n : ℂ) / 2)]
  ring

/-- `Ω_n(λ, 0) = 1` for `n ≥ 1`. -/
@[simp]
theorem besselZonal_zero_right {n : ℕ} (hn : 1 ≤ n) (lam : ℂ) : besselZonal n lam 0 = 1 := by
  have hG : Gamma ((n : ℂ) / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    rw [div_ofNat_re, natCast_re]
    exact div_pos (by exact_mod_cast hn) two_pos)
  rw [besselZonal_eq_regularizedHGFun]
  simp [hG]

/-- `Γ(1/2) ₀F₁(; 1/2; w²/4) = cosh w`. -/
theorem Gamma_one_half_mul_regularizedHGFun_sq_div_four (w : ℂ) :
    Gamma (1 / 2) * regularizedHGFun 0 {1 / 2} (w ^ 2 / 4) = cosh w := by
  have hs := (hasSum_regularizedHGFun (a := 0) (b := {1 / 2}) (by simp) (w ^ 2 / 4)).mul_left
    (Gamma (1 / 2))
  refine hs.unique ?_
  convert w.hasSum_cosh using 1
  funext k
  have h0 := Gamma_natCast_add_half_eq_factorial 0
  have hk := Gamma_natCast_add_half_eq_factorial k
  simp only [Nat.cast_zero, zero_add, mul_zero, Nat.factorial_zero, Nat.cast_one, pow_zero,
    mul_one, div_one] at h0
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have h2kf : ((2 * k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [regularizedHGFunCoeff_zero_singleton, add_comm (1 / 2 : ℂ), hk, h0, div_pow, pow_mul]
  field_simp

/-- `Ω₁(λ, r) = cos(λr)`. -/
theorem besselZonal_one (lam : ℂ) (r : ℝ) : besselZonal 1 lam r = cos (lam * r) := by
  rw [besselZonal_eq_regularizedHGFun, Nat.cast_one,
    show -(lam * r) ^ 2 / 4 = (lam * r * I) ^ 2 / 4 by rw [mul_pow _ I, I_sq]; ring,
    Gamma_one_half_mul_regularizedHGFun_sq_div_four, cosh_mul_I]

/-- **Bessel form of the zonal function**: for `λ` in the slit plane and `r > 0`,
`Ω_n(λ, r) = Γ(n/2) (2/(λr))^{n/2-1} J_{n/2-1}(λr)`. -/
theorem besselZonal_eq_besselJ {n : ℕ} {lam : ℂ} (hlam : lam ∈ slitPlane) {r : ℝ}
    (hr : 0 < r) :
    besselZonal n lam r =
      Complex.Gamma (n / 2) * (2 / (lam * r)) ^ ((n : ℂ) / 2 - 1) *
        besselJ ((n : ℂ) / 2 - 1) (lam * r) := by
  have hz : lam * r / 2 = ((r / 2 : ℝ) : ℂ) * lam := by push_cast; ring
  have hz₀ : lam * r / 2 ≠ 0 := by
    rw [hz]
    exact mul_ne_zero (ofReal_ne_zero.mpr (div_pos hr two_pos).ne') (slitPlane_ne_zero hlam)
  have hzarg : (lam * r / 2).arg ≠ π := by
    rw [hz, arg_ofReal_mul (by positivity : 0 < r / 2)]
    exact (mem_slitPlane_iff_arg.mp hlam).1
  have hp : (lam * r / 2) ^ ((n : ℂ) / 2 - 1) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz₀)
  rw [besselZonal_eq_regularizedHGFun, besselJ, ← inv_div (lam * r) 2, inv_cpow _ _ hzarg,
    sub_add_cancel, mul_assoc, inv_mul_cancel_left₀ hp]
  congr 2
  ring

/-- The derivative of `t ↦ ₀F₁(; c; A t²)` along the real line. -/
private theorem hasDerivAt_regularizedHGFun_mul_sq (c A : ℂ) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ regularizedHGFun 0 {c} (A * (t : ℂ) ^ 2))
      (2 * A * r * regularizedHGFun 0 {c + 1} (A * (r : ℂ) ^ 2)) r := by
  have h := ((hasDerivAt_regularizedHGFun_zero_singleton c (A * (r : ℂ) ^ 2)).comp
    (r : ℂ) ((hasDerivAt_pow 2 (r : ℂ)).const_mul A)).comp_ofReal
  convert h using 1
  · ext t
    rfl
  · simp only [Nat.cast_ofNat]
    ring

/-- `Ω_n(λ, r) = Γ(n/2) ₀F₁(; n/2; A r²)` with `A = -λ²/4`. -/
private theorem besselZonal_eq_fun (n : ℕ) (lam : ℂ) :
    besselZonal n lam = fun t : ℝ ↦
      Gamma (n / 2) * regularizedHGFun 0 {(n : ℂ) / 2} (-(lam ^ 2) / 4 * (t : ℂ) ^ 2) := by
  funext t
  rw [besselZonal_eq_regularizedHGFun]
  congr 2
  ring

/-- **Real-analyticity of the zonal function** in `r`. -/
theorem contDiff_besselZonal (n : ℕ) (lam : ℂ) : ContDiff ℝ ω (besselZonal n lam) := by
  rw [besselZonal_eq_fun, contDiff_iff_contDiffAt]
  intro r
  have h : AnalyticAt ℂ (fun z : ℂ ↦
      Gamma (n / 2) * regularizedHGFun 0 {(n : ℂ) / 2} (-(lam ^ 2) / 4 * z ^ 2)) r :=
    analyticAt_const.mul ((analyticAt_regularizedHGFun_zero _).comp (by fun_prop))
  exact (h.restrictScalars.comp (ofRealCLM.analyticAt r)).contDiffAt

/-- **Radial equation**: `Ω'' + ((n - 1)/r) Ω' = -λ² Ω` for `r > 0`. -/
theorem besselZonal_ode (n : ℕ) (lam : ℂ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (besselZonal n lam)) r + ((n : ℂ) - 1) / r * deriv (besselZonal n lam) r =
      -lam ^ 2 * besselZonal n lam r := by
  have hd : deriv (besselZonal n lam) = fun t : ℝ ↦ Gamma (n / 2) * (2 * (-(lam ^ 2) / 4) * t *
      regularizedHGFun 0 {(n : ℂ) / 2 + 1} (-(lam ^ 2) / 4 * (t : ℂ) ^ 2)) := by
    rw [besselZonal_eq_fun]
    funext t
    exact ((hasDerivAt_regularizedHGFun_mul_sq _ _ t).const_mul _).deriv
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (-(lam ^ 2) / 4) * (t : ℂ)) (2 * (-(lam ^ 2) / 4)) r := by
    simpa using ((hasDerivAt_id (r : ℂ)).const_mul (2 * (-(lam ^ 2) / 4))).comp_ofReal
  have hdd := ((hlin.mul (hasDerivAt_regularizedHGFun_mul_sq ((n : ℂ) / 2 + 1) (-(lam ^ 2) / 4)
    r)).const_mul (Gamma (n / 2))).deriv
  have hj := regularizedHGFun_zero_singleton_eq_mul_add_mul ((n : ℂ) / 2)
    (-(lam ^ 2) / 4 * (r : ℂ) ^ 2)
  simp only [Pi.mul_apply] at hdd
  rw [hd, hdd, congrFun (besselZonal_eq_fun n lam) r]
  beta_reduce
  rw [hj, show (n : ℂ) / 2 + 1 + 1 = n / 2 + 2 by
    ring]
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  field_simp
  ring

/-- The integral of `exp (z ⟪a, ξ⟫)` against the uniform law on the sphere is entire in `z`. -/
private theorem analyticOnNhd_integral_exp_mul_inner {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∫ x, exp (z * (⟪a, (x : EuclideanSpace ℝ (Fin n))⟫_ℝ : ℝ))
      ∂Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) univ := fun z _ ↦ by
  let σ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℂ :=
    (⟪a, (x : EuclideanSpace ℝ (Fin n))⟫_ℝ : ℝ)
  have hs : Continuous σ := continuous_ofReal.comp (continuous_const.inner continuous_subtypeVal)
  have h := analyticAt_integral_smul (g := fun _ ↦ (1 : ℂ)) (p := z)
    (μ := Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
    (f := fun p : ℂ × ℂ ↦ exp (p.1 * p.2)) (isCompact_range hs) hs (fun x ↦ mem_range_self x)
    (fun _ _ ↦ (analyticAt_fst.mul analyticAt_snd).cexp) (integrable_const 1)
  simpa only [one_smul] using h

/-- On the real axis, the uniform sphere mean of `exp (t ⟪a, ξ⟫)` is
`Γ(n/2) ₀F₁(; n/2; (t |a|)²/4)`: the von Mises–Fisher normalizer for `n ≥ 2`, and
`cosh (t |a|)` on the two-point sphere for `n = 1`; for `n = 0` both sides vanish. -/
private theorem integral_exp_ofReal_mul_inner {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ∫ x, exp ((t : ℂ) * (⟪a, (x : EuclideanSpace ℝ (Fin n))⟫_ℝ : ℝ))
        ∂Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      Gamma (n / 2) * regularizedHGFun 0 {(n : ℂ) / 2} (((t : ℂ) * ‖a‖) ^ 2 / 4) := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ := Probability.uniformSphereMeasure E
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Metric.sphere (0 : E) 1) := ⟨fun x ↦ by
      simpa [Subsingleton.elim (x : E) 0] using x.property⟩
    rw [integral_of_isEmpty, Nat.cast_zero, zero_div, Gamma_zero, zero_mul]
  have hdim : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hFlift : ∫ x, exp ((t : ℂ) * (⟪a, (x : E)⟫_ℝ : ℝ)) ∂μ =
      ((∫ x, Real.exp ⟪t • a, (x : E)⟫_ℝ ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [real_inner_smul_left, ofReal_exp]
  have hnorm' : ‖t • a‖ = |t| * ‖a‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hsq : ((|t| : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 := by rw [← ofReal_pow, sq_abs, ofReal_pow]
  change ∫ x, exp ((t : ℂ) * (⟪a, (x : E)⟫_ℝ : ℝ)) ∂μ = _
  rw [hFlift]
  by_cases h₁ : n = 1
  · subst h₁
    have hm := Probability.map_inner_uniformSphereMeasure_eq_map_rademacher_of_finrank_eq_one
      hdim (t • a)
    have hExp : ∫ x, Real.exp ⟪t • a, (x : E)⟫_ℝ ∂μ = Real.cosh ‖t • a‖ := by
      rw [← integral_map (f := Real.exp) (by fun_prop) (by fun_prop)]
      change (∫ y, Real.exp y ∂μ.map (fun x : Metric.sphere (0 : E) 1 ↦ ⟪t • a, (x : E)⟫_ℝ)) = _
      rw [hm, integral_map (by fun_prop) (by fun_prop), Probability.integral_rademacherMeasure]
      simp [Real.cosh_eq, smul_eq_mul]
      ring
    rw [hExp, ofReal_cosh, hnorm', Nat.cast_one,
      show ((t : ℂ) * ‖a‖) ^ 2 / 4 = (((|t| * ‖a‖ : ℝ)) : ℂ) ^ 2 / 4 by
        push_cast; rw [mul_pow, mul_pow, hsq]]
    exact (Gamma_one_half_mul_regularizedHGFun_sq_div_four _).symm
  · have h₂ : 2 ≤ Module.finrank ℝ E := by omega
    rw [Probability.integral_exp_inner_uniformSphereMeasure_eq_regularizedHGFun h₂, hdim,
      ofReal_mul, ← Gamma_ofReal]
    have him := regularizedHGFun_zero_singleton_ofReal_im ((n : ℝ) / 2) (‖t • a‖ ^ 2 / 4)
    rw [show (((regularizedHGFun 0 {(((n : ℝ) / 2 : ℝ) : ℂ)} ((‖t • a‖ ^ 2 / 4 : ℝ) : ℂ)).re :
        ℝ) : ℂ) = regularizedHGFun 0 {(((n : ℝ) / 2 : ℝ) : ℂ)} ((‖t • a‖ ^ 2 / 4 : ℝ) : ℂ) from
      ext (by simp) (by simp only [ofReal_im]; exact him.symm), hnorm']
    push_cast
    rw [mul_pow, mul_pow, hsq]

/-- **Integral over the sphere**: `Ω_n(λ, |a|)` is the mean of `e^{iλ⟨a, ξ⟩}` over the unit
sphere of `ℝⁿ`, for every complex `λ`. (For `n = 0` both sides vanish: `Γ(0) = 0` and the
sphere is empty.) -/
theorem besselZonal_eq_integral_sphere {n : ℕ} (lam : ℂ)
    (a : EuclideanSpace ℝ (Fin n)) :
    besselZonal n lam ‖a‖ =
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ).toReal⁻¹ *
        ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Complex.exp (I * lam * (⟪a, (ξ : EuclideanSpace ℝ (Fin n))⟫_ℝ : ℝ))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let E := EuclideanSpace ℝ (Fin n)
  have hnorm (f : Metric.sphere (0 : E) 1 → ℂ) :
      ∫ x, f x ∂Probability.uniformSphereMeasure E =
        ((volume : Measure E).toSphere univ).toReal⁻¹ *
          ∫ x, f x ∂(volume : Measure E).toSphere := by
    rw [Probability.uniformSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
      real_smul]
  change besselZonal n lam ‖a‖ = _
  rw [← hnorm]
  -- both sides as entire functions of `z = iλ`, equal on the real axis
  let G (z : ℂ) := Gamma (n / 2) * regularizedHGFun 0 {(n : ℂ) / 2} ((z * ‖a‖) ^ 2 / 4)
  have hG : AnalyticOnNhd ℂ G univ := fun z _ ↦
    analyticAt_const.mul ((analyticAt_regularizedHGFun_zero _).comp (by fun_prop))
  have hpos : Tendsto ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_ofReal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds |>.trans (by simp), eventually_nhdsWithin_of_forall fun t ht ↦
        ofReal_ne_zero.mpr ht⟩
  have h := congrFun ((analyticOnNhd_integral_exp_mul_inner a).eq_of_frequently_eq hG
    (hpos.frequently (Eventually.frequently (Eventually.of_forall
      (integral_exp_ofReal_mul_inner a))))) (I * lam)
  simp only at h
  rw [h, besselZonal_eq_regularizedHGFun]
  simp only [G]
  congr 2
  rw [mul_assoc I lam, mul_pow I, I_sq]
  ring

end TauCeti
