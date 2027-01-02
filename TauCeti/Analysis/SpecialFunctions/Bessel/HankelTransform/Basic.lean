/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.Analysis.SpecialFunctions.Bessel.PlaneWave
import TauCeti.Analysis.Fourier.AngularMode
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Normed.MulAction
import TauCeti.MeasureTheory.Integral.EuclideanPlane

/-!
# The Hankel transform and the Fourier transform of an angular mode

The Hankel transform of order `ν` is `(H_ν φ)(R) = ∫₀^∞ φ(r) J_ν(R r) r dr`. On the plane, the
Fourier transform carries the angular mode `x ↦ φ(|x|) (x/|x|)ⁿ`, with `x` read as the complex
number `x₀ + x₁ i`, to an angular mode of the same order whose radial profile is the Hankel
transform of order `n`: in Mathlib's normalization `𝓕f(ξ) = ∫ e^{−2πi⟨x, ξ⟩} f(x) dx`,
`𝓕(φ(|x|) (x/|x|)ⁿ)(ρ e(ψ)) = 2π (−i)ⁿ e^{inψ} (Hₙφ)(2πρ)` for every real `ρ`, where
`e(ψ) = (cos ψ, sin ψ)`, whenever `r ↦ φ(r) r` is Lebesgue integrable on `(0, ∞)`.

The proof writes the Fourier integral in polar coordinates
(`MeasureTheory.Integrable.integral_eq_integral_circleSphereHomeomorph`) and evaluates the angular
integral by Bessel's integral `TauCeti.intervalIntegral_exp_inner_fourier`.

## Main definitions

* `TauCeti.hankelTransform`: the Hankel transform `(H_ν φ)(R) = ∫₀^∞ φ(r) J_ν(R r) r dr`.

## Main results

* `TauCeti.hankelTransform_add`, `TauCeti.hankelTransform_smul`, `TauCeti.hankelTransform_neg`:
  linearity in the profile, additivity where both integrals converge absolutely.
* `TauCeti.hankelTransform_congr_ae`: the transform depends on the profile only up to equality
  almost everywhere on `(0, ∞)`.
* `TauCeti.hankelTransform_zero_right`: the value `J_ν(0) ∫₀^∞ φ(r) r dr` at `R = 0`.
* `TauCeti.hankelTransform_int_neg`: for integer order, `(Hₙφ)(−R) = (−1)ⁿ (Hₙφ)(R)`.
* `TauCeti.fourier_angularMode`: the Fourier transform of an angular mode.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §4.4.2 (1)–(3), p. 196 (with the kernel `e^{+i⟨x, y⟩}`, so their `y` is our
  `−2πξ`).
* B. Braams, `lean-SFVK`, file `SFVK/MotionGroups/Hankel.lean` (`hankelTransform`,
  `fourier_angularMode`), <https://github.com/bjbraams/lean-SFVK>: the definition and the polar
  coordinate proof are adapted from there.
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter
open scoped Real InnerProductSpace FourierTransform

namespace TauCeti

/-- The Hankel transform of order `ν`, `(H_ν φ)(R) = ∫₀^∞ φ(r) J_ν(R r) r dr`, with
`J_ν = Complex.besselJ ν`. It is the Bochner integral, so it is `0` when the integrand is not
integrable on `(0, ∞)`. -/
def hankelTransform (ν : ℂ) (φ : ℝ → ℂ) (R : ℝ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), φ r * besselJ ν (R * r) * r

/-- The defining integral of the Hankel transform. -/
theorem hankelTransform_def (ν : ℂ) (φ : ℝ → ℂ) (R : ℝ) :
    hankelTransform ν φ R = ∫ r in Ioi (0 : ℝ), φ r * besselJ ν (R * r) * r := (rfl)

/-- The Hankel transform of the zero function vanishes. -/
@[simp]
theorem hankelTransform_zero (ν : ℂ) (R : ℝ) : hankelTransform ν 0 R = 0 := by
  simp [hankelTransform_def]

/-- The Hankel transform is additive in the profile where the integrals of both profiles converge
absolutely. -/
theorem hankelTransform_add {ν : ℂ} {φ χ : ℝ → ℂ} {R : ℝ}
    (hφ : IntegrableOn (fun r ↦ φ r * besselJ ν (R * r) * r) (Ioi 0))
    (hχ : IntegrableOn (fun r ↦ χ r * besselJ ν (R * r) * r) (Ioi 0)) :
    hankelTransform ν (φ + χ) R = hankelTransform ν φ R + hankelTransform ν χ R := by
  simp only [hankelTransform_def, ← integral_add hφ hχ, Pi.add_apply, add_mul]

/-- The Hankel transform of a scalar multiple of a profile. -/
@[simp]
theorem hankelTransform_smul (ν c : ℂ) (φ : ℝ → ℂ) (R : ℝ) :
    hankelTransform ν (c • φ) R = c * hankelTransform ν φ R := by
  simp only [hankelTransform_def, ← integral_const_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- The Hankel transform of the negative of a profile. -/
@[simp]
theorem hankelTransform_neg (ν : ℂ) (φ : ℝ → ℂ) (R : ℝ) :
    hankelTransform ν (-φ) R = -hankelTransform ν φ R := by
  simp only [hankelTransform_def, ← integral_neg, Pi.neg_apply, neg_mul]

/-- Profiles that agree almost everywhere on `(0, ∞)` have the same Hankel transform. -/
theorem hankelTransform_congr_ae (ν : ℂ) {φ χ : ℝ → ℂ}
    (h : φ =ᵐ[volume.restrict (Ioi 0)] χ) : hankelTransform ν φ = hankelTransform ν χ := by
  funext R
  rw [hankelTransform_def, hankelTransform_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with r hr
  rw [hr]

/-- The Hankel transform at radius zero is `J_ν(0)` times the integral of `φ(r) r`. -/
@[simp]
theorem hankelTransform_zero_right (ν : ℂ) (φ : ℝ → ℂ) :
    hankelTransform ν φ 0 = besselJ ν 0 * ∫ r in Ioi (0 : ℝ), φ r * r := by
  rw [hankelTransform_def, ← integral_const_mul]
  congr 1 with r
  rw [ofReal_zero, zero_mul]
  ring

/-- For integer order `n`, `(Hₙφ)(−R) = (−1)ⁿ (Hₙφ)(R)`. -/
theorem hankelTransform_int_neg (n : ℤ) (φ : ℝ → ℂ) (R : ℝ) :
    hankelTransform n φ (-R) = (-1) ^ n * hankelTransform n φ R := by
  simp only [hankelTransform_def, ← integral_const_mul]
  congr 1 with r
  rw [ofReal_neg, neg_mul, besselJ_int_neg]
  ring

/-- The angular factor of the polar Fourier integral in `fourier_angularMode`: at `p = (r, θ)`, the
plane wave of frequency `−2πr` in direction `ρ e(ψ)` times the character of order `n`. -/
private def angularModeKernel (n : ℤ) (ρ : ℝ) (ψ : AddCircle (2 * π)) (p : ℝ × ℝ) : ℂ :=
  exp (I * (-(2 * π * p.1) : ℂ) *
      (⟪ρ • (circleSphereHomeomorph ψ : EuclideanSpace ℝ (Fin 2)),
        (circleSphereHomeomorph p.2 : EuclideanSpace ℝ (Fin 2))⟫_ℝ : ℂ)) *
    AddCircle.fourier n (p.2 : AddCircle (2 * π))

private theorem continuous_angularModeKernel (n : ℤ) (ρ : ℝ) (ψ : AddCircle (2 * π)) :
    Continuous (angularModeKernel n ρ ψ) := by
  have hu : Continuous fun θ : ℝ => (circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2)) :=
    continuous_subtypeVal.comp
      (circleSphereHomeomorph.continuous.comp (AddCircle.continuous_mk' _))
  have hf : Continuous fun θ : ℝ => AddCircle.fourier n (θ : AddCircle (2 * π)) :=
    (AddCircle.fourier n).continuous.comp (AddCircle.continuous_mk' _)
  exact ((continuous_const.mul (by fun_prop)).mul (continuous_ofReal.comp
    (continuous_const.inner (hu.comp continuous_snd)))).cexp.mul (hf.comp continuous_snd)

private theorem norm_angularModeKernel (n : ℤ) (ρ : ℝ) (ψ : AddCircle (2 * π)) (p : ℝ × ℝ) :
    ‖angularModeKernel n ρ ψ p‖ = 1 := by
  have hphase (x y : ℝ) : I * (-(2 * π * x) : ℂ) * y = I * ((-(2 * π * x) * y : ℝ) : ℂ) := by
    push_cast
    ring
  rw [angularModeKernel, norm_mul, norm_fourier_apply, hphase, norm_exp_I_mul_ofReal, one_mul]

/-- Bessel's integral over the angles from `−π` to `π`, as the Hankel kernel at radius `−2πρ`. -/
private theorem integral_angularModeKernel (n : ℤ) (ρ : ℝ) (ψ : AddCircle (2 * π)) (r : ℝ) :
    ∫ θ in -π..π, angularModeKernel n ρ ψ (r, θ) =
      2 * π * I ^ n * AddCircle.fourier n ψ * besselJ n ((-(2 * π * ρ) : ℝ) * r) := by
  have hend : -π + 2 * π = π := by ring
  have harg : -(2 * π * r : ℂ) * ρ = (-(2 * π * ρ) : ℝ) * r := by
    push_cast
    ring
  have h := intervalIntegral_exp_inner_fourier (-π) (-(2 * π * r)) ρ ψ n
  rw [hend, harg] at h
  simp only [angularModeKernel, h]
  ring

/-- The integrand of the Fourier transform of an angular mode at the point of radius `r > 0` and
angle `θ`. -/
private theorem exp_smul_angularMode_smul_circleSphereHomeomorph (n : ℤ) (φ : ℝ → ℂ) (ρ : ℝ)
    (ψ : AddCircle (2 * π)) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦
        exp ((-2 * π * ⟪x, ρ • (circleSphereHomeomorph ψ : EuclideanSpace ℝ (Fin 2))⟫_ℝ : ℝ) * I) •
          (φ ‖x‖ * ((x 0 + x 1 * I) / ‖x‖) ^ n))
        (r • (circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2))) =
      φ r * angularModeKernel n ρ ψ (r, θ) := by
  have hphase : ((-2 * π * ⟪r • (circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2)),
        ρ • (circleSphereHomeomorph ψ : EuclideanSpace ℝ (Fin 2))⟫_ℝ : ℝ) : ℂ) * I =
      I * (-(2 * π * r) : ℂ) * (⟪ρ • (circleSphereHomeomorph ψ : EuclideanSpace ℝ (Fin 2)),
        (circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2))⟫_ℝ : ℂ) := by
    rw [real_inner_smul_left, real_inner_comm]
    push_cast
    ring
  dsimp only
  rw [hphase, div_norm_smul_circleSphereHomeomorph_zpow n hr,
    norm_smul_of_mem_sphere hr.le, smul_eq_mul, angularModeKernel]
  ring

/-- **Fourier transform of an angular mode** on the plane, in Mathlib's normalization: if
`r ↦ φ(r) r` is Lebesgue integrable on `(0, ∞)`, then for every real `ρ`
`𝓕(φ(|x|) (x/|x|)ⁿ)(ρ e(ψ)) = 2π (−i)ⁿ e^{inψ} (Hₙφ)(2πρ)`, with `x` read as the complex number
`x₀ + x₁ i` and `e(ψ) = (cos ψ, sin ψ)`. At `x = 0` the mode takes the value given by Lean's
conventions, which does not affect the integral. -/
theorem fourier_angularMode (n : ℤ) (φ : ℝ → ℂ)
    (hφ : IntegrableOn (fun r => φ r * r) (Ioi 0)) (ρ : ℝ) (ψ : AddCircle (2 * π)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin 2) => φ ‖x‖ * ((x 0 + x 1 * I) / ‖x‖) ^ n)
        (ρ • (circleSphereHomeomorph ψ : EuclideanSpace ℝ (Fin 2))) =
      2 * π * (-I) ^ n * AddCircle.fourier n ψ * hankelTransform n φ (2 * π * ρ) := by
  have hpoint {r : ℝ} (hr : 0 < r) (θ : ℝ) :=
    exp_smul_angularMode_smul_circleSphereHomeomorph n φ ρ ψ hr θ
  rw [Real.fourier_eq']
  set g : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
    exp ((-2 * π * ⟪x, ρ • (circleSphereHomeomorph ψ : EuclideanSpace ℝ (Fin 2))⟫_ℝ : ℝ) * I) •
      (φ ‖x‖ * ((x 0 + x 1 * I) / ‖x‖) ^ n)
  have hg : Integrable g := by
    rw [← integrableOn_smul_comp_smul_circleSphereHomeomorph_iff]
    have hK : IntegrableOn (fun p : ℝ × ℝ ↦ (φ p.1 * p.1) * angularModeKernel n ρ ψ p)
        (Ioi 0 ×ˢ Ioo (-π) π) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (hφ.comp_fst _).mul_bdd (continuous_angularModeKernel n ρ ψ).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ (norm_angularModeKernel n ρ ψ p).le)
    refine hK.congr_fun (fun p hp ↦ ?_) (measurableSet_Ioi.prod measurableSet_Ioo)
    simp only [hpoint hp.1, real_smul]
    ring
  have hpow : I ^ n * (-1 : ℂ) ^ n = (-I) ^ n := by rw [← mul_zpow, mul_neg_one]
  -- Bessel's integral over the angles gives the Hankel transform at `-(2πρ)`
  calc ∫ x, g x = ∫ r in Ioi (0 : ℝ), r • ∫ θ in -π..π,
        g (r • (circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2))) :=
        hg.integral_eq_integral_circleSphereHomeomorph
    _ = 2 * π * I ^ n * AddCircle.fourier n ψ * hankelTransform n φ (-(2 * π * ρ)) := by
        rw [hankelTransform_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
        simp only [hpoint hr, intervalIntegral.integral_const_mul, integral_angularModeKernel,
          real_smul]
        ring
    _ = _ := by
        rw [hankelTransform_int_neg, ← hpow]
        ring

/-- A.e. strongly measurable data give a strongly measurable transform at every order. -/
theorem stronglyMeasurable_hankelTransform (ν : ℂ) {φ : ℝ → ℂ}
    (hφ : AEStronglyMeasurable φ (volume.restrict (Ioi 0))) :
    StronglyMeasurable (hankelTransform ν φ) := by
  rw [hankelTransform_congr_ae ν hφ.ae_eq_mk]
  have h : Measurable fun p : ℝ × ℝ ↦ hφ.mk φ p.2 * besselJ ν (p.1 * p.2) * p.2 := by fun_prop
  simpa only [funext (hankelTransform_def ν (hφ.mk φ))] using
    h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))

end TauCeti
