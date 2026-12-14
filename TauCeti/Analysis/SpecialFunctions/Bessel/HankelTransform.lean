/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.Analysis.SpecialFunctions.Bessel.PlaneWave
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.Analysis.Fourier.Monomial

/-!
# The Hankel transform and the Fourier transform of an angular mode

The Hankel transform of order `ν` is `(H_ν φ)(R) = ∫₀^∞ φ(r) J_ν(R r) r dr`. On the plane, the
Fourier transform carries the angular mode `x ↦ φ(|x|) (x/|x|)ⁿ`, with `x` read as the complex
number `x₀ + x₁ i`, to an angular mode of the same order whose radial profile is the Hankel
transform of order `n`: in Mathlib's normalization `𝓕f(ξ) = ∫ e^{−2πi⟨x, ξ⟩} f(x) dx`,
`𝓕(φ(|x|) (x/|x|)ⁿ)(ρ e(ψ)) = 2π (−i)ⁿ e^{inψ} (Hₙφ)(2πρ)` for every real `ρ`, where
`e(ψ) = (cos ψ, sin ψ)`, whenever `∫₀^∞ |φ(r)| r dr < ∞`.

The proof writes the Fourier integral in polar coordinates and evaluates the angular integral by
Bessel's integral `TauCeti.integral_exp_inner_fourier`.

## Main definitions

* `TauCeti.hankelTransform`: the Hankel transform `(H_ν φ)(R) = ∫₀^∞ φ(r) J_ν(R r) r dr`.

## Main results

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

local instance hankelTransformTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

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

/-- For integer order `n`, `(Hₙφ)(−R) = (−1)ⁿ (Hₙφ)(R)`. -/
theorem hankelTransform_int_neg (n : ℤ) (φ : ℝ → ℂ) (R : ℝ) :
    hankelTransform n φ (-R) = (-1) ^ n * hankelTransform n φ R := by
  simp only [hankelTransform_def, ← integral_const_mul]
  congr 1 with r
  rw [ofReal_neg, neg_mul, besselJ_int_neg]
  ring

/-- The angular mode `(x/|x|)ⁿ` at `r e(θ)` with `r > 0` is the character `e^{inθ}`. -/
private theorem angularMode_smul_circleSphereHomeomorph (n : ℤ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    (((r • (circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2))) 0 +
        (r • (circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2))) 1 * I) /
        ‖r • (circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2))‖) ^ n =
      AddCircle.fourier n (θ : AddCircle (2 * π)) := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le,
    AddCircle.fourier_coe_two_pi, mul_assoc (n : ℂ), exp_intCast_mul, exp_mul_I,
    circleSphereHomeomorph_coe]
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, ofReal_mul,
    ofReal_cos, ofReal_sin]
  congr 1
  field_simp

/-- **Fourier transform of an angular mode** on the plane, in Mathlib's normalization: for
`∫₀^∞ |φ(r)| r dr < ∞` and every real `ρ`,
`𝓕(φ(|x|) (x/|x|)ⁿ)(ρ e(ψ)) = 2π (−i)ⁿ e^{inψ} (Hₙφ)(2πρ)`, with `x` read as the complex number
`x₀ + x₁ i` and `e(ψ) = (cos ψ, sin ψ)`. At `x = 0` the mode takes the value given by Lean's
conventions, which does not affect the integral. -/
theorem fourier_angularMode (n : ℤ) (φ : ℝ → ℂ)
    (hφ : IntegrableOn (fun r => φ r * r) (Ioi 0)) (ρ : ℝ) (ψ : AddCircle (2 * π)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin 2) => φ ‖x‖ * ((x 0 + x 1 * I) / ‖x‖) ^ n)
        (ρ • (circleSphereHomeomorph ψ : EuclideanSpace ℝ (Fin 2))) =
      2 * π * (-I) ^ n * AddCircle.fourier n ψ * hankelTransform n φ (2 * π * ρ) := by
  -- the plane wave times the character of order `n`, at radius `r` and angle `θ`
  set P : ℝ → ℝ → ℂ := fun r θ =>
    exp (I * (-(2 * π * r) : ℂ) *
      (⟪ρ • (circleSphereHomeomorph ψ : EuclideanSpace ℝ (Fin 2)),
        (circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2))⟫_ℝ : ℂ)) *
      AddCircle.fourier n (θ : AddCircle (2 * π))
  have hPc : Continuous (Function.uncurry P) := by
    have hu : Continuous fun θ : ℝ => (circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2)) :=
      continuous_subtypeVal.comp
        (circleSphereHomeomorph.continuous.comp (AddCircle.continuous_mk' _))
    have hf : Continuous fun θ : ℝ => AddCircle.fourier n (θ : AddCircle (2 * π)) :=
      (AddCircle.fourier n).continuous.comp (AddCircle.continuous_mk' _)
    exact ((continuous_const.mul (by fun_prop)).mul (continuous_ofReal.comp
      (continuous_const.inner (hu.comp continuous_snd)))).cexp.mul (hf.comp continuous_snd)
  have hP (p : ℝ × ℝ) : ‖Function.uncurry P p‖ ≤ 1 := by
    simp only [Function.uncurry, P, norm_mul, AddCircle.fourier_coe_two_pi, norm_exp]
    simp
  have hKi := (hφ.comp_fst ((volume : Measure ℝ).restrict (Ioo (-π) π))).mul_bdd
    hPc.aestronglyMeasurable (Eventually.of_forall hP)
  -- polar coordinates on the plane, through its identification with `ℂ`
  set e := Complex.orthonormalBasisOneI.repr
  have hpolar (p : ℝ × ℝ) : e (Complex.polarCoord.symm p) =
      p.1 • (circleSphereHomeomorph p.2 : EuclideanSpace ℝ (Fin 2)) := by
    ext i
    fin_cases i <;> simp [e, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [Real.fourier_eq', ← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding,
    ← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  simp_rw [hpolar]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      (g := fun p : ℝ × ℝ => (φ p.1 * p.1) * Function.uncurry P p) fun p hp => ?_,
    Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hKi, hankelTransform_def,
    ← integral_const_mul]
  · refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only [Function.uncurry_apply_pair, P, integral_const_mul,
      integral_Ioo_exp_inner_fourier]
    have hpow : I ^ n * (-1 : ℂ) ^ n = (-I) ^ n := by rw [← mul_zpow, mul_neg_one]
    rw [show -(2 * π * r : ℂ) * ρ = -(↑(2 * π * ρ) * r) by push_cast; ring, besselJ_int_neg,
      ← hpow]
    ring
  · rw [smul_eq_mul, angularMode_smul_circleSphereHomeomorph n hp.1, norm_smul,
      norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hp.1.le, real_inner_smul_left,
      real_inner_comm, real_smul]
    simp only [Function.uncurry, P]
    push_cast
    ring_nf

end TauCeti
