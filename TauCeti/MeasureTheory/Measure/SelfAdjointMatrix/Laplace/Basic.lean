/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Analysis.Matrix.LogDet.Tube
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.CoordVolume
import Mathlib.Analysis.Fourier.FourierTransform

/-!
# Laplace integrals on the positive definite cone

Let `𝕜` be `ℝ` or `ℂ`, let `Ω` be the open cone of positive definite matrices in the real space of
self-adjoint `m × m` matrices over `𝕜`, and let `dX` be the coordinate measure
`TauCeti.SelfAdjointMatrix.coordVolume`. The following declarations are in
`TauCeti.SelfAdjointMatrix`.

## Main definitions

* `laplace f Z = ∫_Ω exp (-tr (Z X)) f X dX` for any complex matrix `Z`, viewing `X` over `ℂ`.
* `Damped f S` means absolute convergence at the self-adjoint matrix `S`.

## Main statements

* From `trace_tubePoint_mul_toComplex` in the tube module we obtain the weight
  at `tubePoint S T` as
  `exp (-(Re tr (S X) + i Re tr (T X)))` for self-adjoint `S` and `T`.
* `integrableOn_tubePoint_iff` identifies absolute convergence there with `Damped f S`.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped ComplexOrder TauCeti.SelfAdjointMatrix

namespace TauCeti.SelfAdjointMatrix

open scoped Matrix.Norms.Frobenius in
/-- At a tube point the Laplace integrand is the damped integrand multiplied by
the Fourier character of the imaginary part. -/
theorem exp_neg_trace_tubePoint_mul_toComplex_mul {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (S T : selfAdjoint.submodule ℝ (Matrix n n 𝕜))
    (f : selfAdjoint.submodule ℝ (Matrix n n 𝕜) → ℂ)
    (X : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
    exp (-(tubePoint S T * (X : Matrix n n 𝕜).toComplex).trace) * f X =
      Real.probChar (-inner ℝ X T) • ((Real.exp (-inner ℝ X S) : ℂ) * f X) := by
  simp only [trace_tubePoint_mul_toComplex, Circle.smul_def, Real.probChar_apply,
    smul_eq_mul, ofReal_exp, ofReal_neg, neg_add_rev, neg_mul, exp_add, mul_assoc]

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
  (S T : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  (f g : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℂ)

/-- The Laplace integral `∫_Ω exp (-tr (Z X)) f X dX` at any complex matrix `Z`, over the
positive definite cone with respect to `coordVolume`. -/
def laplace (Z : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  ∫ X in posCone 𝕜 (Fin m),
    exp (-(Z * (X : Matrix (Fin m) (Fin m) 𝕜).toComplex).trace) * f X ∂coordVolume 𝕜 m

/-- The defining integral for the cone Laplace transform. -/
theorem laplace_def (Z : Matrix (Fin m) (Fin m) ℂ) :
    laplace f Z = ∫ X in posCone 𝕜 (Fin m),
      exp (-(Z * (X : Matrix (Fin m) (Fin m) 𝕜).toComplex).trace) * f X ∂coordVolume 𝕜 m := (rfl)

/-- Absolute convergence of the Laplace integral at the self-adjoint matrix `S` means that
`exp (-Re tr (S X)) f X` is integrable over the cone for `coordVolume`. -/
def Damped (f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℂ)
    (S : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : Prop :=
  IntegrableOn (fun X ↦ (Real.exp (-inner ℝ X S) : ℂ) * f X) (posCone 𝕜 (Fin m)) (coordVolume 𝕜 m)

/-- Unfold `Damped` to its defining integrability condition for the Frobenius pairing. -/
theorem damped_iff : Damped f S ↔
    IntegrableOn (fun X ↦ (Real.exp (-inner ℝ X S) : ℂ) * f X) (posCone 𝕜 (Fin m))
      (coordVolume 𝕜 m) := Iff.rfl

/-- Absolute convergence at a tube point depends only on the real part `S`. -/
theorem integrableOn_tubePoint_iff :
    IntegrableOn (fun X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦
      exp (-(tubePoint S T * (X : Matrix (Fin m) (Fin m) 𝕜).toComplex).trace) * f X)
      (posCone 𝕜 (Fin m)) (coordVolume 𝕜 m) ↔ Damped f S := by
  simp only [exp_neg_trace_tubePoint_mul_toComplex_mul, damped_iff, IntegrableOn]
  exact VectorFourier.fourierIntegral_convergent_iff (L := innerₗ _)
    (μ := (coordVolume 𝕜 m).restrict (posCone 𝕜 (Fin m)))
    (f := fun X ↦ (Real.exp (-inner ℝ X S) : ℂ) * f X) Real.continuous_probChar continuous_inner T

variable {f g S}

/-- The zero function is damped at every self-adjoint matrix. -/
@[simp] theorem damped_zero : Damped 0 S := by
  simp [Damped]

/-- Damping at a fixed matrix is preserved by addition. -/
theorem Damped.add (hf : Damped f S) (hg : Damped g S) : Damped (f + g) S := by
  simpa only [Damped, IntegrableOn, Pi.add_apply, mul_add] using
    Integrable.fun_add hf hg

/-- Damping at a fixed matrix is preserved by subtraction. -/
theorem Damped.sub (hf : Damped f S) (hg : Damped g S) : Damped (f - g) S := by
  simpa only [Damped, IntegrableOn, Pi.sub_apply, mul_sub] using
    Integrable.sub' hf hg

/-- Multiplication by a complex constant preserves damping. -/
theorem Damped.const_mul (hf : Damped f S) (c : ℂ) : Damped (fun X ↦ c * f X) S := by
  simpa only [Damped, IntegrableOn, mul_left_comm c] using Integrable.const_mul hf c

/-- Damping depends only on the almost-everywhere values on the cone. -/
theorem Damped.congr (hf : Damped f S)
    (h : f =ᵐ[(coordVolume 𝕜 m).restrict (posCone 𝕜 (Fin m))] g) : Damped g S :=
  Integrable.congr hf (h.mono fun _ he ↦ congrArg (_ * ·) he)

variable (Z : Matrix (Fin m) (Fin m) ℂ)

/-- The Laplace transform of zero vanishes at every matrix. -/
@[simp] theorem laplace_zero : laplace (𝕜 := 𝕜) 0 Z = 0 := by
  simp [laplace]

/-- A complex constant factors out of the Laplace integral. -/
theorem laplace_const_mul (c : ℂ) :
    laplace (fun X ↦ c * f X) Z = c * laplace f Z := by
  simp only [laplace, ← integral_const_mul, mul_left_comm c]

/-- Almost-everywhere equality on the cone suffices for equality of Laplace integrals. -/
theorem laplace_congr (h : f =ᵐ[(coordVolume 𝕜 m).restrict (posCone 𝕜 (Fin m))] g) :
    laplace f Z = laplace g Z :=
  integral_congr_ae (h.mono fun _ he ↦ congrArg (_ * ·) he)

/-- At a tube point the Laplace integral is additive on functions damped at its real part. -/
theorem laplace_add (hf : Damped f S) (hg : Damped g S) :
    laplace (f + g) (tubePoint S T) = laplace f (tubePoint S T) + laplace g (tubePoint S T) := by
  simp only [laplace, Pi.add_apply, mul_add]
  exact integral_add ((integrableOn_tubePoint_iff S T f).mpr hf)
    ((integrableOn_tubePoint_iff S T g).mpr hg)

/-- At a tube point the Laplace integral respects differences of damped functions. -/
theorem laplace_sub (hf : Damped f S) (hg : Damped g S) :
    laplace (f - g) (tubePoint S T) = laplace f (tubePoint S T) - laplace g (tubePoint S T) := by
  simp only [laplace, Pi.sub_apply, mul_sub]
  exact integral_sub ((integrableOn_tubePoint_iff S T f).mpr hf)
    ((integrableOn_tubePoint_iff S T g).mpr hg)

end TauCeti.SelfAdjointMatrix
