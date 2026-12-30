/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.LogDet.Tube
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.CoordVolume
import TauCeti.Analysis.Convolution.MultiplicativeWeight
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosDef.Measurable
import Mathlib.Analysis.Fourier.FourierTransform

/-!
# The convolution theorem for Laplace integrals on the positive definite cone

Let `𝕜` be `ℝ` or `ℂ`, let `Ω` be the open cone of positive definite matrices in the real space of
self-adjoint `m × m` matrices over `𝕜`, and let `dX` be the coordinate measure
`TauCeti.SelfAdjointMatrix.coordVolume`. The following declarations are in
`TauCeti.SelfAdjointMatrix`.

## Main definitions

* `posCone 𝕜 m` is `Ω`, and `coneInterval X` consists of the matrices `Y` with `Y, X - Y ∈ Ω`.
* `laplace f Z = ∫_Ω exp (-tr (Z X)) f X dX` for any complex matrix `Z`, viewing `X` over `ℂ`.
* `Damped f S` means absolute convergence at the self-adjoint matrix `S`.
* `coneConv f g X = ∫_{0 < Y < X} f (X - Y) g Y dY` is the convolution of the zero extensions.

## Main statements

* From `trace_tubePoint_mul_toComplex` in the tube module we obtain the weight
  at `tubePoint S T` as
  `exp (-(Re tr (S X) + i Re tr (T X)))` for self-adjoint `S` and `T`.
* `integrableOn_tubePoint_iff` identifies absolute convergence there with `Damped f S`.
* `coneConv_eq_zero` shows that the convolution vanishes outside `Ω` by additive closure.
* `laplace_coneConv` proves that if both Laplace integrals converge absolutely at `S`, then
  the convolution integral converges absolutely almost everywhere in `Ω`, its Laplace integral
  converges absolutely at `S`, and its transform at `S + i T` is the product of the transforms.
  No positivity of `S` is needed.

## References

* A. K. Gupta and D. K. Nagar, *Matrix Variate Distributions*, Chapman & Hall/CRC, 1999, (1.4.4),
  p. 18.
* C. S. Herz, *Bessel functions of matrix argument*, Ann. of Math. 61 (1955), 474–523, p. 480.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped ComplexOrder Pointwise TauCeti.SelfAdjointMatrix

namespace TauCeti.SelfAdjointMatrix

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
  (S T X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))

/-- The open cone of positive definite self-adjoint matrices. -/
def posCone (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) :
    Set (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :=
  {X | (X : Matrix (Fin m) (Fin m) 𝕜).PosDef}

/-- Membership in the cone is positive definiteness of the underlying matrix. -/
@[simp] theorem mem_posCone : X ∈ posCone 𝕜 m ↔ (X : Matrix (Fin m) (Fin m) 𝕜).PosDef :=
  Iff.rfl

/-- The positive definite cone is open in the self-adjoint subspace. -/
theorem isOpen_posCone : IsOpen (posCone 𝕜 m) :=
  Matrix.isOpen_setOfPred_posDef_selfAdjoint_submodule

/-- The positive definite cone is measurable for the Borel structure. -/
theorem measurableSet_posCone [MeasurableSpace 𝕜] [BorelSpace 𝕜] :
    MeasurableSet (posCone 𝕜 m) :=
  Matrix.measurableSet_setOf_posDef_selfAdjoint

/-- The positive definite cone is closed under addition. -/
theorem add_mem_posCone {X Y : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hX : X ∈ posCone 𝕜 m) (hY : Y ∈ posCone 𝕜 m) : X + Y ∈ posCone 𝕜 m :=
  (mem_posCone _).mpr (((mem_posCone X).mp hX).add ((mem_posCone Y).mp hY))

/-- The open matrix interval `0 < Y < X`. -/
def coneInterval := {Y | Y ∈ posCone 𝕜 m ∧ X - Y ∈ posCone 𝕜 m}

/-- Both summands in a decomposition of `X` through the interval are positive definite. -/
@[simp] theorem mem_coneInterval {Y : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)} :
    Y ∈ coneInterval X ↔ Y ∈ posCone 𝕜 m ∧ X - Y ∈ posCone 𝕜 m := Iff.rfl

/-- Outside the cone there is no decomposition into two positive definite summands. -/
theorem coneInterval_eq_empty {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hX : X ∉ posCone 𝕜 m) : coneInterval X = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun Y hY ↦ hX ?_
  rw [mem_coneInterval] at hY
  simpa only [sub_add_cancel] using add_mem_posCone hY.2 hY.1

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  (f g : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℂ)

/-- The Laplace integral `∫_Ω exp (-tr (Z X)) f X dX` at any complex matrix `Z`, over the
positive definite cone with respect to `coordVolume`. -/
def laplace (Z : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  ∫ X in posCone 𝕜 m,
    exp (-(Z * (X : Matrix (Fin m) (Fin m) 𝕜).toComplex).trace) * f X ∂coordVolume 𝕜 m

/-- The defining integral for the cone Laplace transform. -/
theorem laplace_def (Z : Matrix (Fin m) (Fin m) ℂ) :
    laplace f Z = ∫ X in posCone 𝕜 m,
      exp (-(Z * (X : Matrix (Fin m) (Fin m) 𝕜).toComplex).trace) * f X ∂coordVolume 𝕜 m := (rfl)

/-- Absolute convergence of the Laplace integral at the self-adjoint matrix `S` means that
`exp (-Re tr (S X)) f X` is integrable over the cone for `coordVolume`. -/
def Damped (f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℂ)
    (S : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : Prop :=
  IntegrableOn (fun X ↦ (Real.exp (-inner ℝ X S) : ℂ) * f X) (posCone 𝕜 m) (coordVolume 𝕜 m)

/-- Unfold `Damped` to its defining integrability condition for the Frobenius pairing. -/
theorem damped_iff : Damped f S ↔
    IntegrableOn (fun X ↦ (Real.exp (-inner ℝ X S) : ℂ) * f X) (posCone 𝕜 m)
      (coordVolume 𝕜 m) := Iff.rfl

/-- Convolution on the cone, integrating over the open matrix interval. -/
def coneConv (f g : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℂ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : ℂ :=
  ∫ Y in coneInterval X, f (X - Y) * g Y ∂coordVolume 𝕜 m

/-- The defining integral for cone convolution. -/
theorem coneConv_apply :
    coneConv f g X = ∫ Y in coneInterval X, f (X - Y) * g Y ∂coordVolume 𝕜 m := (rfl)

/-- The cone convolution vanishes outside the positive definite cone. -/
theorem coneConv_eq_zero {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hX : X ∉ posCone 𝕜 m) : coneConv f g X = 0 := by
  rw [coneConv_apply, coneInterval_eq_empty hX, setIntegral_empty]

/-- Absolute convergence at a tube point depends only on the real part `S`. -/
theorem integrableOn_tubePoint_iff :
    IntegrableOn (fun X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦
      exp (-(tubePoint S T * (X : Matrix (Fin m) (Fin m) 𝕜).toComplex).trace) * f X)
      (posCone 𝕜 m) (coordVolume 𝕜 m) ↔ Damped f S := by
  simpa only [trace_tubePoint_mul_toComplex, damped_iff, IntegrableOn, Circle.smul_def,
    Real.probChar_apply, smul_eq_mul, innerₗ_apply_apply, ofReal_exp, ofReal_neg,
    neg_add_rev, neg_mul, exp_add, mul_assoc] using!
    VectorFourier.fourierIntegral_convergent_iff (L := innerₗ _)
      (μ := (coordVolume 𝕜 m).restrict (posCone 𝕜 m))
      (f := fun X ↦ (Real.exp (-inner ℝ X S) : ℂ) * f X) Real.continuous_probChar continuous_inner T

variable {f g S}

/-- **The convolution theorem for Laplace integrals on the positive definite cone.** Let `S` be
self-adjoint and let the Laplace integrals of `f` and `g` converge absolutely at `S`, that is, let
`exp (-Re tr (S X)) f X` and `exp (-Re tr (S X)) g X` be integrable over the cone `Ω` for the
coordinate measure. Then the cone convolution integral `∫_{0 < Y < X} f (X - Y) g Y dY`
converges absolutely for almost every `X ∈ Ω`, the Laplace integral of the cone convolution
`f * g` converges absolutely at `S`, and for every self-adjoint `T` the Laplace integral of
`f * g` at `S + i T` is the product of those of `f` and `g`, where the Laplace integral of `h` at
`S + i T` is `∫_Ω exp (-(Re tr (S X) + i Re tr (T X))) h X dX` (Gupta–Nagar, (1.4.4)). -/
theorem laplace_coneConv (hf : Damped f S) (hg : Damped g S)
    (T : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    (∀ᵐ X ∂(coordVolume 𝕜 m).restrict (posCone 𝕜 m),
      IntegrableOn (fun Y ↦ f (X - Y) * g Y) (coneInterval X) (coordVolume 𝕜 m)) ∧
    Damped (coneConv f g) S ∧
    laplace (coneConv f g) (tubePoint S T) =
      laplace f (tubePoint S T) * laplace g (tubePoint S T) := by
  have hm : MeasurableSet (posCone 𝕜 m) :=
    measurableSet_posCone
  have hsum : posCone 𝕜 m + posCone 𝕜 m ⊆ posCone 𝕜 m := by
    rintro _ ⟨X, hX, Y, hY, rfl⟩
    exact add_mem_posCone hX hY
  let w := fun X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦
    exp (-(tubePoint S T * (X : Matrix (Fin m) (Fin m) 𝕜).toComplex).trace)
  have hw : ∀ X Y, w (X + Y) = w X * w Y := by
    intro X Y
    simp only [w, Submodule.coe_add, Matrix.toComplex_add, Matrix.mul_add, Matrix.trace_add,
      neg_add, exp_add]
  have hf' := (integrableOn_tubePoint_iff S T f).mpr hf
  have hg' := (integrableOn_tubePoint_iff S T g).mpr hg
  refine ⟨ae_restrict_of_ae ?_, (integrableOn_tubePoint_iff S T _).mp ?_, ?_⟩
  · exact ae_integrableOn_sub_mul_of_integrableOn_mul hw (fun _ ↦ exp_ne_zero _) hf' hg'
  · exact (integrable_mul_setIntegral_sub_mul hm hm hw hf' hg').integrableOn
  · exact integral_mul_setIntegral_sub_mul hm hm hsum hw hf' hg'

end TauCeti.SelfAdjointMatrix
