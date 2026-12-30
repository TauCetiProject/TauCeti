/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.Matrix.LogDet.Tube
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.CoordVolume
import TauCeti.Analysis.Convolution.MultiplicativeWeight
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosDef.Measurable
import TauCeti.MeasureTheory.Measure.Haar.Unimodular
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
open scoped ComplexOrder Convolution Pointwise TauCeti.SelfAdjointMatrix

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

/-- The matrix interval is open as the intersection of two open cones related by reflection. -/
theorem isOpen_coneInterval : IsOpen (coneInterval X) :=
  isOpen_posCone.inter (isOpen_posCone.preimage (continuous_const.sub continuous_id))

/-- The matrix interval is Borel measurable. -/
theorem measurableSet_coneInterval [MeasurableSpace 𝕜] [BorelSpace 𝕜] :
    MeasurableSet (coneInterval X) :=
  (isOpen_coneInterval X).measurableSet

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

/-- Cone convolution is the ordinary convolution of the two zero extensions. -/
theorem coneConv_eq_convolution :
    coneConv f g = (posCone 𝕜 m).indicator g ⋆[(ContinuousLinearMap.mul ℂ ℂ).flip,
      coordVolume 𝕜 m] (posCone 𝕜 m).indicator f := by
  funext X
  have hm : MeasurableSet (posCone 𝕜 m ∩ (fun Y ↦ X - Y) ⁻¹' posCone 𝕜 m) :=
    measurableSet_coneInterval X
  rw [convolution_indicator hm]
  rfl

/-- Cone convolution is commutative, by commutativity of convolution of zero extensions. -/
theorem coneConv_comm : coneConv f g = coneConv g f := by
  have : (coordVolume 𝕜 m).IsNegInvariant :=
    Measure.isNegInvariant_of_isAddRightInvariant _
  rw [coneConv_eq_convolution, coneConv_eq_convolution]
  exact convolution_symm _ (by simp)

/-- Convolving zero with any function gives zero. -/
@[simp] theorem coneConv_zero_left : coneConv 0 g = 0 := by
  funext X
  simp [coneConv_apply]

/-- Convolving any function with zero gives zero. -/
@[simp] theorem coneConv_zero_right : coneConv f 0 = 0 := by
  rw [coneConv_comm, coneConv_zero_left]

/-- A complex constant factors out of the first argument of cone convolution. -/
theorem coneConv_const_mul_left (c : ℂ) :
    coneConv (fun Y ↦ c * f Y) g = fun X ↦ c * coneConv f g X := by
  funext X
  simp only [coneConv_apply, mul_assoc, integral_const_mul]

/-- A complex constant factors out of the second argument of cone convolution. -/
theorem coneConv_const_mul_right (c : ℂ) :
    coneConv f (fun Y ↦ c * g Y) = fun X ↦ c * coneConv f g X := by
  rw [coneConv_comm, coneConv_const_mul_left, coneConv_comm g f]

section

variable {f g X} {f' g' : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℂ}

/-- Cone convolution distributes over a sum on the left when both integrands are integrable. -/
theorem coneConv_add_left
    (hf : IntegrableOn (fun Y ↦ f (X - Y) * g Y) (coneInterval X) (coordVolume 𝕜 m))
    (hf' : IntegrableOn (fun Y ↦ f' (X - Y) * g Y) (coneInterval X) (coordVolume 𝕜 m)) :
    coneConv (f + f') g X = coneConv f g X + coneConv f' g X := by
  simp only [coneConv_apply, Pi.add_apply, add_mul]
  exact integral_add hf hf'

/-- Cone convolution distributes over a sum on the right when both integrands are integrable. -/
theorem coneConv_add_right
    (hg : IntegrableOn (fun Y ↦ f (X - Y) * g Y) (coneInterval X) (coordVolume 𝕜 m))
    (hg' : IntegrableOn (fun Y ↦ f (X - Y) * g' Y) (coneInterval X) (coordVolume 𝕜 m)) :
    coneConv f (g + g') X = coneConv f g X + coneConv f g' X := by
  simp only [coneConv_apply, Pi.add_apply, mul_add]
  exact integral_add hg hg'

/-- Changing either input on a null set in the cone preserves convolution at every point. -/
theorem coneConv_congr (hf : f =ᵐ[(coordVolume 𝕜 m).restrict (posCone 𝕜 m)] f')
    (hg : g =ᵐ[(coordVolume 𝕜 m).restrict (posCone 𝕜 m)] g') :
    coneConv f g = coneConv f' g' := by
  rw [coneConv_eq_convolution, coneConv_eq_convolution]
  exact convolution_congr _ ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_posCone).mp hg)
    ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_posCone).mp hf)

end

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
    (h : f =ᵐ[(coordVolume 𝕜 m).restrict (posCone 𝕜 m)] g) : Damped g S :=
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
theorem laplace_congr (h : f =ᵐ[(coordVolume 𝕜 m).restrict (posCone 𝕜 m)] g) :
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
