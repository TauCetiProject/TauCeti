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

/-!
# The convolution theorem for Laplace integrals on the positive definite cone

Let `𝕜` be `ℝ` or `ℂ`, let `Ω` be the open cone of positive definite matrices in the real space of
self-adjoint `m × m` matrices over `𝕜`, and let `dX` be the coordinate measure
`TauCeti.SelfAdjointMatrix.coordVolume`. The cone convolution of `f` and `g` is
`(f * g)(X) = ∫_{0 < Y < X} f (X - Y) g Y dY`, where `0 < Y < X` means that `Y` and `X - Y` are
positive definite. For self-adjoint `S` and `T`, the Laplace integral of `f` at `S + i T` is
`∫_Ω exp (-(Re tr (S X) + i Re tr (T X))) f X dX`; since `tr (S X)` and `tr (T X)` are real, the
weight is `exp (-tr ((S + i T) X))`.

`TauCeti.SelfAdjointMatrix.laplace_coneConv` is the convolution theorem: if the Laplace integrals
of `f` and `g` converge absolutely at `S`, then the cone convolution integral converges
absolutely for almost every `X` in the cone, the Laplace integral of `f * g` converges absolutely
at `S`, and the Laplace integral of `f * g` at `S + i T` is the product of those of `f` and `g`,
for every self-adjoint `T`. No positivity of `S` is needed. The cone convolution is the additive
convolution of the extensions of `f` and `g` by zero, and it vanishes off `Ω` since
`Ω + Ω ⊆ Ω`; the theorem is an instance of `MeasureTheory.integral_mul_setIntegral_sub_mul` for
the multiplicative weight above.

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
theorem mem_posCone : X ∈ posCone 𝕜 m ↔ (X : Matrix (Fin m) (Fin m) 𝕜).PosDef := Iff.rfl

/-- The open matrix interval `0 < Y < X`. -/
def coneInterval := {Y | Y ∈ posCone 𝕜 m ∧ X - Y ∈ posCone 𝕜 m}

/-- Both summands in a decomposition of `X` through the interval are positive definite. -/
theorem mem_coneInterval {Y : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)} :
    Y ∈ coneInterval X ↔ Y ∈ posCone 𝕜 m ∧ X - Y ∈ posCone 𝕜 m := Iff.rfl

/-- The trace pairing at a tube point splits into two real Frobenius pairings. -/
theorem trace_tubePoint_mul_toComplex :
    (tubePoint S T * (X : Matrix (Fin m) (Fin m) 𝕜).toComplex).trace =
      (inner ℝ X S : ℂ) + (inner ℝ X T : ℂ) * I := by
  have h (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
      ((A : Matrix (Fin m) (Fin m) 𝕜).toComplex *
        (X : Matrix (Fin m) (Fin m) 𝕜).toComplex).trace = (inner ℝ X A : ℂ) := by
    have him : RCLike.im ((A : Matrix (Fin m) (Fin m) 𝕜) * X).trace = 0 := by
      rw [RCLike.im_eq_zero_iff_isSelfAdjoint, IsSelfAdjoint, ← Matrix.trace_conjTranspose,
        Matrix.conjTranspose_mul, X.property.isHermitian.eq, A.property.isHermitian.eq,
        Matrix.trace_mul_comm]
    rw [← Matrix.toComplex_mul, Matrix.toComplex_def, ← AddMonoidHom.map_trace,
      toComplexStarAlgHom_apply, him, ofReal_zero, zero_mul, add_zero]
    exact congrArg Complex.ofReal (selfAdjoint.inner_eq_rclike_re_trace_mul X A).symm
  rw [tubePoint_def, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
    h, h, smul_eq_mul, mul_comm I]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  (f g : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℂ)

/-- The Laplace integral on the positive definite cone for the coordinate measure. -/
def laplace (Z : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  ∫ X in posCone 𝕜 m,
    exp (-(Z * (X : Matrix (Fin m) (Fin m) 𝕜).toComplex).trace) * f X ∂coordVolume 𝕜 m

/-- The defining integral for the cone Laplace transform. -/
theorem laplace_def (Z : Matrix (Fin m) (Fin m) ℂ) :
    laplace f Z = ∫ X in posCone 𝕜 m,
      exp (-(Z * (X : Matrix (Fin m) (Fin m) 𝕜).toComplex).trace) * f X ∂coordVolume 𝕜 m := (rfl)

/-- Absolute convergence of the Laplace integral at a real point. -/
def Damped (f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℂ)
    (S : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : Prop :=
  IntegrableOn (fun X ↦ (Real.exp (-inner ℝ X S) : ℂ) * f X) (posCone 𝕜 m) (coordVolume 𝕜 m)

/-- Real exponential damping written using the Frobenius pairing. -/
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

/-- Absolute convergence at a tube point depends only on the real part `S`. -/
theorem integrableOn_tubePoint_iff :
    IntegrableOn (fun X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦
      exp (-(tubePoint S T * (X : Matrix (Fin m) (Fin m) 𝕜).toComplex).trace) * f X)
      (posCone 𝕜 m) (coordVolume 𝕜 m) ↔ Damped f S := by
  simp_rw [trace_tubePoint_mul_toComplex, damped_iff, ofReal_exp, ofReal_neg]
  have phase (U : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))
      {h : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℂ}
      (hh : IntegrableOn h (posCone 𝕜 m) (coordVolume 𝕜 m)) :
      IntegrableOn (fun X ↦ exp ((inner ℝ X U : ℂ) * I) * h X) (posCone 𝕜 m)
        (coordVolume 𝕜 m) :=
    hh.bdd_mul (c := 1) (by fun_prop) (.of_forall fun _ ↦ (norm_exp_ofReal_mul_I _).le)
  constructor
  · intro h
    refine (phase T h).congr (.of_forall fun X ↦ ?_)
    simp only [← mul_assoc, ← exp_add, neg_add_rev, add_neg_cancel_left]
  · intro h
    refine (phase (-T) h).congr (.of_forall fun X ↦ ?_)
    simp only [← mul_assoc, ← exp_add, inner_neg_right, ofReal_neg, neg_mul, neg_add_rev]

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
    (Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := Fin m) (𝕜 := 𝕜)).measurableSet
  have hsum : posCone 𝕜 m + posCone 𝕜 m ⊆ posCone 𝕜 m := by
    rintro _ ⟨X, hX, Y, hY, rfl⟩
    exact (mem_posCone _).mpr (((mem_posCone X).mp hX).add ((mem_posCone Y).mp hY))
  let w := fun X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦
    exp (-(tubePoint S T * (X : Matrix (Fin m) (Fin m) 𝕜).toComplex).trace)
  have hw : ∀ X Y, w (X + Y) = w X * w Y := by
    intro X Y
    simp only [w, trace_tubePoint_mul_toComplex, inner_add_left, ofReal_add, ← exp_add]
    congr 1
    ring
  have hf' := (integrableOn_tubePoint_iff S T f).mpr hf
  have hg' := (integrableOn_tubePoint_iff S T g).mpr hg
  refine ⟨ae_restrict_of_ae ?_, (integrableOn_tubePoint_iff S T _).mp ?_, ?_⟩
  · exact ae_integrableOn_sub_mul_of_integrableOn_mul hw (fun _ ↦ exp_ne_zero _) hf' hg'
  · exact (integrable_mul_setIntegral_sub_mul hm hm hw hf' hg').integrableOn
  · exact integral_mul_setIntegral_sub_mul hm hm hsum hw hf' hg'

end TauCeti.SelfAdjointMatrix
