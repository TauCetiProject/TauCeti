/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
open scoped ComplexOrder Convolution TauCeti.SelfAdjointMatrix

namespace TauCeti.SelfAdjointMatrix

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {m : ℕ}

/-- **The convolution theorem for Laplace integrals on the positive definite cone.** Let `S` be
self-adjoint and let the Laplace integrals of `f` and `g` converge absolutely at `S`, that is, let
`exp (-Re tr (S X)) f X` and `exp (-Re tr (S X)) g X` be integrable over the cone `Ω` for the
coordinate measure. Then the cone convolution integral `∫_{0 < Y < X} f (X - Y) g Y dY`
converges absolutely for almost every `X ∈ Ω`, the Laplace integral of the cone convolution
`f * g` converges absolutely at `S`, and for every self-adjoint `T` the Laplace integral of
`f * g` at `S + i T` is the product of those of `f` and `g`, where the Laplace integral of `h` at
`S + i T` is `∫_Ω exp (-(Re tr (S X) + i Re tr (T X))) h X dX` (Gupta–Nagar, (1.4.4)). -/
theorem laplace_coneConv {f g : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℂ}
    {S : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hf : IntegrableOn (fun X ↦
        (Real.exp (-RCLike.re ((S : Matrix (Fin m) (Fin m) 𝕜) * X).trace) : ℂ) * f X)
      {X | (X : Matrix (Fin m) (Fin m) 𝕜).PosDef} (coordVolume 𝕜 m))
    (hg : IntegrableOn (fun X ↦
        (Real.exp (-RCLike.re ((S : Matrix (Fin m) (Fin m) 𝕜) * X).trace) : ℂ) * g X)
      {X | (X : Matrix (Fin m) (Fin m) 𝕜).PosDef} (coordVolume 𝕜 m))
    (T : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    (∀ᵐ X ∂(coordVolume 𝕜 m).restrict {X | (X : Matrix (Fin m) (Fin m) 𝕜).PosDef},
        IntegrableOn (fun Y ↦ f (X - Y) * g Y)
          {Y : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) |
            (Y : Matrix (Fin m) (Fin m) 𝕜).PosDef ∧
            ((X - Y : selfAdjoint.submodule ℝ _) : Matrix (Fin m) (Fin m) 𝕜).PosDef}
          (coordVolume 𝕜 m)) ∧
      IntegrableOn (fun X ↦
          (Real.exp (-RCLike.re ((S : Matrix (Fin m) (Fin m) 𝕜) * X).trace) : ℂ) *
            ∫ Y in {Y : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) |
              (Y : Matrix (Fin m) (Fin m) 𝕜).PosDef ∧
              ((X - Y : selfAdjoint.submodule ℝ _) : Matrix (Fin m) (Fin m) 𝕜).PosDef},
                f (X - Y) * g Y ∂coordVolume 𝕜 m)
        {X | (X : Matrix (Fin m) (Fin m) 𝕜).PosDef} (coordVolume 𝕜 m) ∧
      ∫ X in {X | (X : Matrix (Fin m) (Fin m) 𝕜).PosDef},
          exp (-((RCLike.re ((S : Matrix (Fin m) (Fin m) 𝕜) * X).trace : ℂ) +
            (RCLike.re ((T : Matrix (Fin m) (Fin m) 𝕜) * X).trace : ℂ) * I)) *
          (∫ Y in {Y : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) |
            (Y : Matrix (Fin m) (Fin m) 𝕜).PosDef ∧
            ((X - Y : selfAdjoint.submodule ℝ _) : Matrix (Fin m) (Fin m) 𝕜).PosDef},
              f (X - Y) * g Y ∂coordVolume 𝕜 m) ∂coordVolume 𝕜 m =
        (∫ X in {X | (X : Matrix (Fin m) (Fin m) 𝕜).PosDef},
          exp (-((RCLike.re ((S : Matrix (Fin m) (Fin m) 𝕜) * X).trace : ℂ) +
            (RCLike.re ((T : Matrix (Fin m) (Fin m) 𝕜) * X).trace : ℂ) * I)) * f X
          ∂coordVolume 𝕜 m) *
        ∫ X in {X | (X : Matrix (Fin m) (Fin m) 𝕜).PosDef},
          exp (-((RCLike.re ((S : Matrix (Fin m) (Fin m) 𝕜) * X).trace : ℂ) +
            (RCLike.re ((T : Matrix (Fin m) (Fin m) 𝕜) * X).trace : ℂ) * I)) * g X
          ∂coordVolume 𝕜 m := by
  set P := {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) |
    (X : Matrix (Fin m) (Fin m) 𝕜).PosDef}
  set w : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) →
      selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℂ := fun T X ↦
    exp (-((RCLike.re ((S : Matrix (Fin m) (Fin m) 𝕜) * X).trace : ℂ) +
      (RCLike.re ((T : Matrix (Fin m) (Fin m) 𝕜) * X).trace : ℂ) * I))
  have hPm : MeasurableSet P :=
    (Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := Fin m) (𝕜 := 𝕜)).measurableSet
  have hP : ∀ X ∈ P, ∀ Y ∈ P, X + Y ∈ P := fun X hX Y hY ↦ by
    simpa only [P, Set.mem_ofPred_eq, Submodule.coe_add] using hX.add hY
  have hw (T X Y : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
      w T (X + Y) = w T X * w T Y := by
    simp only [w, Submodule.coe_add, Matrix.mul_add, Matrix.trace_add, map_add, ofReal_add,
      ← exp_add]
    congr 1
    ring
  -- `w T X` is `exp (-Re tr (S X))` times a factor of modulus one.
  have hwf (T : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))
      {h : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℂ}
      (hh : IntegrableOn (fun X ↦
        (Real.exp (-RCLike.re ((S : Matrix (Fin m) (Fin m) 𝕜) * X).trace) : ℂ) * h X) P
        (coordVolume 𝕜 m)) :
      IntegrableOn (fun X ↦ w T X * h X) P (coordVolume 𝕜 m) := by
    have hu : Continuous fun X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦
        exp (-((RCLike.re ((T : Matrix (Fin m) (Fin m) 𝕜) * X).trace : ℂ) * I)) := by
      fun_prop
    refine (hh.bdd_mul (c := 1) hu.aestronglyMeasurable (.of_forall fun X ↦ by
      rw [← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I])).congr (.of_forall fun X ↦ ?_)
    simp only [w]
    rw [← mul_assoc, ofReal_exp, ← exp_add, ofReal_neg]
    congr 2
    ring
  refine ⟨ae_restrict_of_ae ?_, ?_, ?_⟩
  · simpa only [P, Set.mem_ofPred_eq] using ae_integrableOn_sub_mul_of_integrableOn_mul
      (hw T) (fun _ ↦ exp_ne_zero _) (hwf T hf) (hwf T hg)
  · refine ((integrable_mul_setIntegral_sub_mul hPm (hw 0) (hwf 0 hf) (hwf 0 hg)).congr
      (.of_forall fun X ↦ ?_)).integrableOn
    -- At `T = 0` the weight is real.
    simp only [w, P, Set.mem_ofPred_eq, ZeroMemClass.coe_zero, zero_mul, Matrix.trace_zero,
      map_zero, ofReal_zero, add_zero, ofReal_exp, ofReal_neg]
  · simpa only [w, P, Set.mem_ofPred_eq] using
      integral_mul_setIntegral_sub_mul hPm hP (hw T) (hwf T hf) (hwf T hg)

end TauCeti.SelfAdjointMatrix
