/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.ConeConvolution
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Laplace.Basic
import TauCeti.Analysis.Convolution.MultiplicativeWeight

/-!
# The convolution theorem for Laplace integrals on the positive definite cone

Let `𝕜` be `ℝ` or `ℂ`, let `Ω` be the open cone of positive definite matrices in the real space of
self-adjoint `m × m` matrices over `𝕜`, and let `dX` be the coordinate measure
`TauCeti.SelfAdjointMatrix.coordVolume`. The following declarations are in
`TauCeti.SelfAdjointMatrix`.

* `laplace_coneConv` proves that if both Laplace integrals converge absolutely at `S`, then
  the convolution integral converges absolutely almost everywhere in `Ω`, its Laplace integral
  converges absolutely at `S`, and its transform at `S + i T` is the product of the transforms.
  No positivity of `S` is needed.

## References

* Bastiaan J Braams, [lean-DLMF](https://github.com/bjbraams/lean-DLMF),
  `DLMF/MatrixArgument/GammaBeta/LaplaceTransform.lean`,
  `matrixLaplaceTransform_matrixConvolution` (DLMF 35.2.3). This earlier real-symmetric
  formalization also weights the zero extensions. It assumes an exponential bound with
  `Re Z > X₀`. Here we assume integrability after damping at `S` for real or complex matrices.

* A. K. Gupta and D. K. Nagar, *Matrix Variate Distributions*, Chapman & Hall/CRC, 1999, (1.4.4),
  p. 18.
* C. S. Herz, *Bessel functions of matrix argument*, Ann. of Math. 61 (1955), 474–523, p. 480.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped Pointwise TauCeti.SelfAdjointMatrix

namespace TauCeti.SelfAdjointMatrix

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
  {S : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  {f g : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℂ}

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
    (∀ᵐ X ∂(coordVolume 𝕜 m).restrict (posCone 𝕜 (Fin m)),
      IntegrableOn (fun Y ↦ f (X - Y) * g Y) (coneInterval X) (coordVolume 𝕜 m)) ∧
    Damped (coneConv f g) S ∧
    laplace (coneConv f g) (tubePoint S T) =
      laplace f (tubePoint S T) * laplace g (tubePoint S T) := by
  have hm : MeasurableSet (posCone 𝕜 (Fin m)) :=
    isOpen_posCone.measurableSet
  have hsum : posCone 𝕜 (Fin m) + posCone 𝕜 (Fin m) ⊆ posCone 𝕜 (Fin m) := by
    rintro _ ⟨X, hX, Y, hY, rfl⟩
    exact add_mem_posCone hX hY
  let w : AddChar (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) ℂ := {
    toFun X := exp (-(tubePoint S T * (X : Matrix (Fin m) (Fin m) 𝕜).toComplex).trace)
    map_zero_eq_one' := by simp [Matrix.toComplex_zero]
    map_add_eq_mul' X Y := by
      simp only [Submodule.coe_add, Matrix.toComplex_add, Matrix.mul_add, Matrix.trace_add,
        neg_add, exp_add] }
  have hf' : IntegrableOn (fun X ↦ w X • f X) (posCone 𝕜 (Fin m)) (coordVolume 𝕜 m) := by
    simpa only [w, AddChar.coe_mk, smul_eq_mul] using (integrableOn_tubePoint_iff S T f).mpr hf
  have hg' : IntegrableOn (fun X ↦ w X • g X) (posCone 𝕜 (Fin m)) (coordVolume 𝕜 m) := by
    simpa only [w, AddChar.coe_mk, smul_eq_mul] using (integrableOn_tubePoint_iff S T g).mpr hg
  -- The general convolution takes the factor evaluated at Y first.
  let L := (ContinuousLinearMap.mul ℂ ℂ).flip
  refine ⟨ae_restrict_of_ae ?_, (integrableOn_tubePoint_iff S T _).mp ?_, ?_⟩
  · simpa only [coneInterval_eq_inter, L, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply'] using
      ae_integrableOn_bilinear_sub_of_integrableOn_smul L w hg' hf'
  · simpa only [coneConv_apply, coneInterval_eq_inter, L, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', w, AddChar.coe_mk, smul_eq_mul] using
      (integrable_smul_setIntegral_bilinear_sub L hm w hg' hf').integrableOn
        (s := posCone 𝕜 (Fin m))
  · simpa only [laplace_def, coneConv_apply, coneInterval_eq_inter, L,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
      w, AddChar.coe_mk, smul_eq_mul] using
      setIntegral_smul_setIntegral_bilinear_sub L hm hsum w hg' hf'

end TauCeti.SelfAdjointMatrix
