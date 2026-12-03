/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct
public import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Law
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The Biot–Savart law in three dimensions

In three dimensions the vorticity tensor `Ω = ∇u - (∇u)†` of a velocity field is the cross
product with the vorticity vector, `Ω h = ω × h` with `ω = curl u`
(`TauCeti.sub_adjoint_apply_eq_euclideanCrossProduct`). The Biot–Savart law of every dimension
then becomes the classical formula

`u x = (4π)⁻¹ ∫ ω y × (x - y) / ‖x - y‖³ dy` for almost every `x`,

for a solenoidal field `u ∈ Lᵖ`, `1 ≤ p < ∞`, with a weak derivative and an integrable vorticity
(`TauCeti.HasWeakFDerivOn.ae_eq_integral_euclideanCrossProduct`).

## References

* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University
  Press (2002), Proposition 2.16.
-/

public section

open ContinuousLinearMap MeasureTheory Metric Module TopologicalSpace WithLp
open scoped Convolution ENNReal InnerProductSpace

namespace TauCeti

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- In three dimensions the divergence kernel is `x / (4π ‖x‖³)`. -/
theorem divergenceKernel_euclideanSpace_three (x : ℝ³) :
    divergenceKernel volume x = (4 * Real.pi * ‖x‖ ^ 3)⁻¹ • x := by
  have hball : volume.real (ball (0 : ℝ³) 1) = Real.pi * 4 / 3 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  rw [divergenceKernel_apply, hball, finrank_euclideanSpace_fin, smul_smul,
    Real.rpow_neg (norm_nonneg x), Real.rpow_natCast, ← mul_inv]
  congr 2
  push_cast
  ring

/-- **The Biot–Savart law in three dimensions.** Let `u ∈ Lᵖ`, `1 ≤ p < ∞`, be a solenoidal
field on `ℝ³` with weak derivative `U`, and let `ω` be an integrable vorticity vector of `u`,
that is, `(U - U†) v = ω × v` for every `v`, almost everywhere. Then
`u x = (4π)⁻¹ ∫ ω y × (x - y) / ‖x - y‖³ dy` for almost every `x`. By
`TauCeti.sub_adjoint_apply_eq_euclideanCrossProduct`, the hypothesis on `ω` says that
`ω = curl u`. -/
theorem HasWeakFDerivOn.ae_eq_integral_euclideanCrossProduct {u ω : ℝ³ → ℝ³}
    {U : ℝ³ → ℝ³ →L[ℝ] ℝ³} (hU : HasWeakFDerivOn volume ⊤ u U)
    (hu : IsSolenoidalOn volume ⊤ u) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hup : MemLp u p)
    (hω : Integrable ω)
    (hUω : ∀ᵐ x, ∀ v, (U x - ContinuousLinearMap.adjoint (U x)) v =
      euclideanCrossProduct (ω x) v) :
    u =ᵐ[volume] fun x ↦ (4 * Real.pi)⁻¹ •
      ∫ y, (‖x - y‖ ^ 3)⁻¹ • euclideanCrossProduct (ω y) (x - y) := by
  -- The cross product as a continuous linear map into the operators.
  let T : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³ := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ euclideanCrossProduct)
  have hT (w v : ℝ³) : T w v = euclideanCrossProduct w v := by
    simp only [T, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
  have hae : (fun x ↦ T (ω x)) =ᵐ[volume] fun x ↦ U x - ContinuousLinearMap.adjoint (U x) := by
    filter_upwards [hUω] with x hx
    ext1 v
    rw [hx v, hT]
  have h := hU.ae_eq_convolution_divergenceKernel hu hp hp' hup ((T.integrable_comp hω).congr hae)
  refine h.trans (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [convolution_def, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [hUω] with y hy
  rw [ContinuousLinearMap.id_apply, hy, divergenceKernel_euclideanSpace_three, map_smul,
    smul_smul, mul_inv]

end TauCeti
