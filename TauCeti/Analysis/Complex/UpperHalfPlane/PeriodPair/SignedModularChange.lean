/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Torus.LinearAction

import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints

/-!
# Signed Möbius compatibility of normalized period changes

The real-linear map `z ↦ denom g τ * σ g z` takes the periods `1, g • τ` to `denom g τ, num g τ`.
Their coefficients in the periods `1, τ` depend only on `g`, so the map intertwines the changes
of normalized periods. The underlying `PeriodPair.basis` orders them as `(τ, 1)`.

For an integral marking matrix `A`, conjugation by `J` accounts for the signs of the off-diagonal
entries. Following the torus lift by the period change to `g • ρ` and the signed denominator map
gives `det A` times the period change to `ρ`, including the minus sign for a reflection.

## Main declarations

* `UpperHalfPlane.periodChange_denom_mul_σ` gives the compatibility for every real invertible
  matrix.
* `UpperHalfPlane.denom_mul_σ_periodChange_torusLinearLift` gives the signed integral comparison.

## References

The basis argument extends the determinant-one theorem `modular_periodChange` in
[GenusOneModularMarking] by the Lean Low-Dimensional Topology contributors
([Apache 2.0 license][reference-license]).

[GenusOneModularMarking]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/GenusOneModularMarking.lean#L156-L194
[reference-license]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE
-/

public section

noncomputable section

open Matrix

namespace UpperHalfPlane

private def denomLinear (g : GL (Fin 2) ℝ) (τ : ℍ) : ℂ →ₗ[ℝ] ℂ :=
  (LinearMap.mulLeft ℝ (denom g τ)).comp (σ g).toLinearEquiv.toLinearMap

private theorem denomLinear_one (g : GL (Fin 2) ℝ) (τ : ℍ) : denomLinear g τ 1 = denom g τ := by
  simp [denomLinear]

private theorem denomLinear_apply_smul (g : GL (Fin 2) ℝ) (τ : ℍ) :
    denomLinear g τ ↑(g • τ) = num g τ := by
  change denom g τ * σ g ↑(g • τ) = num g τ
  rw [mul_comm]
  exact (gl_smul_eq_iff_num_eq.mp rfl).symm

private theorem map_real_mul_add (f : ℂ →ₗ[ℝ] ℂ) (a b : ℝ) (w : ℂ) :
    f ((a : ℂ) * w + b) = (a : ℂ) * f w + (b : ℂ) * f 1 := by
  have h := f.map_add (a • w) (b • (1 : ℂ))
  rw [map_smul, map_smul] at h
  simpa only [Complex.real_smul, mul_one] using h

/-- The signed Möbius denominator maps intertwine the real-linear changes of normalized
periods at `τ, ρ` and at `g • τ, g • ρ`. -/
theorem periodChange_denom_mul_σ (g : GL (Fin 2) ℝ) (τ ρ : ℍ) (z : ℂ) :
    τ.periodPair.periodChange ρ.periodPair (denom g τ * σ g z) =
      denom g ρ * σ g ((g • τ).periodPair.periodChange (g • ρ).periodPair z) := by
  let F := (τ.periodPair.periodChange ρ.periodPair).toLinearEquiv.toLinearMap.comp (denomLinear g τ)
  let G := (denomLinear g ρ).comp
    ((g • τ).periodPair.periodChange (g • ρ).periodPair).toLinearEquiv.toLinearMap
  have transport (a b : ℝ) :
      τ.periodPair.periodChange ρ.periodPair ((a : ℂ) * τ + b) = (a : ℂ) * ρ + b := by
    simpa only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
      periodChange_one, periodChange_coe, mul_one] using
      map_real_mul_add (τ.periodPair.periodChange ρ.periodPair).toLinearEquiv.toLinearMap a b τ
  change F z = G z
  refine LinearMap.congr_fun ((g • τ).periodPair.basis.ext ?_) z
  simp only [Fin.forall_fin_two, F, G, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv, PeriodPair.periodChange_basis]
  constructor
  · simpa only [PeriodPair.basis_zero, periodPair_ω₁, denomLinear_apply_smul, num] using
      transport (g 0 0) (g 0 1)
  · simpa only [PeriodPair.basis_one, periodPair_ω₂, denomLinear_one, denom] using
      transport (g 1 0) (g 1 1)

/-- For the integral torus action in the ordered periods `(1, τ)`, compose its linear lift
with the period change to `g • ρ` and then with the signed denominator map at `ρ`. For
`g = J * (Aℝ * J)` with `Aℝ` the real image of `A`, the result is the period change
from `τ` to `ρ` scaled by `det A`. -/
theorem denom_mul_σ_periodChange_torusLinearLift (τ ρ : ℍ) (A : GL (Fin 2) ℤ) (z : ℂ) :
    let g := J * (GeneralLinearGroup.map (Int.castRingHom ℝ) A * J)
    denom g ρ * σ g (τ.periodPair.periodChange (g • ρ).periodPair
      (τ.torusPeriod.torusLinearLift A z)) =
      (A.det : ℤ) • τ.periodPair.periodChange ρ.periodPair z := by
  let g := J * (GeneralLinearGroup.map (Int.castRingHom ℝ) A * J)
  let F := (denomLinear g ρ).comp
    (τ.periodPair.periodChange (g • ρ).periodPair).toLinearEquiv.toLinearMap
  let G := (A.det : ℤ) • (τ.periodPair.periodChange ρ.periodPair).toLinearEquiv.toLinearMap
  let H := F.comp (τ.torusPeriod.torusLinearLift A).toLinearMap
  have hDenom : denom g ρ = (A 1 1 : ℂ) - (A 1 0 : ℂ) * ρ := by
    simp only [g, denom_J_mul]
    simp [denom, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg, add_comm]
  have hNum : num g ρ = (A 0 0 : ℂ) * ρ - (A 0 1 : ℂ) := by
    simp [g, num, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
  have hF₁ : F 1 = denom g ρ := by
    simp only [F, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ContinuousLinearEquiv.coe_toLinearEquiv, periodChange_one, denomLinear_one]
  have hFτ : F τ = num g ρ := by
    simp only [F, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ContinuousLinearEquiv.coe_toLinearEquiv, periodChange_coe, denomLinear_apply_smul]
  have mapColumn (m n : ℤ) :
      F ((m : ℂ) + (n : ℂ) * τ) = (m : ℂ) * denom g ρ + (n : ℂ) * num g ρ := by
    simpa only [Complex.ofReal_intCast, hF₁, hFτ, add_comm] using
      map_real_mul_add F n m (τ : ℂ)
  change H z = G z
  refine LinearMap.congr_fun (τ.periodPair.basis.ext ?_) z
  simp only [Fin.forall_fin_two, H, G, PeriodPair.basis_zero, PeriodPair.basis_one,
    periodPair_ω₁, periodPair_ω₂, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv, torusLinearLift_apply_coe,
    torusLinearLift_apply_one, mapColumn, hDenom, hNum, periodChange_one, periodChange_coe]
  constructor <;>
    simp only [zsmul_eq_mul, GeneralLinearGroup.val_det_apply, Matrix.det_fin_two,
      Int.cast_sub, Int.cast_mul] <;> ring

end UpperHalfPlane
