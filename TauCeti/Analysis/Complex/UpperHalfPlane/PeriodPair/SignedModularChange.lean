/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Change

import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# Signed Möbius compatibility of normalized period changes

The signed denominator map `Matrix.GeneralLinearGroup.denomLinear` takes the periods `(g • τ, 1)` to
`(num g τ, denom g τ)`. Their coefficients in the basis `(τ, 1)` depend only on `g`, so the map
intertwines the real-linear changes of normalized periods.

## Main declaration

* `Matrix.GeneralLinearGroup.periodChange_denom_mul_σ` gives the compatibility for every real
  invertible matrix.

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

namespace Matrix.GeneralLinearGroup

open UpperHalfPlane

/-- The signed Möbius denominator maps intertwine the real-linear changes of normalized
periods at `τ, ρ` and at `g • τ, g • ρ`. -/
theorem periodChange_denom_mul_σ (g : GL (Fin 2) ℝ) (τ ρ : ℍ) (z : ℂ) :
    τ.periodPair.periodChange ρ.periodPair (denom g τ * σ g z) =
      denom g ρ * σ g ((g • τ).periodPair.periodChange (g • ρ).periodPair z) := by
  let P := (τ.periodPair.periodChange ρ.periodPair).toLinearEquiv.toLinearMap
  let F := P.comp (g.denomLinear τ)
  let G := (g.denomLinear ρ).comp
    ((g • τ).periodPair.periodChange (g • ρ).periodPair).toLinearEquiv.toLinearMap
  have transport (a b : ℝ) :
      τ.periodPair.periodChange ρ.periodPair ((a : ℂ) * τ + b) = (a : ℂ) * ρ + b := by
    have h := P.map_add (a • (τ : ℂ)) (b • (1 : ℂ))
    rw [map_smul, map_smul] at h
    simpa only [P, LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
      periodChange_one, periodChange_coe, Complex.real_smul, mul_one] using h
  have hFG : F = G := by
    refine (g • τ).periodPair.basis.ext ?_
    simp only [Fin.forall_fin_two, F, P, G, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ContinuousLinearEquiv.coe_toLinearEquiv, PeriodPair.periodChange_basis]
    constructor
    · simpa only [PeriodPair.basis_zero, periodPair_ω₁, denomLinear_apply_smul, num] using
        transport (g 0 0) (g 0 1)
    · simpa only [PeriodPair.basis_one, periodPair_ω₂, denomLinear_apply_one, denom] using
        transport (g 1 0) (g 1 1)
  simpa only [F, P, G, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv, denomLinear_apply] using LinearMap.congr_fun hFG z

end Matrix.GeneralLinearGroup
