/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Torus.LinearAction
public import TauCeti.Analysis.Complex.UpperHalfPlane.MarkedTorus

import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# The integral linear action on normalized complex tori

In the normalized torus of `τ : ℍ`, the ordered periods `(1, τ)` give the basis for the lift and
for its action on first homology.

## Main declarations

* `UpperHalfPlane.torusLinearLift_apply_one` and `UpperHalfPlane.torusLinearLift_apply_coe`
  compute the real lift on the two ordered periods of a normalized torus.
* `UpperHalfPlane.denom_mul_σ_periodChange_torusLinearLift` compares the lifted torus action with
  the period change, scaled by the determinant of the integral matrix.
* `UpperHalfPlane.singularHomologyMap_torusLinearDiffeomorphHom_torusPeriodClass` identifies the
  action on each marked first homology class with the corresponding matrix column.
* `UpperHalfPlane.exists_diffeomorph_complexTorus_singularHomologyMap_eq` realizes every first
  homology automorphism by a pointed smooth diffeomorphism.
-/

public section

noncomputable section

open Matrix TauCeti
open scoped Manifold ContDiff

namespace UpperHalfPlane

/-- The lift sends the first period `1` to the combination given by the first matrix column. -/
@[simp]
theorem torusLinearLift_apply_one (τ : ℍ) (A : GL (Fin 2) ℤ) :
    τ.torusPeriod.torusLinearLift A 1 = (A 0 0 : ℂ) + (A 1 0 : ℂ) * τ := by
  simpa only [coe_torusPeriod, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.real_smul, Complex.ofReal_intCast, mul_one] using
    τ.torusPeriod.torusLinearLift_apply_basis A 0

/-- The lift sends the second period `τ` to the combination given by the second matrix column. -/
@[simp]
theorem torusLinearLift_apply_coe (τ : ℍ) (A : GL (Fin 2) ℤ) :
    τ.torusPeriod.torusLinearLift A (τ : ℂ) = (A 0 1 : ℂ) + (A 1 1 : ℂ) * τ := by
  simpa only [coe_torusPeriod, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.real_smul, Complex.ofReal_intCast, mul_one] using
    τ.torusPeriod.torusLinearLift_apply_basis A 1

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
  let F := (g.denomLinear ρ).comp
    (τ.periodPair.periodChange (g • ρ).periodPair).toLinearEquiv.toLinearMap
  let G := (A.det : ℤ) • (τ.periodPair.periodChange ρ.periodPair).toLinearEquiv.toLinearMap
  let H := F.comp (τ.torusPeriod.torusLinearLift A).toLinearMap
  have hConj : g.val = !![(A 0 0 : ℝ), -(A 0 1 : ℝ); -(A 1 0 : ℝ), (A 1 1 : ℝ)] := by
    simp only [g, ← mul_assoc, Units.val_mul, val_J_mul_mul_val_J, GeneralLinearGroup.map_apply,
      Int.coe_castRingHom]
  have hDenom : denom g ρ = (A 1 1 : ℂ) - (A 1 0 : ℂ) * ρ := by
    simp [denom, hConj, sub_eq_add_neg, add_comm]
  have hNum : num g ρ = (A 0 0 : ℂ) * ρ - (A 0 1 : ℂ) := by
    simp [num, hConj, sub_eq_add_neg]
  have hF₁ : F 1 = denom g ρ := by
    simp only [F, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ContinuousLinearEquiv.coe_toLinearEquiv, periodChange_one,
      GeneralLinearGroup.denomLinear_apply_one]
  have hFτ : F τ = num g ρ := by
    simp only [F, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ContinuousLinearEquiv.coe_toLinearEquiv, periodChange_coe,
      GeneralLinearGroup.denomLinear_apply_smul]
  have mapColumn (m n : ℤ) :
      F ((m : ℂ) + (n : ℂ) * τ) = (m : ℂ) * denom g ρ + (n : ℂ) * num g ρ := by
    have h := F.map_add ((m : ℝ) • (1 : ℂ)) ((n : ℝ) • (τ : ℂ))
    rw [map_smul, map_smul] at h
    simpa only [Complex.real_smul, Complex.ofReal_intCast, mul_one, hF₁, hFτ] using h
  have hHG : H = G := by
    refine τ.periodPair.basis.ext ?_
    simp only [Fin.forall_fin_two, H, G, PeriodPair.basis_zero, PeriodPair.basis_one,
      periodPair_ω₁, periodPair_ω₂, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
      torusLinearLift_apply_coe, torusLinearLift_apply_one, mapColumn, hDenom, hNum,
      periodChange_one, periodChange_coe]
    constructor <;>
      simp only [zsmul_eq_mul, GeneralLinearGroup.val_det_apply, Matrix.det_fin_two,
        Int.cast_sub, Int.cast_mul] <;> ring
  simpa only [H, F, G, LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv, GeneralLinearGroup.denomLinear_apply] using
    LinearMap.congr_fun hHG z

/-- On each marked first homology class, the action is given by the corresponding matrix
column, with the periods ordered as `(1, τ)`. -/
@[simp]
theorem singularHomologyMap_torusLinearDiffeomorphHom_torusPeriodClass (τ : ℍ)
    (A : GL (Fin 2) ℤ) (i : Fin 2) :
    ContinuousMap.singularHomologyMap ℤ 1
        (τ.torusPeriod.torusLinearDiffeomorphHom A).val.toHomeomorph.toContinuousMap
        (τ.torusPeriodClass i) =
      ∑ j, A j i • τ.torusPeriodClass j := by
  simpa only [← τ.orbitRelQuotientFirstHomologyEquiv_symm_torusPeriod] using
    τ.torusPeriod.singularHomologyMap_torusLinearDiffeomorphHom_basis A i

/-- Every integral first homology automorphism of the normalized torus is induced by a real
smooth diffeomorphism fixing zero. -/
theorem exists_diffeomorph_complexTorus_singularHomologyMap_eq (τ : ℍ)
    (e : ((singularChains ℤ).obj (TopCat.of τ.ComplexTorus)).homology 1 ≃ₗ[ℤ]
      ((singularChains ℤ).obj (TopCat.of τ.ComplexTorus)).homology 1) :
    ∃ f : Diffeomorph.fixingSubgroup (I := 𝓘(ℝ, ℂ)) (n := ∞) ({0} : Set τ.ComplexTorus),
      ContinuousMap.singularHomologyMap ℤ 1 f.val.toHomeomorph.toContinuousMap =
        e.toLinearMap := by
  obtain ⟨A, hA⟩ := τ.torusPeriod.exists_torusLinearDiffeomorphHom_singularHomologyMap_eq e
  exact ⟨τ.torusPeriod.torusLinearDiffeomorphHom A, hA⟩

end UpperHalfPlane
