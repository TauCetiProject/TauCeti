/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import TauCeti.NumberTheory.ModularForms.GlobalWronskianValence.Divisor

/-!
# Controls for the actual modular Wronskian divisor

The rank-zero convention and the classical rank-one forms exercise the genuine determinant and
cusp-germ definitions.  In rank one the determinant is the original function, so the native
level-one valence formula gives interior masses `1/3` for `E₄` and `1/2` for `E₆`.  The weak form
`Δ⁻¹` checks negative weight and a genuine cusp pole.

The component-growth premise is uniform over all real parts at `atImInfty`, not merely on a
fundamental strip. For covariant linearly independent families this restricts the result to families
with semisimple translation and unit-circle eigenvalues; arbitrary logarithmic and nonunitary
translation families are not claimed. -/

public noncomputable section

open Asymptotics Filter Matrix UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups Modular ModularForm

namespace TauCeti.GlobalWronskianValence

example (k : ℤ) (F : Fin 0 → ℍ → ℂ) :
    modularWronskian k F = 1 ∧ totalWeight 0 k = 0 := by
  exact ⟨modularWronskian_fin_zero k F, by simp [totalWeight]⟩

/-- Under the explicit totalized-order convention, the empty determinant has zero cusp mass. -/
theorem rankZero_cuspMass (k : ℤ) (F : Fin 0 → ℍ → ℂ) :
    wronskianCuspMass k F = 0 := by
  rw [wronskianCuspMass_eq]
  rw [wronskianCuspOrder_eq]
  rw [modularWronskian_fin_zero]
  simp [meromorphicOrderAt_const]


example :
    modularWronskian 4 (fun _ : Fin 1 => (ModularForm.E₄ : ℍ → ℂ)) = ModularForm.E₄ := by
  simp


example :
    modularWronskian 6 (fun _ : Fin 1 => (ModularForm.E₆ : ℍ → ℂ)) = ModularForm.E₆ := by
  simp

private theorem qExpansionOrderAtCusp_E₄ :
    qExpansionOrderAtCusp 1 (ModularForm.E₄ : ℍ → ℂ) = 0 := by
  apply qExpansionOrderAtCusp_eq_zero_of_cuspFunction_ne_zero
  have h0 : cuspFunction 1 (ModularForm.E₄ : ℍ → ℂ) 0 = 1 := by
    simpa [UpperHalfPlane.qExpansion_coeff] using
      (EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by norm_num) (by norm_num))
  rw [h0]
  exact one_ne_zero

private theorem qExpansionOrderAtCusp_E₆ :
    qExpansionOrderAtCusp 1 (ModularForm.E₆ : ℍ → ℂ) = 0 := by
  apply qExpansionOrderAtCusp_eq_zero_of_cuspFunction_ne_zero
  have h0 : cuspFunction 1 (ModularForm.E₆ : ℍ → ℂ) 0 = 1 := by
    simpa [UpperHalfPlane.qExpansion_coeff] using
      (EisensteinSeries.E_qExpansion_coeff_zero (k := 6) (by norm_num) (by norm_num))
  rw [h0]
  exact one_ne_zero

private theorem rankOne_cuspMass_eq_zero (k : ℤ) (f : ℍ → ℂ)
    (hf : AnalyticAt ℂ (cuspFunction 1 f) 0) (horder : qExpansionOrderAtCusp 1 f = 0) :
    wronskianCuspMass k (fun _ : Fin 1 => f) = 0 := by
  have hpow : AnalyticAt ℂ (cuspFunction 1 (f ^ 12)) 0 := by
    rw [UpperHalfPlane.cuspFunction_pow hf.continuousAt]
    exact hf.pow 12
  rw [wronskianCuspMass_eq, wronskianCuspOrder_eq, modularWronskian_fin_one]
  rw [← Pi.pow_def f 12]
  rw [← qExpansionOrderAtCusp_eq_meromorphicOrderAt_untop₀ hpow,
    qExpansionOrderAtCusp_pow 12 hf, horder]
  norm_num

/-- The actual global-divisor endpoint for the rank-one `E₄` family, with all
analytic, independence, covariance and global-growth premises instantiated together. -/
theorem rankOne_E₄_weightedInteriorMass :
    ∃ hρ : ∀ γ i, ((fun _ : Fin 1 => (ModularForm.E₄ : ℍ → ℂ)) i) ∣[(4 : ℤ)] γ =
        fun τ => ∑ j, ((1 : SL(2, ℤ) →* GL (Fin 1) ℂ) γ :
          Matrix (Fin 1) (Fin 1) ℂ) i j * ModularForm.E₄ τ,
      wronskianInteriorMass 4 1 (fun _ : Fin 1 => (ModularForm.E₄ : ℍ → ℂ))
        (fun _ => ModularForm.E₄.holo') hρ = 1 / 3 := by
  let F : Fin 1 → ℍ → ℂ := fun _ => ModularForm.E₄
  have hF : ∀ i, MDiff (F i) := fun _ => ModularForm.E₄.holo'
  have hli : LinearIndependent ℂ F := by
    rw [linearIndependent_unique_iff]
    intro h
    apply EisensteinSeries.E_ne_zero (k := 4) (by norm_num) (by norm_num)
    ext z
    exact congrFun h z
  have hρ : ∀ γ i, F i ∣[(4 : ℤ)] γ =
      fun τ => ∑ j, ((1 : SL(2, ℤ) →* GL (Fin 1) ℂ) γ :
        Matrix (Fin 1) (Fin 1) ℂ) i j * F j τ := by
    intro γ i
    fin_cases i
    have hs := SlashInvariantForm.slash_action_eqn ModularForm.E₄
      (Matrix.SpecialLinearGroup.mapGL ℝ γ) (by simp)
    change (ModularForm.E₄ : ℍ → ℂ) ∣[(4 : ℤ)] γ = ModularForm.E₄ at hs
    simpa [F, one_apply, Matrix.GeneralLinearGroup.coe_one] using hs
  have hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp ((0 : ℝ) * z.im) := by
    intro i
    have hb := OnePoint.isBoundedAt_infty_iff.mp (ModularFormClass.bdd_at_cusps
      ModularForm.E₄ Subgroup.isCusp_infty_of_finiteRelIndex)
    simpa only [IsBoundedAtImInfty, BoundedAtFilter, F, zero_mul, Real.exp_zero] using! hb
  have han := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄
    one_pos one_mem_strictPeriods_SL
  have hmass : wronskianCuspMass 4 F = 0 := by
    exact rankOne_cuspMass_eq_zero 4 (ModularForm.E₄ : ℍ → ℂ) han
      qExpansionOrderAtCusp_E₄
  refine ⟨hρ, ?_⟩
  have hval := wronskianInteriorMass_eq (k := 4) (ρ := 1) hF hli hρ (fun _ => 0) hgrowth
  rw [hmass] at hval
  norm_num [totalWeight] at hval
  exact hval

/-- The actual global-divisor endpoint for the rank-one `E₆` family, with all
analytic, independence, covariance and global-growth premises instantiated together. -/
theorem rankOne_E₆_weightedInteriorMass :
    ∃ hρ : ∀ γ i, ((fun _ : Fin 1 => (ModularForm.E₆ : ℍ → ℂ)) i) ∣[(6 : ℤ)] γ =
        fun τ => ∑ j, ((1 : SL(2, ℤ) →* GL (Fin 1) ℂ) γ :
          Matrix (Fin 1) (Fin 1) ℂ) i j * ModularForm.E₆ τ,
      wronskianInteriorMass 6 1 (fun _ : Fin 1 => (ModularForm.E₆ : ℍ → ℂ))
        (fun _ => ModularForm.E₆.holo') hρ = 1 / 2 := by
  let F : Fin 1 → ℍ → ℂ := fun _ => ModularForm.E₆
  have hF : ∀ i, MDiff (F i) := fun _ => ModularForm.E₆.holo'
  have hli : LinearIndependent ℂ F := by
    rw [linearIndependent_unique_iff]
    intro h
    apply EisensteinSeries.E_ne_zero (k := 6) (by norm_num) (by norm_num)
    ext z
    exact congrFun h z
  have hρ : ∀ γ i, F i ∣[(6 : ℤ)] γ =
      fun τ => ∑ j, ((1 : SL(2, ℤ) →* GL (Fin 1) ℂ) γ :
        Matrix (Fin 1) (Fin 1) ℂ) i j * F j τ := by
    intro γ i
    fin_cases i
    have hs := SlashInvariantForm.slash_action_eqn ModularForm.E₆
      (Matrix.SpecialLinearGroup.mapGL ℝ γ) (by simp)
    change (ModularForm.E₆ : ℍ → ℂ) ∣[(6 : ℤ)] γ = ModularForm.E₆ at hs
    simpa [F, one_apply, Matrix.GeneralLinearGroup.coe_one] using hs
  have hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp ((0 : ℝ) * z.im) := by
    intro i
    have hb := OnePoint.isBoundedAt_infty_iff.mp (ModularFormClass.bdd_at_cusps
      ModularForm.E₆ Subgroup.isCusp_infty_of_finiteRelIndex)
    simpa only [IsBoundedAtImInfty, BoundedAtFilter, F, zero_mul, Real.exp_zero] using! hb
  have han := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₆
    one_pos one_mem_strictPeriods_SL
  have hmass : wronskianCuspMass 6 F = 0 := by
    exact rankOne_cuspMass_eq_zero 6 (ModularForm.E₆ : ℍ → ℂ) han
      qExpansionOrderAtCusp_E₆
  refine ⟨hρ, ?_⟩
  have hval := wronskianInteriorMass_eq (k := 6) (ρ := 1) hF hli hρ (fun _ => 0) hgrowth
  rw [hmass] at hval
  norm_num [totalWeight] at hval
  exact hval

private theorem meromorphicOrderAt_cuspFunction_invDiscriminant :
    meromorphicOrderAt (cuspFunction 1 (ModularForm.discriminant⁻¹)) 0 = -1 := by
  change meromorphicOrderAt
    (cuspFunction 1 fun z => (ModularForm.discriminant z)⁻¹) 0 = -1
  rw [meromorphicOrderAt_congr
      (UpperHalfPlane.cuspFunction_map_eventuallyEq (·⁻¹) ModularForm.discriminant)]
  change meromorphicOrderAt (cuspFunction 1 ModularForm.discriminant)⁻¹ 0 = -1
  rw [meromorphicOrderAt_inv, meromorphicOrderAt_cuspFunction_discriminant]

private theorem meromorphicOrderAt_cuspFunction_invDiscriminant_pow_twelve :
    meromorphicOrderAt
      (cuspFunction 1 fun z => (ModularForm.discriminant z)⁻¹ ^ 12) 0 = -12 := by
  have hΔ : MeromorphicAt (cuspFunction 1 ModularForm.discriminant) 0 :=
    (ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL).meromorphicAt
  rw [meromorphicOrderAt_congr
      (UpperHalfPlane.cuspFunction_map_eventuallyEq
        (fun w => w⁻¹ ^ 12) ModularForm.discriminant)]
  change meromorphicOrderAt ((cuspFunction 1 ModularForm.discriminant)⁻¹ ^ 12) 0 = -12
  rw [meromorphicOrderAt_pow hΔ.inv, meromorphicOrderAt_inv,
    meromorphicOrderAt_cuspFunction_discriminant]
  change ((12 : ℤ) : WithTop ℤ) * ((-1 : ℤ) : WithTop ℤ) =
    ((-12 : ℤ) : WithTop ℤ)
  rw [← WithTop.coe_mul]
  norm_num

/-- The rank-one Wronskian of `Δ⁻¹` has normalized cusp mass `-1`. -/
theorem rankOne_invDiscriminant_cuspMass :
    wronskianCuspMass (-12)
      (fun _ : Fin 1 => (ModularForm.discriminant⁻¹ : ℍ → ℂ)) = -1 := by
  rw [wronskianCuspMass_eq]
  rw [wronskianCuspOrder_eq]
  rw [modularWronskian_fin_one]
  change (((meromorphicOrderAt
    (cuspFunction 1 fun z => (ModularForm.discriminant z)⁻¹ ^ 12) 0).untop₀ : ℤ) : ℚ) /
      12 = -1
  rw [meromorphicOrderAt_cuspFunction_invDiscriminant_pow_twelve]
  norm_num

/-- The negative-weight rank-one `Δ⁻¹` Wronskian has no interior zeros. -/
theorem rankOne_invDiscriminant_zeroFree (z : ℍ) :
    modularWronskian (-12) (fun _ : Fin 1 => (ModularForm.discriminant⁻¹ : ℍ → ℂ)) z ≠ 0 := by
  rw [congrFun (modularWronskian_fin_one (-12)
    (fun _ : Fin 1 => (ModularForm.discriminant⁻¹ : ℍ → ℂ))) z]
  exact inv_ne_zero (ModularForm.discriminant_ne_zero z)

end TauCeti.GlobalWronskianValence
