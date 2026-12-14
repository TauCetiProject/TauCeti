/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import TauCeti.NumberTheory.ModularForms.Terry.GlobalWronskianValence.Divisor

/-!
# Controls for the actual modular Wronskian divisor

The rank-zero convention and the classical rank-one forms exercise the genuine determinant and
cusp-germ definitions.  In rank one the determinant is the original function, so the native
level-one valence formula gives interior masses `1/3` for `E₄` and `1/2` for `E₆`.  The weak form
`Δ⁻¹` checks negative weight and a genuine cusp pole.
-/

public noncomputable section

open Asymptotics Filter Matrix UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups Modular ModularForm

namespace TauCeti.GlobalWronskianValence

/-- The empty determinant is the constant one and has weight zero. -/
theorem rankZero_control (k : ℤ) (F : Fin 0 → ℍ → ℂ) :
    wronskian k F = 1 ∧ totalWeight 0 k = 0 := by
  exact ⟨wronskian_zero_rank k F, by simp [totalWeight]⟩

/-- Under the explicit totalized-order convention, the empty determinant has zero cusp mass. -/
theorem rankZero_cuspMass (k : ℤ) (F : Fin 0 → ℍ → ℂ) :
    wronskianCuspMass k F = 0 := by
  rw [wronskianCuspMass_eq]
  rw [wronskianCuspOrder_eq]
  rw [wronskian_zero_rank]
  simp [meromorphicOrderAt_const]

/-- The actual rank-one `E₄` Wronskian is `E₄`. -/
theorem rankOne_E₄_wronskian :
    wronskian 4 (fun _ : Fin 1 => (ModularForm.E₄ : ℍ → ℂ)) = ModularForm.E₄ := by
  simp

/-- The actual rank-one `E₆` Wronskian is `E₆`. -/
theorem rankOne_E₆_wronskian :
    wronskian 6 (fun _ : Fin 1 => (ModularForm.E₆ : ℍ → ℂ)) = ModularForm.E₆ := by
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

/-- The weighted interior mass of the actual rank-one `E₄` Wronskian is `1/3`. -/
theorem rankOne_E₄_weightedInteriorMass :
    (∑ᶠ q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ,
      ModularForm.weightedOrderOfVanishingOnOrbit ModularForm.E₄ q) = 1 / 3 := by
  have hE : (ModularForm.E₄ : ℍ → ℂ) ≠ 0 := by
    intro h
    apply EisensteinSeries.E_ne_zero (k := 4) (by norm_num) (by norm_num)
    ext z
    exact congrFun h z
  have hval := ModularForm.valence_formula_weighted ModularForm.E₄ hE
  rw [qExpansionOrderAtCusp_E₄] at hval
  norm_num at hval ⊢
  exact hval

/-- The weighted interior mass of the actual rank-one `E₆` Wronskian is `1/2`. -/
theorem rankOne_E₆_weightedInteriorMass :
    (∑ᶠ q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ,
      ModularForm.weightedOrderOfVanishingOnOrbit ModularForm.E₆ q) = 1 / 2 := by
  have hE : (ModularForm.E₆ : ℍ → ℂ) ≠ 0 := by
    intro h
    apply EisensteinSeries.E_ne_zero (k := 6) (by norm_num) (by norm_num)
    ext z
    exact congrFun h z
  have hval := ModularForm.valence_formula_weighted ModularForm.E₆ hE
  rw [qExpansionOrderAtCusp_E₆] at hval
  norm_num at hval ⊢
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
  rw [wronskian_one_rank]
  change (((meromorphicOrderAt
    (cuspFunction 1 fun z => (ModularForm.discriminant z)⁻¹ ^ 12) 0).untop₀ : ℤ) : ℚ) /
      12 = -1
  rw [meromorphicOrderAt_cuspFunction_invDiscriminant_pow_twelve]
  norm_num

/-- The negative-weight rank-one `Δ⁻¹` Wronskian has no interior zeros. -/
theorem rankOne_invDiscriminant_zeroFree (z : ℍ) :
    wronskian (-12) (fun _ : Fin 1 => (ModularForm.discriminant⁻¹ : ℍ → ℂ)) z ≠ 0 := by
  rw [congrFun (wronskian_one_rank (-12)
    (fun _ : Fin 1 => (ModularForm.discriminant⁻¹ : ℍ → ℂ))) z]
  exact inv_ne_zero (ModularForm.discriminant_ne_zero z)

end TauCeti.GlobalWronskianValence
