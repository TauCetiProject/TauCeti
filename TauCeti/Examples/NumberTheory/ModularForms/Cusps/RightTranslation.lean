/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.ModularForms.Cusps.ConstantTerm
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.ModularLambda.QExpansion
import TauCeti.NumberTheory.ModularForms.ModularLambda.WeakForm
import TauCeti.NumberTheory.ModularForms.QExpansion.Affine

/-!
# Checks: right translation of cusp representatives on `Γ(2)`

* Every cusp of `Γ(2)` has strict width `2`, since `Γ(2)` is normal in `SL(2, ℤ)`. So for a modular
  form `f` on `Γ(2)` and any representative `γ` (in particular `1`, `S`, `T S` for the cusps `∞`,
  `0`, `1`), the expansion at `γ T` is the expansion at `γ` with `qⁿ` multiplied by `(-1)ⁿ`, and the
  expansion at `γ T²` is the expansion at `γ`, as `γ T² γ⁻¹ ∈ Γ(2)`.
* For `x = λ / 16 = t - 8 t² + ⋯` with `t = exp (π i τ)`, the same twist gives
  `x(τ + 1) = -t - 8 t² + ⋯`, i.e. `λ(τ + 1) = -16 t - 128 t² + ⋯`.
-/

public section

open UpperHalfPlane ModularGroup Matrix.SpecialLinearGroup TauCeti.ModularForm
open scoped MatrixGroups ModularForm Pointwise

namespace TauCeti.Examples.RightTranslation

/-- On `Γ(2)`, right translation of any cusp representative by `T` twists the coefficient of `qⁿ`
by `(-1)ⁿ`, and translation by `T²` does not change the expansion. -/
example {k : ℤ} (f : ModularForm ((CongruenceSubgroup.Gamma 2).map (mapGL ℝ)) k)
    (γ : SL(2, ℤ)) :
    ModularForm.qExpansionAt (γ * T) f = PowerSeries.rescale (-1) (ModularForm.qExpansionAt γ f) ∧
      ModularForm.qExpansionAt (γ * T ^ 2) f = ModularForm.qExpansionAt γ f := by
  have hΓ : ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • (CongruenceSubgroup.Gamma 2).map (mapGL ℝ) =
      (CongruenceSubgroup.Gamma 2).map (mapGL ℝ) :=
    Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.inv_mem _
      (Subgroup.le_normalizer_map (H := CongruenceSubgroup.Gamma 2) (mapGL ℝ)
        (Subgroup.mem_map.mpr ⟨γ, by
          rw [Subgroup.normalizer_eq_top_iff.mpr inferInstance]; exact Subgroup.mem_top γ, rfl⟩)))
  have hw : (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ •
      (CongruenceSubgroup.Gamma 2).map (mapGL ℝ)).strictWidthInfty = 2 := by
    rw [hΓ]
    exact_mod_cast CongruenceSubgroup.strictWidthInfty_Gamma 2
  have h1 := ModularForm.qExpansionAt_mul_T_zpow γ 1 f
  have h2 := ModularForm.qExpansionAt_mul_T_zpow γ 2 f
  rw [zpow_one] at h1
  rw [hw] at h1 h2
  have hq1 : Function.Periodic.qParam 2 ((1 : ℤ) : ℂ) = -1 := by
    rw [Function.Periodic.qParam]
    push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * 1 / 2 = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have hq2 : Function.Periodic.qParam 2 ((2 : ℤ) : ℂ) = 1 := by
    rw [Function.Periodic.qParam]
    push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * 2 / 2 = 2 * Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I]
  rw [hq1] at h1
  rw [hq2, PowerSeries.rescale_one, RingHom.id_apply] at h2
  exact ⟨h1, by exact_mod_cast h2⟩

/-- `λ(τ + 1)`: for `x = λ / 16 = t - 8 t² + ⋯`, the translate `x(τ + 1)` has expansion
`-t - 8 t² + ⋯`, the coefficient of `tⁿ` multiplied by `(-1)ⁿ`. -/
example :
    (TauCeti.UpperHalfPlane.laurentQExpansion 2
        (fun τ : ℍ ↦ modularLambda ↑(((1 : ℤ) : ℝ) +ᵥ τ) / 16)).coeff 1 = -1 ∧
      (TauCeti.UpperHalfPlane.laurentQExpansion 2
        (fun τ : ℍ ↦ modularLambda ↑(((1 : ℤ) : ℝ) +ᵥ τ) / 16)).coeff 2 = -8 := by
  have hx := TauCeti.ModularForm.isWeakForm_modularLambda.smul (16⁻¹ : ℂ)
  have hfun : (fun τ : ℍ ↦ modularLambda τ / 16) = (16⁻¹ : ℂ) • fun τ : ℍ ↦ modularLambda τ :=
    funext fun τ ↦ by simp [div_eq_inv_mul]
  have hper : Function.Periodic ((fun τ : ℍ ↦ modularLambda τ / 16) ∘ ofComplex) 2 := by
    rw [hfun]
    exact_mod_cast hx.periodic_level
  have han := TauCeti.ModularForm.analyticAt_cuspFunction_modularLambda_div_sixteen
  have h := TauCeti.UpperHalfPlane.laurentQExpansion_vadd two_pos hper han.meromorphicAt
    ((1 : ℤ) : ℝ)
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt han,
    ← TauCeti.ModularForm.modularLambdaCoordinate_map_eq_qExpansion] at h
  have hq : Function.Periodic.qParam 2 (1 : ℂ) = -1 := by
    rw [Function.Periodic.qParam]
    push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * 1 / 2 = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  refine ⟨?_, ?_⟩ <;> rw [h, TauCeti.LaurentSeries.coeff_rescale, PowerSeries.coeff_coe] <;>
    simp [hq]

end TauCeti.Examples.RightTranslation
