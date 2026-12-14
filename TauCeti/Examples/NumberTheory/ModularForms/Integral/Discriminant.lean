/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.ModularForms.Integral.EtaTwentyThree
public import TauCeti.NumberTheory.ModularForms.MulDiscriminant
import TauCeti.NumberTheory.ModularForms.DedekindEta.QExpansion
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Checks for multiplication by the discriminant

The eta product `f = η(z) η(23z)` is a cusp form of weight one on `Γ₁(23)`. Its `q`-expansion is
`q ∏ₙ (1 - qⁿ)(1 - q²³ⁿ) = q - q² - q³ + ⋯`, the pentagonal series times its `q²³`-expansion
(`TauCeti.ModularForm.qExpansion_etaQuotient_prime`).
Multiplying by `Δ = q - 24q² + 252q³ + ⋯` gives the form `f Δ = q² - 25q³ + ⋯` of weight `13`.
Multiplying back by `Δ⁻¹ = q⁻¹ (1 + 24q + ⋯)` recovers `a₁ = b₂ = 1` and
`a₂ = b₃ + 24 b₂ = -1` from the coefficients `bₙ` of `f Δ`: integral combinations, so the
denominator stays `1`.
-/

public section

open Complex Topology PowerSeries UpperHalfPlane ModularForm CongruenceSubgroup
open Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm
open scoped MatrixGroups Real

namespace TauCeti.Examples.EtaTwentyThree

/-- `f Δ`, a modular form of weight `13` on `Γ₁(23)`. -/
noncomputable abbrev etaTwentyThreeMulDiscriminant : ModularForm ((Gamma1 23).map (mapGL ℝ)) 13 :=
  mulDiscriminant (Subgroup.map_le_range _ _) (CuspForm.toModularFormₗ etaTwentyThree)

/-- The `q`-expansion of `f Δ` is the product of those of `f` and `Δ`. -/
theorem qExpansion_etaTwentyThreeMulDiscriminant :
    qExpansion 1 etaTwentyThreeMulDiscriminant =
      qExpansion 1 etaTwentyThree * qExpansion 1 discriminant := by
  have hΔ : AnalyticAt ℂ (cuspFunction 1 discriminant) 0 := by
    simpa only [CuspForm.coe_discriminant] using
      ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
        one_mem_strictPeriods_SL
  have hcoe : ⇑(CuspForm.toModularFormₗ etaTwentyThree) = ⇑etaTwentyThree :=
    funext (CuspForm.toModularFormₗ_apply _)
  have hf : AnalyticAt ℂ (cuspFunction 1 etaTwentyThree) 0 := by
    rw [etaTwentyThree, coe_etaQuotientCuspForm]
    exact analyticAt_cuspFunction_etaQuotient_prime (by decide : Nat.Prime 23)
      (r := fun _ ↦ 1) (a := 1) (b := 1) (m := 1) rfl rfl (by norm_num)
  rw [coe_mulDiscriminant, hcoe]
  exact qExpansion_mul hf hΔ

/-- `f Δ = q² - 25q³ + ⋯`. -/
theorem qExpansion_etaTwentyThreeMulDiscriminant_coeff :
    (qExpansion 1 etaTwentyThreeMulDiscriminant).coeff 1 = 0 ∧
      (qExpansion 1 etaTwentyThreeMulDiscriminant).coeff 2 = 1 ∧
      (qExpansion 1 etaTwentyThreeMulDiscriminant).coeff 3 = -25 := by
  obtain ⟨h0, h1, h2, h3⟩ := qExpansion_etaTwentyThree_coeff
  rw [qExpansion_etaTwentyThreeMulDiscriminant]
  simp [coeff_mul, Finset.Nat.sum_antidiagonal_succ, h0, h1, h2, h3,
    discriminant_qExpansion_coeff_zero, discriminant_qExpansion_coeff_one,
    discriminant_qExpansion_coeff_two]
  norm_num

/-- Multiplying `f Δ = b₂ q² + b₃ q³ + ⋯` by `Δ⁻¹ = q⁻¹ (1 + 24q + ⋯)` recovers
`(a₁, a₂) = (b₂, b₃ + 24 b₂) = (1, -1)`, with denominator `1`. -/
example :
    (qExpansion 1 etaTwentyThree).coeff 1 = (qExpansion 1 etaTwentyThreeMulDiscriminant).coeff 2 ∧
      (qExpansion 1 etaTwentyThree).coeff 2 =
        (qExpansion 1 etaTwentyThreeMulDiscriminant).coeff 3 +
          24 * (qExpansion 1 etaTwentyThreeMulDiscriminant).coeff 2 := by
  obtain ⟨-, h1, h2, -⟩ := qExpansion_etaTwentyThree_coeff
  obtain ⟨-, h2', h3'⟩ := qExpansion_etaTwentyThreeMulDiscriminant_coeff
  rw [h1, h2, h2', h3']
  norm_num

end TauCeti.Examples.EtaTwentyThree
