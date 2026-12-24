/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HalfIntegral.AdjoinNegOne

/-!
# Checks for forms of half-integral weight on `Γ₁(4)`

These checks use `TauCeti.HalfIntegralForm.finrank_Gamma1_four` and
`TauCeti.HalfIntegralForm.diamondOp_four`, which rest on `j(-I, z) = 1`.

* Every form of weight `1/2` on `Γ₁(4)` is a multiple of `θ`: the space has dimension `1` and
  `θ ≠ 0`.
* The forms of weight `5/2` on `Γ₁(4)` form a space of dimension `2`, as on `Γ₀(4)`.
* The odd character `χ₋₄` of level `4` acts by `-1` on `3`, but the diamond operator `⟨3⟩` is
  the identity on every form of weight `k + 1/2` on `Γ₁(4)`, so `θ^{2k+1}` lies in no space with
  character `χ` unless `χ(3) = 1`.
-/

public section

open CongruenceSubgroup
open scoped MatrixGroups

namespace TauCeti.Examples.HalfIntegralGammaOneFour

open HalfIntegralForm

/-- Every form of weight `1/2` on `Γ₁(4)` is a multiple of `θ`. -/
theorem exists_eq_smul_theta (f : HalfIntegralForm 0 (Gamma1 4)) :
    ∃ c : ℂ, c • (thetaPow 0 : HalfIntegralForm 0 (Gamma1 4)) = f :=
  (finrank_eq_one_iff_of_ne_zero' _ (thetaPow_ne_zero 0)).mp (finrank_Gamma1_four 0) f

/-- The forms of weight `5/2` on `Γ₁(4)` form a space of dimension `2`. -/
theorem finrank_five_halves : Module.finrank ℂ (HalfIntegralForm 2 (Gamma1 4)) = 2 :=
  finrank_Gamma1_four 2

/-- `θ^{2k+1}` lies in the space with character `χ` modulo `4` only when `χ(3) = 1`: the diamond
operator `⟨3⟩ = ⟨-1⟩` fixes it. -/
theorem char_three_eq_one_of_thetaPow_mem {k : ℕ} {χ : DirichletCharacter ℂ 4}
    (h : (thetaPow k : HalfIntegralForm k (Gamma1 4)) ∈ charSpace (dvd_refl 4) k χ) :
    χ 3 = 1 := by
  have h3 : IsUnit (3 : ZMod 4) := by decide
  have h' := diamondOp_apply_of_mem_charSpace _ h h3.unit
  rw [diamondOp_four, LinearMap.id_apply] at h'
  have hne : (thetaPow k : HalfIntegralForm k (Gamma1 4)) ≠ 0 := thetaPow_ne_zero k
  have hc : (χ h3.unit : ℂ) = 1 :=
    smul_left_injective ℂ hne (h'.symm.trans (one_smul ℂ _).symm)
  simpa using hc

end TauCeti.Examples.HalfIntegralGammaOneFour
