/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.LadderModule.Basic
public import Mathlib.CategoryTheory.Types.Basic

import Mathlib.Tactic

/-! # Negative-character targets for the native highest-weight-two ladder

At either primitive fourth root the native maps from L₂⁺ to L₀⁻ have arbitrary
outer coefficients and kill the middle basis vector. These ordinary module APIs
use only the existing signed ladder construction, not a quotient presentation.
-/

public noncomputable section
namespace TauCeti.UqSl2.LadderModule.HighestWeightTwo.NegativeHom

variable (q : ℂ) [Fact (q ≠ 0)]

/-- The negative one-dimensional ladder has trivial E/F and negative K action. -/
theorem target_generators (v : LadderModule q 0 (-1)) :
    e q • v = 0 ∧ f q • v = 0 ∧ k q • v = -v := by
  have hv : v = (LadderModule.basis q 0 (-1)).equivFun v 0 •
      LadderModule.basis q 0 (-1) 0 := by
    apply (LadderModule.basis q 0 (-1)).equivFun.injective
    ext i
    fin_cases i
    simp [map_smul, Module.Basis.equivFun_apply]
  have he : e q • LadderModule.basis q 0 (-1) 0 = 0 := by
    rw [LadderModule.e_smul_basis, LadderModule.vec_eq_zero_of_neg (by norm_num)]
    simp
  have hf : f q • LadderModule.basis q 0 (-1) 0 = 0 := by
    rw [LadderModule.f_smul_basis, LadderModule.vec_eq_zero_of_lt (by norm_num)]
    simp
  have hk : k q • LadderModule.basis q 0 (-1) 0 = -LadderModule.basis q 0 (-1) 0 := by
    simp [LadderModule.k_smul_basis]
  rw [hv]
  simp only [smul_comm (e q), smul_comm (f q), smul_comm (k q), he, hf, hk,
    smul_zero, smul_neg, and_self]

/-- Every actual native map to the negative character kills the middle basis vector. -/
theorem middle_eq_zero
    (φ : LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :
    φ (LadderModule.basis q 2 1 1) = 0 := by
  have hk : k q • LadderModule.basis q 2 1 1 = LadderModule.basis q 2 1 1 := by
    simp [LadderModule.k_smul_basis]
  have h := φ.map_smul (k q) (LadderModule.basis q 2 1 1)
  rw [hk, (target_generators q _).2.2] at h
  have hz : (2 : ℂ) • φ (LadderModule.basis q 2 1 1) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

/-- The pair of outer target-basis coefficients of an arbitrary actual native map. -/
@[expose] def coefficients :
    (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) →ₗ[ℂ] ℂ × ℂ where
  toFun φ := ((LadderModule.basis q 0 (-1)).equivFun
    (φ (LadderModule.basis q 2 1 0)) 0,
    (LadderModule.basis q 0 (-1)).equivFun (φ (LadderModule.basis q 2 1 2)) 0)
  map_add' φ ψ := by apply Prod.ext <;> simp [map_add]
  map_smul' c φ := by apply Prod.ext <;> simp [map_smul]

/-- The two outer coefficients determine the value on every native ladder vector. -/
theorem apply_eq
    (φ : LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1))
    (v : LadderModule q 2 1) :
    φ v = ((coefficients q φ).1 * (LadderModule.basis q 2 1).equivFun v 0 +
      (coefficients q φ).2 * (LadderModule.basis q 2 1).equivFun v 2) •
        LadderModule.basis q 0 (-1) 0 := by
  have target_form (w : LadderModule q 0 (-1)) :
      w = (LadderModule.basis q 0 (-1)).equivFun w 0 •
        LadderModule.basis q 0 (-1) 0 := by
    apply (LadderModule.basis q 0 (-1)).equivFun.injective
    ext i
    fin_cases i
    simp [map_smul, Module.Basis.equivFun_apply]
  have hv : v = (LadderModule.basis q 2 1).equivFun v 0 • LadderModule.basis q 2 1 0 +
      (LadderModule.basis q 2 1).equivFun v 1 • LadderModule.basis q 2 1 1 +
      (LadderModule.basis q 2 1).equivFun v 2 • LadderModule.basis q 2 1 2 := by
    apply (LadderModule.basis q 2 1).equivFun.injective
    ext i
    fin_cases i <;> simp [map_add, map_smul, Module.Basis.equivFun_apply]
  rw [hv, map_add, map_add]
  simp only [LinearMap.map_smul_of_tower, middle_eq_zero, smul_zero, add_zero]
  rw [target_form (φ (LadderModule.basis q 2 1 0)),
    target_form (φ (LadderModule.basis q 2 1 2)), smul_smul, smul_smul, ← add_smul]
  change _ = _
  congr 1
  simp [coefficients, mul_comm]

/-- The coefficient formula is an ordinary complex-linear map before its native lift. -/
@[expose] def coefficientLinear (p : ℂ × ℂ) :
    LadderModule q 2 1 →ₗ[ℂ] LadderModule q 0 (-1) where
  toFun v := (p.1 * (LadderModule.basis q 2 1).equivFun v 0 +
    p.2 * (LadderModule.basis q 2 1).equivFun v 2) • LadderModule.basis q 0 (-1) 0
  map_add' v w := by simp [map_add, mul_add, add_smul]; module
  map_smul' c v := by simp [map_smul, smul_eq_mul, smul_smul]; congr 1; ring

/-- Every arbitrary coefficient pair gives an actual Uq-linear map at either fourth root. -/
@[expose] def ofCoefficients (hr : q ^ 2 = -1) (p : ℂ × ℂ) :
    LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1) := by
  let φ := coefficientLinear q p
  have hd : q - q⁻¹ ≠ 0 := by
    intro h
    have hm := congrArg (fun z : ℂ => z * q) (sub_eq_zero.mp h)
    rw [inv_mul_cancel₀ Fact.out] at hm
    have hs : q ^ 2 = 1 := by simpa only [pow_two] using hm
    rw [hr] at hs
    norm_num at hs
  have htwo : quantumInteger q 2 = 0 := by
    rw [quantumInteger_def, zpow_neg]
    change (q ^ (2 : ℕ) - (q ^ (2 : ℕ))⁻¹) / (q - q⁻¹) = 0
    rw [hr]
    norm_num
  have hinv : q ^ (-2 : ℤ) = -1 := by
    rw [zpow_neg]
    change (q ^ (2 : ℕ))⁻¹ = -1
    rw [hr]
    norm_num
  have he : ∀ v, φ (e q • v) = e q • φ v := by
    have h : φ.comp (LadderModule.rep q 2 1 (e q)) =
        (LadderModule.rep q 0 (-1) (e q)).comp φ := by
      apply (LadderModule.basis q 2 1).ext
      intro i
      fin_cases i <;>
        simp [LinearMap.comp_apply, ← LadderModule.smul_def, LadderModule.e_smul_basis,
          LadderModule.vec_eq_zero_of_neg, φ, coefficientLinear,
          htwo, quantumInteger_one hd, Module.Basis.equivFun_apply,
          (target_generators q _).1]
    intro v
    exact LinearMap.congr_fun h v
  have hf : ∀ v, φ (f q • v) = f q • φ v := by
    have h : φ.comp (LadderModule.rep q 2 1 (f q)) =
        (LadderModule.rep q 0 (-1) (f q)).comp φ := by
      apply (LadderModule.basis q 2 1).ext
      intro i
      fin_cases i <;>
        simp [LinearMap.comp_apply, ← LadderModule.smul_def, LadderModule.f_smul_basis,
          LadderModule.vec_eq_zero_of_lt, φ, coefficientLinear,
          htwo, quantumInteger_one hd, Module.Basis.equivFun_apply,
          (target_generators q _).2.1]
    intro v
    exact LinearMap.congr_fun h v
  have hk : ∀ v, φ (k q • v) = k q • φ v := by
    have h : φ.comp (LadderModule.rep q 2 1 (k q)) =
        (LadderModule.rep q 0 (-1) (k q)).comp φ := by
      apply (LadderModule.basis q 2 1).ext
      intro i
      fin_cases i <;>
        simp [LinearMap.comp_apply, ← LadderModule.smul_def, LadderModule.k_smul_basis,
          φ, coefficientLinear, hr, hinv, Module.Basis.equivFun_apply,
          (target_generators q _).2.2, map_smul]
    intro v
    exact LinearMap.congr_fun h v
  exact {
    toFun := fun v => φ v
    map_add' := φ.map_add
    map_smul' := φ.map_smul_of_commute_uqSl2 he hf hk }

/-- The native lift retains its complete coefficient formula on every actual vector. -/
theorem ofCoefficients_apply (hr : q ^ 2 = -1) (p : ℂ × ℂ) (v : LadderModule q 2 1) :
    ofCoefficients q hr p v =
      (p.1 * (LadderModule.basis q 2 1).equivFun v 0 +
        p.2 * (LadderModule.basis q 2 1).equivFun v 2) •
          LadderModule.basis q 0 (-1) 0 := rfl

/-- Both coefficients of the actual lift are exactly the arbitrary input pair. -/
theorem coefficients_ofCoefficients (hr : q ^ 2 = -1) (p : ℂ × ℂ) :
    coefficients q (ofCoefficients q hr p) = p := by
  apply Prod.ext <;>
    simp [coefficients, ofCoefficients_apply, map_smul, Module.Basis.equivFun_apply]

/-- All actual native maps to the negative character are exactly the full two-parameter family. -/
@[expose] def linearEquiv (hr : q ^ 2 = -1) :
    (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) ≃ₗ[ℂ] ℂ × ℂ :=
  LinearEquiv.ofBijective (coefficients q) (by
    constructor
    · intro φ ψ h
      ext v
      rw [apply_eq q φ v, apply_eq q ψ v, h]
    · intro p
      exact ⟨ofCoefficients q hr p, coefficients_ofCoefficients q hr p⟩)

/-- Every native map has a unique full pair of coefficients for every actual vector. -/
theorem exists_unique_coefficients (hr : q ^ 2 = -1)
    (φ : LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :
    ∃! p : ℂ × ℂ, ∀ v : LadderModule q 2 1,
      φ v = (p.1 * (LadderModule.basis q 2 1).equivFun v 0 +
        p.2 * (LadderModule.basis q 2 1).equivFun v 2) • LadderModule.basis q 0 (-1) 0 := by
  refine ⟨linearEquiv q hr φ, apply_eq q φ, ?_⟩
  intro p hp
  have hφ : φ = ofCoefficients q hr p := by
    ext v
    exact hp v
  change p = coefficients q φ
  rw [hφ, coefficients_ofCoefficients]

end TauCeti.UqSl2.LadderModule.HighestWeightTwo.NegativeHom
