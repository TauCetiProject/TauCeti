/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Basic

import Mathlib.Tactic

/-! # Signed weight-one coordinates of the generic Clebsch–Gordan equivalence

The four basis images and four inverse coordinates below use the existing
`clebschGordanEquiv` at a generic parameter. The degree-two channel has highest
vector v₀ ⊗ v₀, and the degree-zero channel has normalized highest vector
v₀ ⊗ v₁ − δ q (v₁ ⊗ v₀). These formulas give the explicit dimension check
4 = 3 + 1 of QuantumGroups §8.5, using its normalized signed inclusions.

## References

* A. Virelizier, *Quantum groups*, Proposition 4.1, pp. 13–14, for the generic
  signed fusion rule and normalization fixed in QuantumGroups §8.5.
* C. Kassel, *Quantum Groups*, Chapter VII, for the Clebsch–Gordan construction.
-/

public noncomputable section
namespace TauCeti.UqSl2

section GenericImages

open Module BialgebraModule LadderModule
variable (q : ℂ) [Fact (q ≠ 0)] (ε δ : ℤˣ)

/-- The highest vector of the degree-two channel is the tensor of highest vectors. -/
theorem clebschGordanEquiv_one_one_single_zero_zero
    (hq : IsGenericQuantumParameter q) :
    clebschGordanEquiv (m := 1) (n := 1) (ε := ε) (δ := δ) hq
      (Pi.single 0 (basis q 2 (ε * δ) 0)) =
        tmul ℂ (UqSl2 q) (basis q 1 ε 0) (basis q 1 δ 0) := by
  rw [clebschGordanEquiv_single]
  have hv : vec q 2 (ε * δ) 0 = basis q 2 (ε * δ) 0 := vec_coe (0 : Fin 3)
  have he : vec q 1 ε 0 = basis q 1 ε 0 := vec_coe (0 : Fin 2)
  have hd : vec q 1 δ 0 = basis q 1 δ 0 := vec_coe (0 : Fin 2)
  rw [← hv]
  have hzero : clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 0
      (vec q 2 (ε * δ) 0) = clebschGordanVector q 1 ε 1 δ 0 := by
    simpa using clebschGordanInclusion_vec_zero (m := 1) (n := 1) (ε := ε) (δ := δ) hq 0
  rw [hzero, clebschGordanVector_zero, he, hd]

/-- The degree-zero channel uses the normalized highest vector with leading coefficient 1. -/
theorem clebschGordanEquiv_one_one_single_one_zero
    (hq : IsGenericQuantumParameter q) :
    clebschGordanEquiv (m := 1) (n := 1) (ε := ε) (δ := δ) hq
      (Pi.single 1 (basis q 0 (ε * δ) 0)) =
        tmul ℂ (UqSl2 q) (basis q 1 ε 0) (basis q 1 δ 1) -
          ((δ : ℂ) * q) • tmul ℂ (UqSl2 q) (basis q 1 ε 1) (basis q 1 δ 0) := by
  rw [clebschGordanEquiv_single]
  have hv : vec q 0 (ε * δ) 0 = basis q 0 (ε * δ) 0 := vec_coe (0 : Fin 1)
  have he0 : vec q 1 ε 0 = basis q 1 ε 0 := vec_coe (0 : Fin 2)
  have he1 : vec q 1 ε 1 = basis q 1 ε 1 := vec_coe (1 : Fin 2)
  have hd0 : vec q 1 δ 0 = basis q 1 δ 0 := vec_coe (0 : Fin 2)
  have hd1 : vec q 1 δ 1 = basis q 1 δ 1 := vec_coe (1 : Fin 2)
  rw [← hv]
  have hone : clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 1
      (vec q 0 (ε * δ) 0) = clebschGordanVector q 1 ε 1 δ 1 := by
    have h := clebschGordanInclusion_vec_zero (m := 1) (n := 1)
      (ε := ε) (δ := δ) hq (1 : Fin 2)
    exact h
  rw [hone, clebschGordanVector_def]
  norm_num [Finset.sum_range_succ, clebschGordanCoeff_succ,
    quantumInteger_one hq.sub_inv_ne_zero, he0, he1, hd0, hd1]
  rw [sub_eq_add_neg]

end GenericImages

section GenericLowering

open Module BialgebraModule LadderModule
variable (q : ℂ) [Fact (q ≠ 0)] (ε δ : ℤˣ)

/-- The middle vector of the highest-weight-two channel has its prescribed inverse-q term. -/
theorem clebschGordanEquiv_one_one_single_zero_one (hq : IsGenericQuantumParameter q) :
    clebschGordanEquiv (m := 1) (n := 1) (ε := ε) (δ := δ) hq
      (Pi.single 0 (basis q 2 (ε * δ) 1)) =
        tmul ℂ (UqSl2 q) (basis q 1 ε 0) (basis q 1 δ 1) +
          ((δ : ℂ) * q⁻¹) • tmul ℂ (UqSl2 q) (basis q 1 ε 1) (basis q 1 δ 0) := by
  rw [clebschGordanEquiv_single]
  have hv0 : vec q 2 (ε * δ) 0 = basis q 2 (ε * δ) 0 := vec_coe (0 : Fin 3)
  have hv1 : vec q 2 (ε * δ) 1 = basis q 2 (ε * δ) 1 := vec_coe (1 : Fin 3)
  have he0 : vec q 1 ε 0 = basis q 1 ε 0 := vec_coe (0 : Fin 2)
  have he1 : vec q 1 ε 1 = basis q 1 ε 1 := vec_coe (1 : Fin 2)
  have hd0 : vec q 1 δ 0 = basis q 1 δ 0 := vec_coe (0 : Fin 2)
  have hd1 : vec q 1 δ 1 = basis q 1 δ 1 := vec_coe (1 : Fin 2)
  have h := (clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 0).map_smul
    (f q) (basis q 2 (ε * δ) 0)
  rw [f_smul_basis] at h
  norm_num at h
  rw [quantumInteger_one hq.sub_inv_ne_zero, one_smul, hv1] at h
  have hzero : clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 0
      (vec q 2 (ε * δ) 0) = clebschGordanVector q 1 ε 1 δ 0 := by
    simpa using clebschGordanInclusion_vec_zero (m := 1) (n := 1)
      (ε := ε) (δ := δ) hq 0
  rw [← hv0, hzero, clebschGordanVector_zero] at h
  simpa [he0, he1, hd0, hd1, smul_tmul', tmul_smul, quantumInteger_one hq.sub_inv_ne_zero,
    zpow_neg, add_comm] using h

/-- The bottom vector of the highest-weight-two channel retains the second sign. -/
theorem clebschGordanEquiv_one_one_single_zero_two (hq : IsGenericQuantumParameter q) :
    clebschGordanEquiv (m := 1) (n := 1) (ε := ε) (δ := δ) hq
      (Pi.single 0 (basis q 2 (ε * δ) 2)) =
        (δ : ℂ) • tmul ℂ (UqSl2 q) (basis q 1 ε 1) (basis q 1 δ 1) := by
  rw [clebschGordanEquiv_single]
  have hv2 : vec q 2 (ε * δ) 2 = basis q 2 (ε * δ) 2 := vec_coe (2 : Fin 3)
  have he1 : vec q 1 ε 1 = basis q 1 ε 1 := vec_coe (1 : Fin 2)
  have hd1 : vec q 1 δ 1 = basis q 1 δ 1 := vec_coe (1 : Fin 2)
  have h2 : quantumInteger q 2 = q + q⁻¹ := by
    rw [show (2 : ℤ) = 1 + 1 by norm_num, quantumInteger_add]
    simp [quantumInteger_one hq.sub_inv_ne_zero]
  have h := (clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 0).map_smul
    (f q) (basis q 2 (ε * δ) 1)
  rw [f_smul_basis] at h
  norm_num at h
  rw [hv2] at h
  have hfirst := clebschGordanEquiv_one_one_single_zero_one q ε δ hq
  rw [clebschGordanEquiv_single] at hfirst
  rw [hfirst] at h
  have haction : f q •
      (tmul ℂ (UqSl2 q) (basis q 1 ε 0) (basis q 1 δ 1) +
        ((δ : ℂ) * q⁻¹) • tmul ℂ (UqSl2 q) (basis q 1 ε 1) (basis q 1 δ 0)) =
      quantumInteger q 2 • ((δ : ℂ) •
        tmul ℂ (UqSl2 q) (basis q 1 ε 1) (basis q 1 δ 1)) := by
    simp [smul_add, smul_comm (f q), quantumInteger_one hq.sub_inv_ne_zero, he1, hd1,
      smul_tmul', tmul_smul, h2, add_smul, zpow_neg, smul_smul, mul_comm]
  rw [haction] at h
  have hne : quantumInteger q 2 ≠ 0 := quantumInteger_ne_zero hq (by norm_num)
  have hh := congrArg (fun z => (quantumInteger q 2)⁻¹ • z) h
  simpa only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul, one_smul] using hh

end GenericLowering

section GenericInverse

open Module BialgebraModule LadderModule
variable (q : ℂ) [Fact (q ≠ 0)] (ε δ : ℤˣ)

private abbrev OneOneChannels :=
  Π j : Fin 2, LadderModule q (2 - 2 * j) (ε * δ)

private def tensorCoord (i j : Fin 2) :
    Tensor ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ) →ₗ[ℂ] ℂ :=
  (((basis q 1 ε).tensorProduct (basis q 1 δ)).coord (i, j)).comp
    (tensorEquiv ℂ (UqSl2 q) _ _).toLinearMap

private theorem forward_coordinates (hq : IsGenericQuantumParameter q)
    (x : Π j : Fin 2, LadderModule q (2 - 2 * j) (ε * δ)) :
    let t := clebschGordanEquiv (m := 1) (n := 1) (ε := ε) (δ := δ) hq x
    let a := (basis q 2 (ε * δ)).repr (x 0)
    let b := (basis q 0 (ε * δ)).repr (x 1) 0
    tensorCoord q ε δ 0 0 t = a 0 ∧
    tensorCoord q ε δ 0 1 t = a 1 + b ∧
    tensorCoord q ε δ 1 0 t = (δ : ℂ) * (q⁻¹ * a 1 - q * b) ∧
    tensorCoord q ε δ 1 1 t = (δ : ℂ) * a 2 := by
  dsimp only
  let f := (clebschGordanEquiv (m := 1) (n := 1) (ε := ε) (δ := δ) hq).toLinearMap.restrictScalars ℂ
  have hs : x = Pi.single 0 (x 0) + Pi.single 1 (x 1) := by
    ext j
    fin_cases j <;> simp
  have hl : (Pi.single (0 : Fin 2) (x 0) :
      Π j : Fin 2, LadderModule q (2 - 2 * j) (ε * δ)) =
      (basis q 2 (ε * δ)).repr (x 0) 0 • (Pi.single 0 (basis q 2 (ε * δ) 0) :
        OneOneChannels q ε δ) +
      (basis q 2 (ε * δ)).repr (x 0) 1 • (Pi.single 0 (basis q 2 (ε * δ) 1) :
        OneOneChannels q ε δ) +
      (basis q 2 (ε * δ)).repr (x 0) 2 • (Pi.single 0 (basis q 2 (ε * δ) 2) :
        OneOneChannels q ε δ) := by
    ext j
    fin_cases j
    · simpa using
        ((Fin.sum_univ_three _).symm.trans
          ((basis q 2 (ε * δ)).sum_repr (x 0))).symm
    · simp
  have hr : (Pi.single (1 : Fin 2) (x 1) :
      Π j : Fin 2, LadderModule q (2 - 2 * j) (ε * δ)) =
      (basis q 0 (ε * δ)).repr (x 1) 0 • (Pi.single 1 (basis q 0 (ε * δ) 0) :
        OneOneChannels q ε δ) := by
    ext j
    fin_cases j
    · simp
    · simpa using ((basis q 0 (ε * δ)).sum_repr (x 1)).symm
  have he : f x =
      (basis q 2 (ε * δ)).repr (x 0) 0 • f ((Pi.single 0 (basis q 2 (ε * δ) 0) :
        OneOneChannels q ε δ)) +
      (basis q 2 (ε * δ)).repr (x 0) 1 • f ((Pi.single 0 (basis q 2 (ε * δ) 1) :
        OneOneChannels q ε δ)) +
      (basis q 2 (ε * δ)).repr (x 0) 2 • f ((Pi.single 0 (basis q 2 (ε * δ) 2) :
        OneOneChannels q ε δ)) +
      (basis q 0 (ε * δ)).repr (x 1) 0 • f ((Pi.single 1 (basis q 0 (ε * δ) 0) :
        OneOneChannels q ε δ)) := by
    conv_lhs =>
      rw [hs, map_add, hl, hr, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [f, LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
    clebschGordanEquiv_one_one_single_zero_zero,
    clebschGordanEquiv_one_one_single_zero_one,
    clebschGordanEquiv_one_one_single_zero_two,
    clebschGordanEquiv_one_one_single_one_zero] at he
  simp only [he]
  simp [tensorCoord, Basis.coord, tensorEquiv_tmul, mul_comm, mul_assoc, sub_eq_add_neg]
  ring

private theorem inverse_coordinates (hq : IsGenericQuantumParameter q)
    (x : Tensor ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ)) :
    let y := (clebschGordanEquiv (m := 1) (n := 1) (ε := ε) (δ := δ) hq).symm x
    (basis q 2 (ε * δ)).repr (y 0) 0 = tensorCoord q ε δ 0 0 x ∧
    (basis q 2 (ε * δ)).repr (y 0) 1 =
      (q * tensorCoord q ε δ 0 1 x + (δ : ℂ) * tensorCoord q ε δ 1 0 x) / (q + q⁻¹) ∧
    (basis q 2 (ε * δ)).repr (y 0) 2 = (δ : ℂ) * tensorCoord q ε δ 1 1 x ∧
    (basis q 0 (ε * δ)).repr (y 1) 0 =
      (q⁻¹ * tensorCoord q ε δ 0 1 x - (δ : ℂ) * tensorCoord q ε δ 1 0 x) / (q + q⁻¹) := by
  dsimp only
  let y := (clebschGordanEquiv (m := 1) (n := 1) (ε := ε) (δ := δ) hq).symm x
  have hm := forward_coordinates q ε δ hq y
  dsimp only at hm
  simp only [y, LinearEquiv.apply_symm_apply] at hm
  rcases hm with ⟨h00, h01, h10, h11⟩
  have hδ : (δ : ℂ) * (δ : ℂ) = 1 := by
    rcases Int.units_eq_one_or δ with rfl | rfl <;> norm_num
  have hd : q + q⁻¹ ≠ 0 := by
    have h2 := quantumInteger_ne_zero hq (r := 2) (by norm_num)
    have he : quantumInteger q 2 = q + q⁻¹ := by
      rw [show (2 : ℤ) = 1 + 1 by norm_num, quantumInteger_add]
      simp [quantumInteger_one hq.sub_inv_ne_zero]
    rwa [he] at h2
  refine ⟨h00.symm, ?_, ?_, ?_⟩
  · apply (eq_div_iff hd).mpr
    linear_combination -q * h01 - (δ : ℂ) * h10 -
      (q⁻¹ * (basis q 2 (ε * δ)).repr (y 0) 1 -
        q * (basis q 0 (ε * δ)).repr (y 1) 0) * hδ
  · linear_combination -(δ : ℂ) * h11 - (basis q 2 (ε * δ)).repr (y 0) 2 * hδ
  · apply (eq_div_iff hd).mpr
    linear_combination -q⁻¹ * h01 + (δ : ℂ) * h10 +
      (q⁻¹ * (basis q 2 (ε * δ)).repr (y 0) 1 -
        q * (basis q 0 (ε * δ)).repr (y 1) 0) * hδ

/-- The first degree-two inverse coordinate is the zero-zero tensor coordinate. -/
@[simp] theorem clebschGordanEquiv_one_one_symm_repr_zero_zero (hq : IsGenericQuantumParameter q)
    (x : Tensor ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ)) :
    (basis q 2 (ε * δ)).repr
      (((clebschGordanEquiv (m := 1) (n := 1) (ε := ε) (δ := δ) hq).symm x) 0) 0 =
      ((basis q 1 ε).tensorProduct (basis q 1 δ)).repr
        (tensorEquiv ℂ (UqSl2 q) _ _ x) (0, 0) :=
  (inverse_coordinates q ε δ hq x).1

/-- The middle degree-two inverse coordinate resolves the two middle tensor coordinates. -/
@[simp] theorem clebschGordanEquiv_one_one_symm_repr_zero_one (hq : IsGenericQuantumParameter q)
    (x : Tensor ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ)) :
    (basis q 2 (ε * δ)).repr
      (((clebschGordanEquiv (m := 1) (n := 1) (ε := ε) (δ := δ) hq).symm x) 0) 1 =
      (q *
        ((basis q 1 ε).tensorProduct (basis q 1 δ)).repr
        (tensorEquiv ℂ (UqSl2 q) _ _ x) (0, 1) +
      (δ : ℂ) * ((basis q 1 ε).tensorProduct (basis q 1 δ)).repr
        (tensorEquiv ℂ (UqSl2 q) _ _ x) (1, 0)) / (q + q⁻¹) :=
  (inverse_coordinates q ε δ hq x).2.1

/-- The last degree-two inverse coordinate retains the second sign. -/
@[simp] theorem clebschGordanEquiv_one_one_symm_repr_zero_two (hq : IsGenericQuantumParameter q)
    (x : Tensor ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ)) :
    (basis q 2 (ε * δ)).repr
      (((clebschGordanEquiv (m := 1) (n := 1) (ε := ε) (δ := δ) hq).symm x) 0) 2 =
      (δ : ℂ) * ((basis q 1 ε).tensorProduct (basis q 1 δ)).repr
        (tensorEquiv ℂ (UqSl2 q) _ _ x) (1, 1) :=
  (inverse_coordinates q ε δ hq x).2.2.1

/-- The degree-zero inverse coordinate resolves the signed middle coordinates. -/
@[simp] theorem clebschGordanEquiv_one_one_symm_repr_one_zero (hq : IsGenericQuantumParameter q)
    (x : Tensor ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ)) :
    (basis q 0 (ε * δ)).repr
      (((clebschGordanEquiv (m := 1) (n := 1) (ε := ε) (δ := δ) hq).symm x) 1) 0 =
      (q⁻¹ *
        ((basis q 1 ε).tensorProduct (basis q 1 δ)).repr
        (tensorEquiv ℂ (UqSl2 q) _ _ x) (0, 1) -
      (δ : ℂ) * ((basis q 1 ε).tensorProduct (basis q 1 δ)).repr
        (tensorEquiv ℂ (UqSl2 q) _ _ x) (1, 0)) / (q + q⁻¹) :=
  (inverse_coordinates q ε δ hq x).2.2.2

end GenericInverse

end TauCeti.UqSl2
