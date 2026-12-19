/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.Channel.Cap.Quotient

import Mathlib.Tactic

/-! # Endomorphisms acting on the actual raw cap kernel -/

public noncomputable section
namespace TauCeti.UqSl2

open Module BialgebraModule LadderModule

variable (q : ℂ) [Fact (q ≠ 0)]

/-- Complete coordinates on the existing actual cap-map kernel. -/
private def capKernelCoordinates :
    LinearMap.ker (nativeChannelCapMap q) ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x := ![(nativeChannelBasis q).repr (x : NativeChannelTensor q) (0, 0),
    (nativeChannelBasis q).repr (x : NativeChannelTensor q) (0, 1),
    (nativeChannelBasis q).repr (x : NativeChannelTensor q) (1, 1)]
  invFun y := ⟨y 0 • nativeChannelBasis q (0, 0) +
    y 1 • nativeChannelBasis q (0, 1) +
    (q⁻¹ * y 1) • nativeChannelBasis q (1, 0) +
    y 2 • nativeChannelBasis q (1, 1), by
      rw [mem_nativeChannelCapMap_ker_iff, nativeChannelCap_eq_coordinates]
      simp [nativeChannelCoordinates_apply, -nativeChannelBasis_apply,
        (Fact.out : q ≠ 0)]⟩
  left_inv x := by
    apply Subtype.ext
    have hx := (mem_nativeChannelCapMap_ker_iff q
      (x : NativeChannelTensor q)).mp x.property
    rw [nativeChannelCap_eq_coordinates] at hx
    have h01 : (nativeChannelBasis q).repr (x : NativeChannelTensor q) (0, 1) =
        q * (nativeChannelBasis q).repr (x : NativeChannelTensor q) (1, 0) := by
      exact sub_eq_zero.mp hx
    have h10 : q⁻¹ * (nativeChannelBasis q).repr
        (x : NativeChannelTensor q) (0, 1) =
        (nativeChannelBasis q).repr (x : NativeChannelTensor q) (1, 0) := by
      rw [h01, ← mul_assoc, inv_mul_cancel₀ (Fact.out : q ≠ 0), one_mul]
    change (nativeChannelBasis q).repr (x : NativeChannelTensor q) (0, 0) •
        nativeChannelBasis q (0, 0) +
      (nativeChannelBasis q).repr (x : NativeChannelTensor q) (0, 1) •
        nativeChannelBasis q (0, 1) +
      (q⁻¹ * (nativeChannelBasis q).repr (x : NativeChannelTensor q) (0, 1)) •
        nativeChannelBasis q (1, 0) +
      (nativeChannelBasis q).repr (x : NativeChannelTensor q) (1, 1) •
        nativeChannelBasis q (1, 1) = (x : NativeChannelTensor q)
    rw [h10]
    simpa only [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using
      (nativeChannelBasis q).sum_repr (x : NativeChannelTensor q)
  right_inv y := by
    funext i
    fin_cases i <;> simp [-nativeChannelBasis_apply]
  map_add' x y := by
    funext i
    fin_cases i <;> simp
  map_smul' c x := by
    funext i
    fin_cases i <;> simp

/-- The actual cap kernel has a basis with the unnormalized middle tensor vector. -/
private def capKernelBasis :
    Module.Basis (Fin 3) ℂ (LinearMap.ker (nativeChannelCapMap q)) :=
  Module.Basis.ofEquivFun (capKernelCoordinates q)

/-- The basis consists of B00, B01 plus q-inverse B10, and B11 at every nonzero q. -/
private theorem capKernelBasis_coe (i : Fin 3) :
    (capKernelBasis q i : NativeChannelTensor q) =
      if i = 0 then nativeChannelBasis q (0, 0)
      else if i = 1 then
        nativeChannelBasis q (0, 1) + q⁻¹ • nativeChannelBasis q (1, 0)
      else nativeChannelBasis q (1, 1) := by
  change (Module.Basis.ofEquivFun (capKernelCoordinates q) i : NativeChannelTensor q) = _
  rw [Module.Basis.coe_ofEquivFun]
  fin_cases i <;> simp [capKernelCoordinates]

private theorem native_end_cyclic_relations (hq : q - q⁻¹ ≠ 0) :
    e q • nativeChannelBasis q (0, 1) = q • nativeChannelBasis q (0, 0) ∧
    f q • nativeChannelBasis q (0, 1) = q • nativeChannelBasis q (1, 1) ∧
    f q • nativeChannelBasis q (0, 0) =
      nativeChannelBasis q (0, 1) + q⁻¹ • nativeChannelBasis q (1, 0) := by
  constructor
  · simp [nativeChannelBasis_apply, e_smul_tmul, e_smul_basis, k_smul_basis,
      quantumInteger_one hq, ← smul_tmul',
      (show vec q 1 1 0 = basis q 1 1 0 from vec_coe (0 : Fin 2))]
  constructor
  · simp [nativeChannelBasis_apply, f_smul_tmul, f_smul_basis, kInv_smul_basis,
      quantumInteger_one hq,
      (show vec q 1 1 1 = basis q 1 1 1 from vec_coe (1 : Fin 2))]
  · simp [nativeChannelBasis_apply, f_smul_tmul, f_smul_basis, kInv_smul_basis,
      quantumInteger_one hq,
      (show vec q 1 1 1 = basis q 1 1 1 from vec_coe (1 : Fin 2))]
    module


private theorem capKernelBasis_k (i : Fin 3) :
    k q • capKernelBasis q i =
      (![q ^ 2, 1, q⁻¹ ^ 2] i) • capKernelBasis q i := by
  apply Subtype.ext
  change k q • (capKernelBasis q i : NativeChannelTensor q) = _
  fin_cases i <;>
    simp [capKernelBasis_coe, nativeChannelBasis_apply, k_smul_tmul,
      LadderModule.k_smul_basis, ← smul_tmul', smul_smul, (Fact.out : q ≠ 0),
      smul_add, smul_comm (k q), pow_two]

private theorem capKernelBasis_ef (hq : q ^ 2 ≠ 1) :
    e q • capKernelBasis q 0 = 0 ∧
    f q • capKernelBasis q 0 = capKernelBasis q 1 ∧
    e q • capKernelBasis q 2 = capKernelBasis q 1 ∧
    f q • capKernelBasis q 2 = 0 := by
  have hd : q - q⁻¹ ≠ 0 := by
    intro h
    have hm := congrArg (fun z : ℂ => z * q) (sub_eq_zero.mp h)
    rw [inv_mul_cancel₀ (Fact.out : q ≠ 0)] at hm
    exact hq (by simpa only [pow_two] using hm)
  have hv0 : LadderModule.vec q 1 1 0 = LadderModule.basis q 1 1 0 :=
    LadderModule.vec_coe (0 : Fin 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  case refine_2 =>
    apply Subtype.ext
    change f q • (capKernelBasis q 0 : NativeChannelTensor q) =
      (capKernelBasis q 1 : NativeChannelTensor q)
    simpa [capKernelBasis_coe, -nativeChannelBasis_apply] using
      (native_end_cyclic_relations (q := q) hd).2.2
  all_goals
    apply Subtype.ext
    simp [capKernelBasis_coe, nativeChannelBasis_apply, e_smul_tmul, f_smul_tmul,
      LadderModule.e_smul_basis, LadderModule.f_smul_basis, LadderModule.k_smul_basis,
      LadderModule.kInv_smul_basis, quantumInteger_one hd, hv0, ← smul_tmul']

private theorem capKernelBasis_k_repr
    (x : LinearMap.ker (nativeChannelCapMap q)) (i : Fin 3) :
    (capKernelBasis q).repr (k q • x) i =
      (![q ^ 2, 1, q⁻¹ ^ 2] i) * (capKernelBasis q).repr x i := by
  let B := capKernelBasis q
  have H : k q • x = ∑ j : Fin 3, B.repr x j • (k q • B j) := by
    conv_lhs => rw [← B.sum_repr x]
    simp only [Finset.smul_sum, smul_comm (k q)]
  rw [H]
  fin_cases i <;> simp [B, capKernelBasis_k, smul_smul, Fin.sum_univ_succ, mul_comm]

private theorem capKernelEnd_middle (hq : q ^ 2 ≠ 1)
    (φ : Module.End (UqSl2 q) (LinearMap.ker (nativeChannelCapMap q))) :
    let B := capKernelBasis q
    B.repr (φ (B 1)) 0 = 0 ∧ B.repr (φ (B 1)) 2 = 0 ∧
      B.repr (φ (B 0)) 1 = 0 ∧ B.repr (φ (B 2)) 1 = 0 := by
  let B := capKernelBasis q
  let C (i j : Fin 3) := B.repr (φ (B j)) i
  have hi : q⁻¹ ^ 2 ≠ 1 := by
    intro h
    apply hq
    have H := congrArg (fun z : ℂ => z⁻¹) h
    simpa only [inv_pow, inv_inv, inv_one] using H
  have hweight (i j : Fin 3) :
      (![q ^ 2, 1, q⁻¹ ^ 2] j) * C i j =
        (![q ^ 2, 1, q⁻¹ ^ 2] i) * C i j := by
    have H := congrArg (fun x => B.repr x i) (φ.map_smul (k q) (B j))
    rw [capKernelBasis_k, φ.map_smul_of_tower] at H
    simpa only [B, C, map_smul, _root_.smul_apply, smul_eq_mul,
      capKernelBasis_k_repr] using H
  have h01 : C 0 1 = 0 := by
    apply (mul_eq_zero.mp (show (q ^ 2 - 1) * C 0 1 = 0 by
      have H : C 0 1 = q ^ 2 * C 0 1 := by simpa using hweight 0 1
      linear_combination -H)).resolve_left (sub_ne_zero.mpr hq)
  have h21 : C 2 1 = 0 := by
    apply (mul_eq_zero.mp (show (q⁻¹ ^ 2 - 1) * C 2 1 = 0 by
      have H : C 2 1 = q⁻¹ ^ 2 * C 2 1 := by simpa using hweight 2 1
      linear_combination -H)).resolve_left (sub_ne_zero.mpr hi)
  have h10 : C 1 0 = 0 := by
    apply (mul_eq_zero.mp (show (q ^ 2 - 1) * C 1 0 = 0 by
      have H : q ^ 2 * C 1 0 = C 1 0 := by simpa using hweight 1 0
      linear_combination H)).resolve_left (sub_ne_zero.mpr hq)
  have h12 : C 1 2 = 0 := by
    apply (mul_eq_zero.mp (show (q⁻¹ ^ 2 - 1) * C 1 2 = 0 by
      have H : q⁻¹ ^ 2 * C 1 2 = C 1 2 := by simpa using hweight 1 2
      linear_combination H)).resolve_left (sub_ne_zero.mpr hi)
  exact ⟨h01, h21, h10, h12⟩

private theorem capKernelEnd_endpoint0 (hq : q ^ 2 ≠ 1)
    (φ : Module.End (UqSl2 q) (LinearMap.ker (nativeChannelCapMap q))) :
    let B := capKernelBasis q
    B.repr (φ (B 0)) 2 = 0 ∧ B.repr (φ (B 0)) 0 = B.repr (φ (B 1)) 1 := by
  let B := capKernelBasis q
  let C (i j : Fin 3) := B.repr (φ (B j)) i
  obtain ⟨_, _, h10, _⟩ := capKernelEnd_middle q hq φ
  obtain ⟨he0, hf0, he2, hf2⟩ := capKernelBasis_ef q hq
  have hx : φ (B 0) = C 0 0 • B 0 + C 2 0 • B 2 := by
    simpa only [Fin.sum_univ_three, C, B, h10, zero_smul, add_zero] using
      (B.sum_repr (φ (B 0))).symm
  have h20 : C 2 0 = 0 := by
    have H := congrArg (fun x => B.repr x 1) (φ.map_smul (e q) (B 0))
    have H0 : 0 = C 2 0 := by
      rw [he0, map_zero, hx] at H
      simpa only [B, C, smul_add, smul_comm (e q), he0, he2, map_add, map_smul, map_zero,
        smul_zero, zero_add, add_zero, Basis.repr_self_apply, ite_true,
        _root_.smul_apply, add_apply, _root_.zero_apply, smul_eq_mul, mul_one] using H
    exact H0.symm
  have h00 : C 0 0 = C 1 1 := by
    have H := congrArg (fun x => B.repr x 1) (φ.map_smul (f q) (B 0))
    have H0 : C 1 1 = C 0 0 := by
      rw [hf0, hx] at H
      simpa only [B, C, smul_add, smul_comm (f q), hf0, hf2, map_add, map_smul, map_zero,
        smul_zero, zero_add, add_zero, Basis.repr_self_apply, ite_true,
        _root_.smul_apply, add_apply, _root_.zero_apply, smul_eq_mul, mul_one] using H
    exact H0.symm
  exact ⟨h20, h00⟩

private theorem capKernelEnd_endpoint2 (hq : q ^ 2 ≠ 1)
    (φ : Module.End (UqSl2 q) (LinearMap.ker (nativeChannelCapMap q))) :
    let B := capKernelBasis q
    B.repr (φ (B 2)) 0 = 0 ∧ B.repr (φ (B 2)) 2 = B.repr (φ (B 1)) 1 := by
  let B := capKernelBasis q
  let C (i j : Fin 3) := B.repr (φ (B j)) i
  obtain ⟨_, _, _, h12⟩ := capKernelEnd_middle q hq φ
  obtain ⟨he0, hf0, he2, hf2⟩ := capKernelBasis_ef q hq
  have hx : φ (B 2) = C 0 2 • B 0 + C 2 2 • B 2 := by
    simpa only [Fin.sum_univ_three, C, B, h12, zero_smul, add_zero] using
      (B.sum_repr (φ (B 2))).symm
  have h02 : C 0 2 = 0 := by
    have H := congrArg (fun x => B.repr x 1) (φ.map_smul (f q) (B 2))
    have H0 : 0 = C 0 2 := by
      rw [hf2, map_zero, hx] at H
      simpa only [B, C, smul_add, smul_comm (f q), hf0, hf2, map_add, map_smul, map_zero,
        smul_zero, zero_add, add_zero, Basis.repr_self_apply, ite_true,
        _root_.smul_apply, add_apply, _root_.zero_apply, smul_eq_mul, mul_one] using H
    exact H0.symm
  have h22 : C 2 2 = C 1 1 := by
    have H := congrArg (fun x => B.repr x 1) (φ.map_smul (e q) (B 2))
    have H0 : C 1 1 = C 2 2 := by
      rw [he2, hx] at H
      simpa only [B, C, smul_add, smul_comm (e q), he0, he2, map_add, map_smul, map_zero,
        smul_zero, zero_add, add_zero, Basis.repr_self_apply, ite_true,
        _root_.smul_apply, add_apply, _root_.zero_apply, smul_eq_mul, mul_one] using H
    exact H0.symm
  exact ⟨h02, h22⟩

/-- Every actual cap-kernel endomorphism is a unique complex scalar when q²≠1.
The argument uses the actual kernel action and retains both primitive fourth roots. -/
theorem nativeCapKernelEnd_eq_scalar (hq : q ^ 2 ≠ 1)
    (φ : Module.End (UqSl2 q) (LinearMap.ker (nativeChannelCapMap q))) :
    ∃! c : ℂ, φ = c • 1 := by
  let B := capKernelBasis q
  let c := B.repr (φ (B 1)) 1
  obtain ⟨h01, h21, h10, h12⟩ := capKernelEnd_middle q hq φ
  obtain ⟨h20, h00⟩ := capKernelEnd_endpoint0 q hq φ
  obtain ⟨h02, h22⟩ := capKernelEnd_endpoint2 q hq φ
  have hc : φ = c • 1 := by
    apply LinearMap.restrictScalars_injective ℂ
    apply B.ext
    intro i
    change φ (B i) = c • B i
    apply B.repr.injective
    apply Finsupp.ext
    intro j
    simp only [map_smul, _root_.smul_apply, smul_eq_mul, Basis.repr_self_apply]
    fin_cases i <;> fin_cases j <;>
      simp [B, c, h01, h21, h10, h12, h20, h00, h02, h22]
  refine ⟨c, hc, ?_⟩
  intro d hd
  have H := congrArg (fun ψ : Module.End (UqSl2 q)
      (LinearMap.ker (nativeChannelCapMap q)) => B.repr (ψ (B 1)) 1)
    (hd.symm.trans hc)
  simpa only [LinearMap.smul_apply, one_apply_eq_self, map_smul,
    _root_.smul_apply, smul_eq_mul, Basis.repr_self_apply, ite_true, mul_one] using H


section Restriction

variable {q : ℂ} [Fact (q ≠ 0)]

open LadderModule

/-- The raw channel as an actual quantum-group-linear endomorphism. -/
@[expose] def nativeRawChannelEnd (q : ℂ) [Fact (q ≠ 0)] :
    Module.End (UqSl2 q) (NativeChannelTensor q) where
  toFun := nativeChannelOperator q
  map_add' := (nativeChannelOperator q).map_add
  map_smul' a v := nativeChannelOperator_smul q a v

/-- Evaluation uses the native cap and cup, with no normalized denominator. -/
@[simp] theorem nativeRawChannelEnd_apply (v : NativeChannelTensor q) :
    nativeRawChannelEnd q v = nativeChannelCap q v • nativeChannelCup q := rfl

private theorem native_end_k_basis (i j : Fin 2) :
    k q • nativeChannelBasis q (i, j) =
      (if i = 0 then (if j = 0 then q ^ 2 else 1)
        else (if j = 0 then 1 else q⁻¹ ^ 2)) • nativeChannelBasis q (i, j) := by
  fin_cases i <;> fin_cases j <;>
    simp [nativeChannelBasis_apply, k_smul_tmul, k_smul_basis,
      ← smul_tmul', smul_smul, (Fact.out : q ≠ 0), pow_two]

omit [Fact (q ≠ 0)] in
private theorem native_end_q_square_ne_one (hq : q - q⁻¹ ≠ 0) : q ^ 2 ≠ 1 := by
  intro h
  apply hq
  field_simp [ne_zero_of_sub_inv_ne_zero hq]
  linear_combination h

private theorem native_end_weight_one (hq : q - q⁻¹ ≠ 0)
    (v : NativeChannelTensor q) (hv : k q • v = v) :
    v = (nativeChannelBasis q).repr v (0, 1) • nativeChannelBasis q (0, 1) +
      (nativeChannelBasis q).repr v (1, 0) • nativeChannelBasis q (1, 0) := by
  have hsq := native_end_q_square_ne_one hq
  have hi : q⁻¹ ^ 2 ≠ 1 := by
    intro h
    apply hsq
    have hp : q ^ 2 * (q⁻¹ ^ 2) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (Fact.out : q ≠ 0)]
      norm_num
    rw [h, mul_one] at hp
    exact hp
  have hcoord (i j : Fin 2) := congrArg
    (fun x : NativeChannelTensor q => (nativeChannelBasis q).repr x (i, j)) hv
  have h00 : (nativeChannelBasis q).repr v (0, 0) = 0 := by
    have h := hcoord 0 0
    conv_lhs at h =>
      rw [← (nativeChannelBasis q).sum_repr v]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc]
    simp only [Fin.isValue, smul_add, smul_comm (k q), native_end_k_basis, ↓reduceIte,
      one_ne_zero, one_smul,
      inv_pow, map_add, map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      add_apply,
      Finsupp.single_eq_same, ne_eq, Prod.mk.injEq, zero_ne_one, and_false, not_false_eq_true,
      Finsupp.single_eq_of_ne,
      and_true, and_self, add_zero] at h
    have hz : (q ^ 2 - 1) * (nativeChannelBasis q).repr v (0, 0) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hsq)
  have h11 : (nativeChannelBasis q).repr v (1, 1) = 0 := by
    have h := hcoord 1 1
    conv_lhs at h =>
      rw [← (nativeChannelBasis q).sum_repr v]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc]
    simp only [Fin.isValue, smul_add, smul_comm (k q), native_end_k_basis, ↓reduceIte,
      one_ne_zero, one_smul,
      inv_pow, map_add, map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      add_apply, ne_eq,
      Prod.mk.injEq, and_self, not_false_eq_true, Finsupp.single_eq_of_ne, and_true, and_false,
      Finsupp.single_eq_same,
      zero_add] at h
    have hz : (q⁻¹ ^ 2 - 1) * (nativeChannelBasis q).repr v (1, 1) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hi)
  calc
    v = _ := by
      simpa only [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using
        ((nativeChannelBasis q).sum_repr v).symm
    _ = _ := by rw [h00, h11]; simp only [zero_smul, zero_add, add_zero]

private theorem native_end_ext_cyclic (hq : q - q⁻¹ ≠ 0)
    (φ ψ : Module.End (UqSl2 q) (NativeChannelTensor q))
    (h01 : φ (nativeChannelBasis q (0, 1)) = ψ (nativeChannelBasis q (0, 1))) : φ = ψ := by
  obtain ⟨he, hf, hfe⟩ := native_end_cyclic_relations (q := q) hq
  have h00 : φ (nativeChannelBasis q (0, 0)) = ψ (nativeChannelBasis q (0, 0)) := by
    have h := congrArg (fun v => e q • v) h01
    rw [← φ.map_smul, ← ψ.map_smul, he, φ.map_smul_of_tower,
      ψ.map_smul_of_tower] at h
    exact (smul_right_inj (Fact.out : q ≠ 0)).mp h
  have h11 : φ (nativeChannelBasis q (1, 1)) = ψ (nativeChannelBasis q (1, 1)) := by
    have h := congrArg (fun v => f q • v) h01
    rw [← φ.map_smul, ← ψ.map_smul, hf, φ.map_smul_of_tower,
      ψ.map_smul_of_tower] at h
    exact (smul_right_inj (Fact.out : q ≠ 0)).mp h
  have h10 : φ (nativeChannelBasis q (1, 0)) = ψ (nativeChannelBasis q (1, 0)) := by
    have h := congrArg (fun v => f q • v) h00
    rw [← φ.map_smul, ← ψ.map_smul, hfe, map_add, map_add,
      φ.map_smul_of_tower, ψ.map_smul_of_tower, h01] at h
    exact (smul_right_inj (inv_ne_zero (Fact.out : q ≠ 0))).mp (add_left_cancel h)
  apply LinearMap.restrictScalars_injective ℂ
  apply (nativeChannelBasis q).ext
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · convert h00 using 1 <;> rfl
  · convert h01 using 1 <;> rfl
  · convert h10 using 1 <;> rfl
  · convert h11 using 1 <;> rfl

/-- Every equivariant endomorphism is a scalar identity plus the raw channel. -/
theorem nativeEnd_eq_id_add_channel (q : ℂ) (hq : q - q⁻¹ ≠ 0) :
    letI : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
    ∀ φ : Module.End (UqSl2 q) (NativeChannelTensor q),
      ∃ a b : ℂ, φ = a • 1 + b • nativeRawChannelEnd q := by
  let : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
  intro φ
  let v := φ (nativeChannelBasis q (0, 1))
  have hv : k q • v = v := by
    change k q • φ (nativeChannelBasis q (0, 1)) = _
    rw [← φ.map_smul, native_end_k_basis]
    simp [v]
  have hv' := native_end_weight_one hq v hv
  let c := (nativeChannelBasis q).repr v (0, 1)
  let d := (nativeChannelBasis q).repr v (1, 0)
  refine ⟨c + q⁻¹ * d, -(q⁻¹ * d), native_end_ext_cyclic hq _ _ ?_⟩
  change v = (c + q⁻¹ * d) • nativeChannelBasis q (0, 1) +
    -(q⁻¹ * d) • (nativeChannelCap q (nativeChannelBasis q (0, 1)) • nativeChannelCup q)
  rw [nativeChannelCap_basis, nativeChannelCup_eq]
  simp only [channelCupCoordinates, ite_true, one_smul]
  rw [hv']
  have hd : -(q⁻¹ * d) * q = -d := by
    field_simp [(Fact.out : q ≠ 0)]
  simp only [smul_sub, smul_smul]
  rw [hd]
  change c • _ + d • _ = _
  module

/-- Actual tensor endomorphisms preserve the existing cap-map kernel. -/
theorem nativeCapKernelEnd_invariant (hq : q ^ 2 ≠ 1)
    (φ : Module.End (UqSl2 q) (NativeChannelTensor q)) :
    LinearMap.ker (nativeChannelCapMap q) ≤
      (LinearMap.ker (nativeChannelCapMap q)).comap φ := by
  have hd : q - q⁻¹ ≠ 0 := by
    intro h
    have hm := congrArg (fun z : ℂ => z * q) (sub_eq_zero.mp h)
    rw [inv_mul_cancel₀ (Fact.out : q ≠ 0)] at hm
    exact hq (by simpa only [pow_two] using hm)
  obtain ⟨a, b, hφ⟩ := nativeEnd_eq_id_add_channel q hd φ
  intro x hx
  change φ x ∈ LinearMap.ker (nativeChannelCapMap q)
  have hcap := (mem_nativeChannelCapMap_ker_iff q x).mp hx
  rw [hφ]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    nativeRawChannelEnd_apply, hcap, zero_smul, smul_zero, add_zero]
  rw [mem_nativeChannelCapMap_ker_iff]
  simp only [map_smul, hcap, smul_zero]

/-- Restriction to the fully invariant native cap kernel, as a complex algebra
homomorphism. The acting quantum group is allowed to be noncommutative. -/
@[expose] def nativeCapKernelEndRestriction (hq : q ^ 2 ≠ 1) :
    Module.End (UqSl2 q) (NativeChannelTensor q) →ₐ[ℂ]
      Module.End (UqSl2 q) (LinearMap.ker (nativeChannelCapMap q)) where
  toFun φ := φ.restrict (nativeCapKernelEnd_invariant hq φ)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl
  map_mul' φ ψ := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    -- End multiplication is composition: the right factor acts first.
    change φ (ψ (x : NativeChannelTensor q)) = φ (ψ (x : NativeChannelTensor q))
    rfl
  map_zero' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl
  map_add' φ ψ := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    -- These are complex scalars on the underlying native tensor vector.
    change c • (x : NativeChannelTensor q) = c • (x : NativeChannelTensor q)
    rfl

/-- Evaluating the restriction retains the actual native tensor endomorphism. -/
@[simp] theorem nativeCapKernelEndRestriction_apply (hq : q ^ 2 ≠ 1)
    (φ : Module.End (UqSl2 q) (NativeChannelTensor q)) (x : LinearMap.ker (nativeChannelCapMap q)) :
    (nativeCapKernelEndRestriction hq φ x : NativeChannelTensor q) =
      φ (x : NativeChannelTensor q) := rfl

/-- The raw native channel vanishes under restriction to the cap kernel. -/
@[simp] theorem nativeCapKernelEndRestriction_rawChannel (hq : q ^ 2 ≠ 1) :
    nativeCapKernelEndRestriction hq (nativeRawChannelEnd q) = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change nativeRawChannelEnd q (x : NativeChannelTensor q) = 0
  rw [nativeRawChannelEnd_apply]
  have hx : nativeChannelCap q (x : NativeChannelTensor q) = 0 :=
    (mem_nativeChannelCapMap_ker_iff q _).mp x.property
  rw [hx, zero_smul]

/-- Every native cap-kernel endomorphism extends to the whole tensor. -/
theorem nativeCapKernelEndRestriction_surjective (hq : q ^ 2 ≠ 1) :
    Function.Surjective (nativeCapKernelEndRestriction hq) := by
  intro ψ
  obtain ⟨c, hc, _⟩ := nativeCapKernelEnd_eq_scalar q hq ψ
  refine ⟨c • 1, ?_⟩
  rw [hc]
  simp only [map_smul, map_one]

/-- A native tensor endomorphism has zero restriction exactly when it is
one complex multiple of the raw channel. -/
theorem nativeCapKernelEndRestriction_eq_zero_iff (hq : q ^ 2 ≠ 1)
    (φ : Module.End (UqSl2 q) (NativeChannelTensor q)) :
    nativeCapKernelEndRestriction hq φ = 0 ↔
      ∃ b : ℂ, φ = b • nativeRawChannelEnd q := by
  constructor
  · intro hz
    have hd : q - q⁻¹ ≠ 0 := by
      intro h
      have hm := congrArg (fun z : ℂ => z * q) (sub_eq_zero.mp h)
      rw [inv_mul_cancel₀ (Fact.out : q ≠ 0)] at hm
      exact hq (by simpa only [pow_two] using hm)
    obtain ⟨a, b, hφ⟩ := nativeEnd_eq_id_add_channel q hd φ
    have hx : nativeChannelBasis q (0, 0) ∈ LinearMap.ker (nativeChannelCapMap q) := by
      rw [mem_nativeChannelCapMap_ker_iff]
      rw [nativeChannelCap_basis]
      norm_num [channelCupCoordinates]
    let x : LinearMap.ker (nativeChannelCapMap q) := ⟨nativeChannelBasis q (0, 0), hx⟩
    -- coe_restrict_apply identifies the subtype evaluation with φ applied to b00.
    have hv : φ (nativeChannelBasis q (0, 0)) = 0 :=
      congrArg (fun y : LinearMap.ker (nativeChannelCapMap q) => (y : NativeChannelTensor q))
        (LinearMap.congr_fun hz x)
    have ha : a = 0 := by
      have hc := congrArg (fun v => (nativeChannelBasis q).repr v (0, 0)) hv
      simpa [hφ, nativeRawChannelEnd_apply, nativeChannelCap_basis,
        channelCupCoordinates, -nativeChannelBasis_apply] using hc
    exact ⟨b, by simpa only [ha, zero_smul, zero_add] using hφ⟩
  · rintro ⟨b, rfl⟩
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change b • (nativeChannelCap q (x : NativeChannelTensor q) • nativeChannelCup q) = 0
    rw [show nativeChannelCap q (x : NativeChannelTensor q) = 0 from
      (mem_nativeChannelCapMap_ker_iff q _).mp x.property, zero_smul, smul_zero]

end Restriction

end TauCeti.UqSl2
