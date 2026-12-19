/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.Channel.Matrix
public import TauCeti.QuantumGroups.UqSl2.TensorProduct
public import TauCeti.QuantumGroups.UqSl2.LadderModule.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis

import Mathlib.Tactic

/-!
# Native fundamental channel comparison

The original positive ladder basis determines the native tensor coordinates. The raw cup
b₀₁ − q b₁₀ and cap with values 1 and −q at these two basis vectors are intertwiners for the
counit action. Their composite is exactly the unnormalised channel matrix, for arbitrary
vectors and arbitrary quantum-group elements.
-/

public noncomputable section

namespace TauCeti.UqSl2

open Module BialgebraModule

variable (q : ℂ) [Fact (q ≠ 0)]

/-- The tensor square of the native positive highest-weight-one ladder module. -/
abbrev NativeChannelTensor :=
  Tensor ℂ (UqSl2 q) (LadderModule q 1 1) (LadderModule q 1 1)

/-- Original ladder tensor coordinates, with the native coproduct scalar action. -/
@[expose] def nativeChannelBasis : Basis (Fin 2 × Fin 2) ℂ (NativeChannelTensor q) :=
  ((LadderModule.basis q 1 1).tensorProduct (LadderModule.basis q 1 1)).map
    (tensorEquiv ℂ (UqSl2 q) _ _).symm

/-- The native tensor basis identifies the tensor carrier with four complex coordinates. -/
@[expose] def nativeChannelCoordinates : NativeChannelTensor q ≃ₗ[ℂ] (Fin 2 × Fin 2 → ℂ) :=
  (nativeChannelBasis q).equivFun

/-- The tensor-basis vector is the native pure tensor of the two ladder-basis vectors. -/
@[simp] theorem nativeChannelBasis_apply (i j : Fin 2) :
    nativeChannelBasis q (i, j) =
      tmul ℂ (UqSl2 q) (LadderModule.basis q 1 1 i) (LadderModule.basis q 1 1 j) := by
  simp [nativeChannelBasis, Basis.tensorProduct_apply]

/-- Native raw antisymmetric tensor without division by q²+1. -/
@[expose] def nativeChannelCup : NativeChannelTensor q :=
  nativeChannelBasis q (0, 1) - q • nativeChannelBasis q (1, 0)

/-- Native contraction in the original tensor basis. -/
@[expose] def nativeChannelCap : NativeChannelTensor q →ₗ[ℂ] ℂ :=
  ((LinearMap.proj (0, 1) : (Fin 2 × Fin 2 → ℂ) →ₗ[ℂ] ℂ) -
    q • LinearMap.proj (1, 0)).comp
    (nativeChannelCoordinates q).toLinearMap

/-- Public cup formula for consumers across a Lean module boundary. -/
theorem nativeChannelCup_eq : nativeChannelCup q =
    nativeChannelBasis q (0, 1) - q • nativeChannelBasis q (1, 0) := rfl

/-- Public coordinates in the native tensor basis. -/
theorem nativeChannelCoordinates_apply (x : NativeChannelTensor q) (i j : Fin 2) :
    nativeChannelCoordinates q x (i, j) = (nativeChannelBasis q).repr x (i, j) := by
  exact congrFun ((nativeChannelBasis q).equivFun_apply x) (i, j)

/-- Public raw cap formula, with no division by the channel eigenvalue. -/
theorem nativeChannelCap_eq_coordinates (x : NativeChannelTensor q) :
    nativeChannelCap q x = nativeChannelCoordinates q x (0, 1) -
      q * nativeChannelCoordinates q x (1, 0) := rfl

/-- The raw cup has exactly the coordinates used by the channel matrix. -/
theorem nativeChannelCup_coordinates :
    nativeChannelCoordinates q (nativeChannelCup q) = channelCupCoordinates q := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp only [nativeChannelCup, nativeChannelCoordinates, map_sub, map_smul,
      Basis.equivFun_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      channelCupCoordinates, Fin.isValue] <;> norm_num

/-- The cap has the same two raw coefficients in the native tensor basis. -/
theorem nativeChannelCap_basis (i j : Fin 2) :
    nativeChannelCap q (nativeChannelBasis q (i, j)) = channelCupCoordinates q (i, j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [nativeChannelCap_eq_coordinates, nativeChannelCoordinates,
      Basis.equivFun_self, channelCupCoordinates, Fin.isValue] <;> norm_num

private theorem nativeChannelCup_e :
    e q • nativeChannelCup q = 0 := by
  simp [nativeChannelCup, nativeChannelBasis_apply, e_smul_tmul,
    LadderModule.e_smul_basis, LadderModule.k_smul_basis,
    (show LadderModule.vec q 1 1 0 = LadderModule.basis q 1 1 0 from
      LadderModule.vec_coe (0 : Fin 2)), smul_sub,
    smul_comm (e q), ← smul_tmul', smul_smul, mul_comm]

private theorem nativeChannelCup_f :
    f q • nativeChannelCup q = 0 := by
  simp [nativeChannelCup, nativeChannelBasis_apply, f_smul_tmul,
    LadderModule.f_smul_basis, LadderModule.kInv_smul_basis,
    (show LadderModule.vec q 1 1 1 = LadderModule.basis q 1 1 1 from
      LadderModule.vec_coe (1 : Fin 2)), smul_sub,
    smul_comm (f q), ← smul_tmul', smul_smul, mul_comm]

private theorem nativeChannelCup_k :
    k q • nativeChannelCup q = nativeChannelCup q := by
  simp [nativeChannelCup, nativeChannelBasis_apply, k_smul_tmul,
    LadderModule.k_smul_basis, smul_sub,
    smul_comm (k q), ← smul_tmul', smul_smul, (Fact.out : q ≠ 0)]

private theorem nativeChannelCup_kInv :
    kInv q • nativeChannelCup q = nativeChannelCup q := by
  simp [nativeChannelCup, nativeChannelBasis_apply, kInv_smul_tmul,
    LadderModule.kInv_smul_basis, smul_sub,
    smul_comm (kInv q), ← smul_tmul', smul_smul, (Fact.out : q ≠ 0)]

/-- Every quantum-group element acts on the native raw cup through its counit. -/
theorem nativeChannelCup_smul (x : UqSl2 q) :
    x • nativeChannelCup q = counit q x • nativeChannelCup q := by
  induction x using UqSl2.induction with
  | algebraMap c => simp [algebraMap_smul]
  | generator g =>
    cases g <;> simp [ nativeChannelCup_e q, nativeChannelCup_f q,
      nativeChannelCup_k q, nativeChannelCup_kInv q]
  | add x y hx hy => simp [add_smul, hx, hy]
  | mul x y hx hy =>
    rw [mul_smul, hy, smul_comm x (counit q y) (nativeChannelCup q),
      hx, smul_smul, map_mul, mul_comm]

private theorem nativeChannelCap_generator (g : Generator) :
    (nativeChannelCap q).comp (Algebra.lsmul ℂ ℂ (NativeChannelTensor q) (generator q g)) =
      counit q (generator q g) • nativeChannelCap q := by
  apply (nativeChannelBasis q).ext
  rintro ⟨i, j⟩
  change nativeChannelCap q (generator q g • nativeChannelBasis q (i, j)) =
    counit q (generator q g) • nativeChannelCap q (nativeChannelBasis q (i, j))
  rw [nativeChannelBasis_apply]
  cases g <;> fin_cases i <;> fin_cases j
  all_goals simp only [e_smul_tmul, f_smul_tmul, k_smul_tmul, kInv_smul_tmul,
    LadderModule.e_smul_basis, LadderModule.f_smul_basis, LadderModule.k_smul_basis,
    LadderModule.kInv_smul_basis]
  all_goals simp [(show LadderModule.vec q 1 1 0 = LadderModule.basis q 1 1 0 from
      LadderModule.vec_coe (0 : Fin 2)),
    (show LadderModule.vec q 1 1 1 = LadderModule.basis q 1 1 1 from
      LadderModule.vec_coe (1 : Fin 2)),
    ← nativeChannelBasis_apply, nativeChannelCap_basis, channelCupCoordinates,
    ← smul_tmul', smul_smul, (Fact.out : q ≠ 0)]
  field_simp [(Fact.out : q ≠ 0)]
  ring

/-- Native contraction intertwines every quantum-group element with its counit. -/
theorem nativeChannelCap_smul (x : UqSl2 q)
    (v : NativeChannelTensor q) :
    nativeChannelCap q (x • v) = counit q x * nativeChannelCap q v := by
  induction x using UqSl2.induction generalizing v with
  | algebraMap c => simp [algebraMap_smul]
  | generator g =>
    exact LinearMap.congr_fun (nativeChannelCap_generator q g) v
  | add x y hx hy => simp [add_smul, hx, hy, add_mul]
  | mul x y hx hy => simp [mul_smul, hx, hy, mul_assoc]

/-- The native raw channel is the cup after the cap. -/
@[expose] def nativeChannelOperator : Module.End ℂ (NativeChannelTensor q) :=
  (LinearMap.toSpanSingleton ℂ _ (nativeChannelCup q)).comp (nativeChannelCap q)

/-- The native channel operator has exactly the previously constructed tensor-basis matrix. -/
theorem nativeChannelOperator_toMatrix :
    LinearMap.toMatrix (nativeChannelBasis q) (nativeChannelBasis q)
      (nativeChannelOperator q) = channelMatrix q := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [LinearMap.toMatrix_apply, ← nativeChannelCoordinates_apply]
  change nativeChannelCoordinates q
    (nativeChannelCap q (nativeChannelBasis q (k, l)) • nativeChannelCup q) (i, j) = _
  rw [map_smul]
  change nativeChannelCap q (nativeChannelBasis q (k, l)) *
    nativeChannelCoordinates q (nativeChannelCup q) (i, j) = _
  rw [nativeChannelCap_basis, nativeChannelCup_coordinates]
  exact mul_comm _ _

/-- Matrix coordinates of the native channel agree on every tensor, not only basis vectors. -/
theorem nativeChannelOperator_coordinates (v : NativeChannelTensor q) :
    nativeChannelCoordinates q (nativeChannelOperator q v) =
      Matrix.mulVec (channelMatrix q) (nativeChannelCoordinates q v) := by
  simpa [nativeChannelCoordinates, Basis.equivFun_apply, nativeChannelOperator_toMatrix] using
    (LinearMap.toMatrix_mulVec_repr (nativeChannelBasis q) (nativeChannelBasis q)
      (nativeChannelOperator q) v).symm

/-- The native channel commutes with the action of every quantum-group element. -/
theorem nativeChannelOperator_smul (x : UqSl2 q)
    (v : NativeChannelTensor q) :
    nativeChannelOperator q (x • v) = x • nativeChannelOperator q v := by
  simp [nativeChannelOperator, nativeChannelCap_smul q, nativeChannelCup_smul q,
    smul_comm x, smul_smul, mul_comm]

/-- The raw channel as an actual quantum-group-linear endomorphism. -/
@[expose] def nativeRawChannelEnd (q : ℂ) [Fact (q ≠ 0)] :
    Module.End (UqSl2 q) (NativeChannelTensor q) where
  toFun := nativeChannelOperator q
  map_add' := (nativeChannelOperator q).map_add
  map_smul' a v := nativeChannelOperator_smul q a v

/-- Evaluation uses the native cap and cup, with no normalized denominator. -/
@[simp] theorem nativeRawChannelEnd_apply {q : ℂ} [Fact (q ≠ 0)] (v : NativeChannelTensor q) :
    nativeRawChannelEnd q v = nativeChannelCap q v • nativeChannelCup q := rfl

end TauCeti.UqSl2
