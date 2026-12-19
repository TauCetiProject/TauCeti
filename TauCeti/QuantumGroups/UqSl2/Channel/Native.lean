/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.TensorProduct
public import TauCeti.QuantumGroups.UqSl2.LadderModule.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis

import Mathlib.Tactic

/-!
# Native fundamental channel comparison

The original positive ladder basis determines the native tensor coordinates. The raw cup
b₀₁ − q b₁₀ and cap with values 1 and −q at these two basis vectors are intertwiners for the
counit action. Their native coordinates supply the coefficients of the OqSL2 pairing.
-/

public noncomputable section

namespace TauCeti.UqSl2

open Module BialgebraModule

/-- The ladder vector v₀ is the zeroth basis vector of the positive fundamental ladder. -/
@[simp] theorem LadderModule.vec_one_one_zero (q : ℂ) :
    LadderModule.vec q 1 1 0 = LadderModule.basis q 1 1 (0 : Fin 2) :=
  LadderModule.vec_coe (0 : Fin 2)

/-- The ladder vector v₁ is the first basis vector of the positive fundamental ladder. -/
@[simp] theorem LadderModule.vec_one_one_one (q : ℂ) :
    LadderModule.vec q 1 1 1 = LadderModule.basis q 1 1 (1 : Fin 2) :=
  LadderModule.vec_coe (1 : Fin 2)

variable (q : ℂ) [Fact (q ≠ 0)]

/-- The tensor square of the native positive highest-weight-one ladder module. -/
abbrev NativeChannelTensor :=
  Tensor ℂ (UqSl2 q) (LadderModule q 1 1) (LadderModule q 1 1)

/-- The ℂ-basis of the tensor square given by pure tensors of the ladder basis vectors. -/
@[expose] def nativeChannelBasis : Basis (Fin 2 × Fin 2) ℂ (NativeChannelTensor q) :=
  ((LadderModule.basis q 1 1).tensorProduct (LadderModule.basis q 1 1)).map
    (tensorEquiv ℂ (UqSl2 q) _ _).symm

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
    ((nativeChannelBasis q).equivFun).toLinearMap

/-- Public raw cap formula, with no division by the channel eigenvalue. -/
theorem nativeChannelCap_eq_coordinates (x : NativeChannelTensor q) :
    nativeChannelCap q x = (nativeChannelBasis q).equivFun x (0, 1) -
      q * (nativeChannelBasis q).equivFun x (1, 0) := rfl

/-- The raw cup has the literal tensor coordinates used by the OqSL2 pairing. -/
theorem nativeChannelCup_coordinates :
    (nativeChannelBasis q).equivFun (nativeChannelCup q) =
      fun p => !![0, 1; -q, 0] p.1 p.2 := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp only [nativeChannelCup, map_sub, map_smul,
      Basis.equivFun_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Fin.isValue] <;> norm_num

/-- The cap has the same two raw coefficients in the native tensor basis. -/
theorem nativeChannelCap_basis (i j : Fin 2) :
    nativeChannelCap q (nativeChannelBasis q (i, j)) = !![0, 1; -q, 0] i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [nativeChannelCap_eq_coordinates,
      Basis.equivFun_self, Fin.isValue] <;> norm_num

/-- The cap evaluated on the cup is q² + 1. -/
theorem nativeChannelCap_cup :
    nativeChannelCap q (nativeChannelCup q) = q ^ 2 + 1 := by
  rw [nativeChannelCap_eq_coordinates, nativeChannelCup_coordinates]
  simp
  ring

private theorem nativeChannelCup_e :
    e q • nativeChannelCup q = 0 := by
  simp [nativeChannelCup, nativeChannelBasis_apply, e_smul_tmul,
    LadderModule.e_smul_basis, LadderModule.k_smul_basis, smul_sub,
    smul_comm (e q), ← smul_tmul', smul_smul, mul_comm]

private theorem nativeChannelCup_f :
    f q • nativeChannelCup q = 0 := by
  simp [nativeChannelCup, nativeChannelBasis_apply, f_smul_tmul,
    LadderModule.f_smul_basis, LadderModule.kInv_smul_basis, smul_sub,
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

/-- The four generators act on the native tensor basis through the coproduct. -/
theorem nativeChannelBasis_generator (g : Generator) (i j : Fin 2) :
    generator q g • nativeChannelBasis q (i, j) =
      match g with
      | .e => (if i = 1 then quantumInteger q 1 • nativeChannelBasis q (0, j) else 0) +
          (if j = 1 then
            ((if i = 0 then q else q⁻¹) * quantumInteger q 1) •
              nativeChannelBasis q (i, 0) else 0)
      | .f => (if i = 0 then
            (quantumInteger q 1 * (if j = 0 then q⁻¹ else q)) •
              nativeChannelBasis q (1, j) else 0) +
          (if j = 0 then quantumInteger q 1 • nativeChannelBasis q (i, 1) else 0)
      | .k => ((if i = 0 then q else q⁻¹) * (if j = 0 then q else q⁻¹)) •
          nativeChannelBasis q (i, j)
      | .kInv => ((if i = 0 then q⁻¹ else q) * (if j = 0 then q⁻¹ else q)) •
          nativeChannelBasis q (i, j) := by
  cases g <;> fin_cases i <;> fin_cases j <;>
    simp [nativeChannelBasis_apply, e_smul_tmul, f_smul_tmul,
      k_smul_tmul, kInv_smul_tmul, LadderModule.e_smul_basis,
      LadderModule.f_smul_basis, LadderModule.k_smul_basis, LadderModule.kInv_smul_basis,
      LadderModule.vec_one_one_zero,
      LadderModule.vec_one_one_one,
      ← smul_tmul', smul_smul, mul_comm]

private theorem nativeChannelCap_generator (g : Generator) :
    (nativeChannelCap q).comp (Algebra.lsmul ℂ ℂ (NativeChannelTensor q) (generator q g)) =
      counit q (generator q g) • nativeChannelCap q := by
  apply (nativeChannelBasis q).ext
  rintro ⟨i, j⟩
  simp only [LinearMap.comp_apply, Algebra.lsmul_coe, LinearMap.smul_apply]
  rw [nativeChannelBasis_generator]
  cases g <;> fin_cases i <;> fin_cases j <;>
    simp [-nativeChannelBasis_apply, nativeChannelCap_basis,
      smul_eq_mul, mul_comm, mul_left_comm, (Fact.out : q ≠ 0)]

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

end TauCeti.UqSl2
