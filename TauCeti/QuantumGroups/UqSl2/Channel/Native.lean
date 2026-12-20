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
# The invariant tensor and contraction of the fundamental representation

Let bᵢⱼ = vᵢ ⊗ vⱼ be the tensor basis of L₁⁺ ⊗ L₁⁺. The q-antisymmetric tensor
b₀₁ − q b₁₀ and the contraction x ↦ x₀₁ − q x₁₀ intertwine the tensor action with
the counit action. Their coordinates supply the coefficients of the OqSL2 pairing.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Chapter VII, for
  the fundamental representation of `U_q(sl₂)` and its invariant tensor.
* A. Virelizier, *Quantum groups*, Section 4.1, for the evaluation and coevaluation
  morphisms of the fundamental representation. Here the ladder basis fixes the
  unnormalized tensor `v₀ ⊗ v₁ − q v₁ ⊗ v₀` and contraction `x₀₁ − q x₁₀`.
-/

public noncomputable section

namespace TauCeti.UqSl2

open Module BialgebraModule

variable (q : ℂ) [Fact (q ≠ 0)]

/-- The tensor square L₁⁺ ⊗ L₁⁺ of the positive highest-weight-one ladder module. -/
abbrev LadderTensorSquare :=
  Tensor ℂ (UqSl2 q) (LadderModule q 1 1) (LadderModule q 1 1)

/-- The ℂ-basis of the tensor square given by pure tensors of the ladder basis vectors. -/
def ladderTensorSquareBasis : Basis (Fin 2 × Fin 2) ℂ (LadderTensorSquare q) :=
  ((LadderModule.basis q 1 1).tensorProduct (LadderModule.basis q 1 1)).map
    (tensorEquiv ℂ (UqSl2 q) _ _).symm

/-- Each tensor-basis vector is the pure tensor of the two ladder-basis vectors. -/
theorem ladderTensorSquareBasis_apply (i j : Fin 2) :
    ladderTensorSquareBasis q (i, j) =
      tmul ℂ (UqSl2 q) (LadderModule.basis q 1 1 i) (LadderModule.basis q 1 1 j) := by
  simp [ladderTensorSquareBasis, Basis.tensorProduct_apply]

/-- The invariant vector v₀ ⊗ v₁ − q v₁ ⊗ v₀ of L₁⁺ ⊗ L₁⁺, the q-antisymmetric tensor. -/
def ladderTensorSquareCup : LadderTensorSquare q :=
  ladderTensorSquareBasis q (0, 1) - q • ladderTensorSquareBasis q (1, 0)

/-- The invariant tensor is the explicit difference of the two off-diagonal basis vectors. -/
theorem ladderTensorSquareCup_eq :
    ladderTensorSquareCup q = ladderTensorSquareBasis q (0, 1) -
      q • ladderTensorSquareBasis q (1, 0) := (rfl)

/-- The contraction x ↦ x₀₁ − q x₁₀ in the tensor basis. -/
def ladderTensorSquareCap : LadderTensorSquare q →ₗ[ℂ] ℂ :=
  ((LinearMap.proj (0, 1) : (Fin 2 × Fin 2 → ℂ) →ₗ[ℂ] ℂ) -
    q • LinearMap.proj (1, 0)).comp
    ((ladderTensorSquareBasis q).equivFun).toLinearMap

/-- The contraction is x₀₁ − q x₁₀ in tensor-basis coordinates. -/
theorem ladderTensorSquareCap_apply (x : LadderTensorSquare q) :
    ladderTensorSquareCap q x = (ladderTensorSquareBasis q).equivFun x (0, 1) -
      q * (ladderTensorSquareBasis q).equivFun x (1, 0) := (rfl)

/-- The invariant tensor has coordinates 1 at (0, 1), −q at (1, 0), and zero elsewhere. -/
@[simp] theorem ladderTensorSquareBasis_repr_ladderTensorSquareCup :
    ⇑((ladderTensorSquareBasis q).repr (ladderTensorSquareCup q)) =
      fun p => !![0, 1; -q, 0] p.1 p.2 := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [ladderTensorSquareCup, Basis.repr_self]

/-- The contraction takes values 1 at b₀₁, −q at b₁₀, and zero on the other basis vectors. -/
@[simp] theorem ladderTensorSquareCap_ladderTensorSquareBasis (i j : Fin 2) :
    ladderTensorSquareCap q (ladderTensorSquareBasis q (i, j)) = !![0, 1; -q, 0] i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [ladderTensorSquareCap_apply,
      Basis.equivFun_self, Fin.isValue] <;> norm_num

/-- The cap evaluated on the cup is q² + 1. -/
@[simp] theorem ladderTensorSquareCap_ladderTensorSquareCup :
    ladderTensorSquareCap q (ladderTensorSquareCup q) = q ^ 2 + 1 := by
  simp only [ladderTensorSquareCap_apply, Basis.equivFun_apply,
    ladderTensorSquareBasis_repr_ladderTensorSquareCup,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The four generators act on the tensor basis through the coproduct. -/
private theorem generator_smul_ladderTensorSquareBasis (g : Generator) (i j : Fin 2) :
    generator q g • ladderTensorSquareBasis q (i, j) =
      match g with
      | .e => (if i = 1 then quantumInteger q 1 • ladderTensorSquareBasis q (0, j) else 0) +
          (if j = 1 then
            ((if i = 0 then q else q⁻¹) * quantumInteger q 1) •
              ladderTensorSquareBasis q (i, 0) else 0)
      | .f => (if i = 0 then
            (quantumInteger q 1 * (if j = 0 then q⁻¹ else q)) •
              ladderTensorSquareBasis q (1, j) else 0) +
          (if j = 0 then quantumInteger q 1 • ladderTensorSquareBasis q (i, 1) else 0)
      | .k => ((if i = 0 then q else q⁻¹) * (if j = 0 then q else q⁻¹)) •
          ladderTensorSquareBasis q (i, j)
      | .kInv => ((if i = 0 then q⁻¹ else q) * (if j = 0 then q⁻¹ else q)) •
          ladderTensorSquareBasis q (i, j) := by
  cases g <;> fin_cases i <;> fin_cases j <;>
    simp [ladderTensorSquareBasis_apply, e_smul_tmul, f_smul_tmul,
      k_smul_tmul, kInv_smul_tmul, LadderModule.e_smul_basis,
      LadderModule.f_smul_basis, LadderModule.k_smul_basis, LadderModule.kInv_smul_basis,
      LadderModule.vec_zero, LadderModule.vec_one, ← smul_tmul', smul_smul, mul_comm]

/-- Every quantum-group element acts on the invariant tensor through its counit. -/
@[simp] theorem smul_ladderTensorSquareCup (x : UqSl2 q) :
    x • ladderTensorSquareCup q = counit q x • ladderTensorSquareCup q := by
  induction x using UqSl2.induction with
  | algebraMap c => simp [algebraMap_smul]
  | generator g =>
    rw [ladderTensorSquareCup, smul_sub, smul_comm (generator q g),
      generator_smul_ladderTensorSquareBasis, generator_smul_ladderTensorSquareBasis]
    cases g <;> simp [smul_smul, mul_comm, (Fact.out : q ≠ 0)]
  | add x y hx hy => simp [add_smul, hx, hy]
  | mul x y hx hy =>
    rw [mul_smul, hy, smul_comm x (counit q y) (ladderTensorSquareCup q),
      hx, smul_smul, map_mul, mul_comm]

private theorem ladderTensorSquareCap_generator (g : Generator) :
    (ladderTensorSquareCap q).comp (Algebra.lsmul ℂ ℂ (LadderTensorSquare q) (generator q g)) =
      counit q (generator q g) • ladderTensorSquareCap q := by
  apply (ladderTensorSquareBasis q).ext
  rintro ⟨i, j⟩
  simp only [LinearMap.comp_apply, Algebra.lsmul_coe, LinearMap.smul_apply]
  rw [generator_smul_ladderTensorSquareBasis]
  cases g <;> fin_cases i <;> fin_cases j <;>
    simp [
      smul_eq_mul, mul_comm, mul_left_comm, (Fact.out : q ≠ 0)]

/-- The contraction intertwines every quantum-group element with its counit. -/
@[simp] theorem ladderTensorSquareCap_smul (x : UqSl2 q)
    (v : LadderTensorSquare q) :
    ladderTensorSquareCap q (x • v) = counit q x * ladderTensorSquareCap q v := by
  induction x using UqSl2.induction generalizing v with
  | algebraMap c => simp [algebraMap_smul]
  | generator g =>
    exact LinearMap.congr_fun (ladderTensorSquareCap_generator q g) v
  | add x y hx hy => simp [add_smul, hx, hy, add_mul]
  | mul x y hx hy => simp [mul_smul, hx, hy, mul_assoc]

end TauCeti.UqSl2
