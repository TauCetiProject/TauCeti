/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.OqSL2.FundamentalComodule
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Tensor.Product

/-!
# The invariant q-antisymmetric cap

The functional with matrix `J = [[0, 1], [-q, 0]]` is a comodule morphism from the
fundamental tensor square to the trivial comodule. The identity `uᵗ J u = J` uses the
column relations `ac = q ca`, `bd = q db` and determinant identities
`ad - q cb = 1`, `bc - q da = -q`. It does not assert the converse or include
the row relations.

For the coordinate conventions, see Christian Kassel, *Quantum Groups*, Springer,
1995, IV.3, pp. 78–79. His coordinate parameter is the inverse of ours.
-/

public section

open TensorProduct TauCeti

namespace TauCeti.OqSL2

variable (q : ℂ)

/-- The matrix of the `q`-antisymmetric pairing on `ℂ²`. -/
def capMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -q, 0]

/-- The `(0, 0)` entry of the cap matrix is `0`. -/
@[simp] theorem capMatrix_zero_zero : capMatrix q 0 0 = 0 := by simp [capMatrix]
/-- The `(0, 1)` entry of the cap matrix is `1`. -/
@[simp] theorem capMatrix_zero_one : capMatrix q 0 1 = 1 := by simp [capMatrix]
/-- The `(1, 0)` entry of the cap matrix is `-q`. -/
@[simp] theorem capMatrix_one_zero : capMatrix q 1 0 = -q := by simp [capMatrix]
/-- The `(1, 1)` entry of the cap matrix is `0`. -/
@[simp] theorem capMatrix_one_one : capMatrix q 1 1 = 0 := by simp [capMatrix]

/-- The bilinear form with matrix `capMatrix`, lifted to the tensor square. -/
noncomputable def capFunctional : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  TensorProduct.lift (Matrix.toLinearMap₂' ℂ (capMatrix q))

/-- Evaluation of the cap on an arbitrary simple tensor. -/
@[simp]
theorem capFunctional_tmul (v w : Fin 2 → ℂ) :
    capFunctional q (v ⊗ₜ[ℂ] w) = v 0 * w 1 - q * (v 1 * w 0) := by
  simp only [capFunctional, TensorProduct.lift.tmul, Matrix.toLinearMap₂'_apply,
    Fin.sum_univ_two, capMatrix_zero_zero, capMatrix_zero_one, capMatrix_one_zero,
    capMatrix_one_one, smul_eq_mul]
  ring

/-- The cap sends `e_i ⊗ e_j` to the matrix entry `J_ij`. -/
theorem capFunctional_single (i j : Fin 2) :
    capFunctional q (Pi.single i 1 ⊗ₜ Pi.single j 1) = capMatrix q i j := by
  rw [capFunctional, TensorProduct.lift.tmul]
  -- The bilinear single lemma defaults its coordinate semirings to ℕ in this pin.
  -- Fix both coordinate rings using its semilinear version.
  exact Matrix.toLinearMapₛₗ₂'_single (R := ℂ) (σ₁ := RingHom.id ℂ)
    (σ₂ := RingHom.id ℂ) (capMatrix q) i j

/-- The sum `∑_{k,l} J_kl u_ki u_lj` written out: `u_0i u_1j - q u_1i u_0j`. -/
private theorem sum_capMatrix_mul_eq (i j : Fin 2) :
    ∑ k : Fin 2, ∑ l : Fin 2,
        capMatrix q k l • (fundamentalMatrix q k i * fundamentalMatrix q l j) =
      fundamentalMatrix q 0 i * fundamentalMatrix q 1 j -
        q • (fundamentalMatrix q 1 i * fundamentalMatrix q 0 j) := by
  simp only [Fin.sum_univ_two, capMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val', zero_smul, one_smul, neg_smul,
    zero_add, add_zero, sub_eq_add_neg]

variable [Fact (q ≠ 0)]

/-- A consequence of the column relations and determinant identities of `O_q(SL₂)`:
`∑_{k,l} J_kl u_ki u_lj = J_ij`. -/
theorem sum_capMatrix_mul (i j : Fin 2) :
    ∑ k : Fin 2, ∑ l : Fin 2,
        capMatrix q k l • (fundamentalMatrix q k i * fundamentalMatrix q l j) =
      algebraMap ℂ (OqSL2 q) (capMatrix q i j) := by
  have hq : q ≠ 0 := Fact.out
  rw [sum_capMatrix_mul_eq, Algebra.algebraMap_eq_smul_one]
  revert i j
  simp only [Fin.forall_fin_two, fundamentalMatrix_zero_zero, fundamentalMatrix_zero_one,
    fundamentalMatrix_one_zero, fundamentalMatrix_one_one, capMatrix_zero_zero,
    capMatrix_zero_one, capMatrix_one_zero, capMatrix_one_one]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [a_mul_c, sub_self, zero_smul]
  · rw [← b_mul_c, a_mul_d_sub_b_mul_c, one_smul]
  · rw [d_mul_a, smul_add, smul_smul, mul_inv_cancel₀ hq, one_smul, neg_smul]
    abel
  · rw [b_mul_d, sub_self, zero_smul]

attribute [local instance] Comodule.tensor Comodule.trivial

/-- The `q`-antisymmetric functional `e_i ⊗ e_j ↦ J_ij` as a comodule morphism from the tensor
square of the fundamental `O_q(SL₂)`-comodule to the trivial comodule. -/
noncomputable def capHom :
    letI := fundamentalComodule q
    Comodule.Hom ℂ (OqSL2 q) ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) ℂ :=
  letI := fundamentalComodule q
  { toLinearMap := capFunctional q
    map_coact := by
      refine TensorProduct.ext (Module.Basis.ext (Pi.basisFun ℂ (Fin 2)) fun i =>
        Module.Basis.ext (Pi.basisFun ℂ (Fin 2)) fun j => ?_)
      simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply]
      rw [(Pi.basisFun ℂ (Fin 2)).tensor_coact_basis_tmul_basis (Pi.basisFun ℂ (Fin 2)) i j,
        coefficientMatrix_fundamentalComodule q]
      simp only [Pi.basisFun_apply, Comodule.trivial_coact_apply, capFunctional_single, map_sum,
        TensorProduct.map_tmul, LinearMap.id_apply]
      apply (TensorProduct.lid ℂ (OqSL2 q)).injective
      simp only [map_sum, TensorProduct.lid_tmul]
      rw [sum_capMatrix_mul, Algebra.algebraMap_eq_smul_one] }

/-- The linear map underlying `capHom` is the `q`-antisymmetric functional. -/
@[simp]
theorem capHom_toLinearMap :
    letI := fundamentalComodule q
    (capHom q).toLinearMap = capFunctional q := by
  rw [capHom]

/-- `capHom` is the `q`-antisymmetric functional. -/
@[simp]
theorem capHom_apply (x : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :
    letI := fundamentalComodule q
    capHom q x = capFunctional q x := by
  rfl

end TauCeti.OqSL2
