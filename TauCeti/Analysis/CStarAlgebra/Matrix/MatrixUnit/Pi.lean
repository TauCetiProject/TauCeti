/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Analysis.CStarAlgebra.Matrix.MatrixUnit.Basic
import Mathlib.LinearAlgebra.Matrix.StdBasis
import TauCeti.Algebra.Matrix.Pi
import TauCeti.Algebra.Star.Pi
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Matrix units of a direct sum of matrix algebras

For a star algebra `A` over `ℂ`, an isomorphism `e : A ≃⋆ₐ[ℂ] ∀ i, CStarMatrix (m i) (m i) ℂ` with a
direct sum of matrix algebras gives matrix units in `A`, which form a linear basis. No norm on `A`
is needed.

## Main declarations

* `StarAlgEquiv.matrixUnitBasis`: the matrix units as a linear basis of `A`, with their product,
  adjoint and sum relations.
* `StarAlgEquiv.finrank_eq_sum_card_sq`: the dimension of `A` is the sum of the squares of the block
  sizes.
* `StarAlgEquiv.forall_mul_comm_iff_forall_subsingleton`: `A` is commutative exactly when every
  block has size at most one.
* `StarAlgEquiv.sum_card_le_card_of_injective`: if `A` embeds in `M_n(ℂ)`, then the block sizes add
  up to at most `n`, even if the embedding does not preserve the unit.

The last two follow from the statements for `Matrix` over more general coefficients,
`Matrix.forall_pi_mul_comm_iff_forall_subsingleton` and `Matrix.sum_card_le_card_of_injective`.
-/

public section

open Module

namespace StarAlgEquiv

section Blocks

-- Only the operations that `e` transports are used, not the norm of a C⋆-algebra.
variable {A : Type*} [NonUnitalNonAssocSemiring A] [Star A] [Module ℂ A]
  {ι : Type*} [Fintype ι] {m : ι → Type*} [∀ i, Fintype (m i)]
  (e : A ≃⋆ₐ[ℂ] ∀ i, CStarMatrix (m i) (m i) ℂ)

/-- The **matrix units** of a star algebra `A` with an isomorphism `e` to a direct sum of matrix
algebras, as a linear basis of `A`. The vector at `⟨i, p, q⟩` corresponds under `e` to the matrix
unit `e_{pq}` of the block `i` (`StarAlgEquiv.map_matrixUnitBasis_apply`). -/
noncomputable def matrixUnitBasis : Basis (Σ i, m i × m i) ℂ A :=
  (Pi.basis fun i ↦ (Matrix.stdBasis ℂ (m i) (m i)).map (CStarMatrix.ofMatrixₗ (R := ℂ))).map
    (e.symm : (∀ i, CStarMatrix (m i) (m i) ℂ) ≃⋆ₐ[ℂ] A).toLinearEquiv

section Apply

variable [DecidableEq ι] [∀ i, DecidableEq (m i)]

/-- The isomorphism `e` sends the matrix units of `A` to those of the blocks. -/
@[simp]
theorem map_matrixUnitBasis_apply (i : ι) (p q : m i) :
    e (matrixUnitBasis e ⟨i, p, q⟩) = Pi.single i (.matrixUnit p q) := by
  have h : CStarMatrix.ofMatrix (Matrix.single p q (1 : ℂ)) = .matrixUnit p q := by
    rw [← CStarMatrix.ofMatrix_symm_matrixUnit, Equiv.apply_symm_apply]
  simp only [matrixUnitBasis, Basis.map_apply, Pi.basis_apply, Matrix.stdBasis_eq_single,
    CStarMatrix.ofMatrixₗ_apply, h, AlgEquiv.coe_toLinearEquiv, StarAlgEquiv.coe_toAlgEquiv,
    StarAlgEquiv.apply_symm_apply]

/-- The matrix units of `A` are the images under `e.symm` of those of the blocks. -/
theorem matrixUnitBasis_apply (i : ι) (p q : m i) :
    matrixUnitBasis e ⟨i, p, q⟩ = e.symm (Pi.single i (.matrixUnit p q)) := by
  rw [← map_matrixUnitBasis_apply e, e.symm_apply_apply]

end Apply

/-- The coordinates in the basis of matrix units are the matrix entries. -/
@[simp]
theorem matrixUnitBasis_repr_apply (a : A) (i : ι) (p q : m i) :
    (matrixUnitBasis e).repr a ⟨i, p, q⟩ = e a i p q := by
  simp [matrixUnitBasis, Matrix.stdBasis]

/-- The adjoint of the matrix unit `e_{pq}` is `e_{qp}`. -/
@[simp]
theorem star_matrixUnitBasis_apply (i : ι) (p q : m i) :
    star (matrixUnitBasis e ⟨i, p, q⟩) = matrixUnitBasis e ⟨i, q, p⟩ := by
  classical
  apply EquivLike.injective e
  rw [map_star e]
  simp

/-- The product of the matrix units `e_{pq}` and `e_{qr}` of one block is `e_{pr}`. -/
@[simp]
theorem matrixUnitBasis_mul_matrixUnitBasis_same (i : ι) (p q r : m i) :
    matrixUnitBasis e ⟨i, p, q⟩ * matrixUnitBasis e ⟨i, q, r⟩ = matrixUnitBasis e ⟨i, p, r⟩ := by
  classical
  apply EquivLike.injective e
  simp [← Pi.single_mul]

/-- The product of the matrix units `e_{pq}` and `e_{q'r}` of one block is `0` for `q ≠ q'`. -/
@[simp]
theorem matrixUnitBasis_mul_matrixUnitBasis_of_ne (i : ι) (p : m i) {q q' : m i} (h : q ≠ q')
    (r : m i) : matrixUnitBasis e ⟨i, p, q⟩ * matrixUnitBasis e ⟨i, q', r⟩ = 0 := by
  classical
  apply EquivLike.injective e
  simp [← Pi.single_mul, h]

/-- The product of matrix units of different blocks is `0`. -/
@[simp]
theorem matrixUnitBasis_mul_matrixUnitBasis_of_fst_ne {x y : Σ i, m i × m i} (h : x.1 ≠ y.1) :
    matrixUnitBasis e x * matrixUnitBasis e y = 0 := by
  classical
  obtain ⟨i, p, q⟩ := x
  obtain ⟨j, r, s⟩ := y
  apply EquivLike.injective e
  ext k : 1
  obtain rfl | hk := eq_or_ne k i
  · simp [Pi.single_eq_of_ne h]
  · simp [Pi.single_eq_of_ne hk]

/-- The diagonal matrix units of the block `i` sum to the unit of this block. -/
theorem map_sum_matrixUnitBasis_diag [DecidableEq ι] [∀ i, DecidableEq (m i)] (i : ι) :
    e (∑ p, matrixUnitBasis e ⟨i, p, p⟩) = Pi.single i 1 := by
  rw [map_sum, ← CStarMatrix.sum_matrixUnit_self]
  simp only [map_matrixUnitBasis_apply]
  exact (map_sum (AddMonoidHom.single (fun i ↦ CStarMatrix (m i) (m i) ℂ) i) _ _).symm

/-- The diagonal matrix units of all blocks sum to the unit. -/
theorem map_sum_sum_matrixUnitBasis_diag [∀ i, DecidableEq (m i)] :
    e (∑ i, ∑ p, matrixUnitBasis e ⟨i, p, p⟩) = 1 := by
  classical
  rw [map_sum e, Finset.sum_congr rfl fun i _ ↦ map_sum_matrixUnitBasis_diag e i]
  exact Finset.univ_sum_single (1 : ∀ i, CStarMatrix (m i) (m i) ℂ)

include e

/-- **Dimension formula.** The dimension of a direct sum of matrix algebras is the sum of the
squares of the block sizes. -/
theorem finrank_eq_sum_card_sq : finrank ℂ A = ∑ i, Fintype.card (m i) ^ 2 := by
  rw [finrank_eq_card_basis (matrixUnitBasis e)]
  simp [sq]

omit [Fintype ι] in
/-- A direct sum of matrix algebras is commutative exactly when every block has size at most
one. -/
theorem forall_mul_comm_iff_forall_subsingleton :
    (∀ a b : A, a * b = b * a) ↔ ∀ i, Subsingleton (m i) := by
  let e' : A ≃⋆ₐ[ℂ] ∀ i, Matrix (m i) (m i) ℂ :=
    e.trans (.piCongrRight fun i ↦ CStarMatrix.ofMatrixStarAlgEquiv.symm)
  rw [← Matrix.forall_pi_mul_comm_iff_forall_subsingleton (R := ℂ)]
  exact ⟨fun h a b ↦ EquivLike.injective e'.symm (by rw [map_mul, map_mul, h]),
    fun h a b ↦ EquivLike.injective e' (by rw [map_mul, map_mul, h])⟩

/-- If a direct sum of matrix algebras embeds in `M_n(ℂ)`, then the block sizes add up to at most
`n`. The embedding need not preserve the unit or the adjoint. -/
theorem sum_card_le_card_of_injective {n : Type*} [Fintype n] (f : A →ₙₐ[ℂ] CStarMatrix n n ℂ)
    (hf : Function.Injective f) : ∑ i, Fintype.card (m i) ≤ Fintype.card n := by
  let e' : A ≃⋆ₐ[ℂ] ∀ i, Matrix (m i) (m i) ℂ :=
    e.trans (.piCongrRight fun i ↦ CStarMatrix.ofMatrixStarAlgEquiv.symm)
  let g : CStarMatrix n n ℂ ≃⋆ₐ[ℂ] Matrix n n ℂ := CStarMatrix.ofMatrixStarAlgEquiv.symm
  exact Matrix.sum_card_le_card_of_injective
    ((NonUnitalRingHomClass.toNonUnitalRingHom g).comp
      ((NonUnitalRingHomClass.toNonUnitalRingHom f).comp
        (NonUnitalRingHomClass.toNonUnitalRingHom e'.symm)))
    ((EquivLike.injective g).comp (hf.comp (EquivLike.injective e'.symm)))

end Blocks

end StarAlgEquiv
