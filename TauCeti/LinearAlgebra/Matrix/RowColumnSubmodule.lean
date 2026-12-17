/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Pi

/-!
# Matrices with prescribed row and column subspaces

The matrices whose columns lie in `S` and whose rows lie in `T` form a submodule over a
semiring. Over a field, if the column index type is finite, this submodule is linearly
equivalent to `S ⊗[K] T`. The equivalence uses the coordinates of the rows in a basis of
`T`. It applies to the row and column conditions in the complete bipartite Tanner code.

## Main results

* `Submodule.rowColumnSubmodule`: the submodule given by the row and column conditions.
* `Submodule.tensorProductRowColumnEquiv`: the linear equivalence from the tensor product.
* `Submodule.finrank_rowColumnSubmodule`: the finite-rank formula for this submodule.

## References

* `TensorProduct.equivFinsuppOfBasisRight` expresses a tensor in a basis of its right factor.
* `Module.Basis.sum_repr` reconstructs a row from its basis coordinates.
* `Module.finrank_tensorProduct` gives the finite rank of the tensor product.
-/

public section

open Module
open scoped BigOperators TensorProduct

namespace Submodule

variable {K m n : Type*}

section Semiring

variable [Semiring K]

/-- The submodule of matrices with columns in `S` and rows in `T`. -/
def rowColumnSubmodule (S : Submodule K (m → K)) (T : Submodule K (n → K)) :
    Submodule K (Matrix m n K) where
  carrier := {A | (∀ j, (fun i => A i j) ∈ S) ∧ ∀ i, A i ∈ T}
  add_mem' := by
    rintro A B ⟨hAc, hAr⟩ ⟨hBc, hBr⟩
    exact ⟨fun j => S.add_mem (hAc j) (hBc j), fun i => T.add_mem (hAr i) (hBr i)⟩
  zero_mem' := ⟨fun _ => S.zero_mem, fun _ => T.zero_mem⟩
  smul_mem' := by
    rintro c A ⟨hc, hr⟩
    exact ⟨fun j => S.smul_mem c (hc j), fun i => T.smul_mem c (hr i)⟩

/-- Membership means that every column lies in `S` and every row lies in `T`. -/
@[simp] theorem mem_rowColumnSubmodule_iff
    (S : Submodule K (m → K)) (T : Submodule K (n → K)) (A : Matrix m n K) :
    A ∈ S.rowColumnSubmodule T ↔ (∀ j, (fun i => A i j) ∈ S) ∧ ∀ i, A i ∈ T :=
  Iff.rfl

end Semiring

variable [Field K]

/-- Assemble a matrix from its row basis and its columns of row coordinates. -/
private noncomputable def rowColumnBasisMap {ι : Type*} [Fintype ι]
    (S : Submodule K (m → K)) {T : Submodule K (n → K)} (b : Basis ι K T) :
    (ι → S) →ₗ[K] rowColumnSubmodule S T where
  toFun f := by
    refine ⟨Matrix.of (fun i j => ∑ k, (f k).val i * (b k).val j), ?_⟩
    rw [mem_rowColumnSubmodule_iff]
    constructor
    · intro j
      have h : (fun i => ∑ k, (f k).val i * (b k).val j) =
          ∑ k, (b k).val j • (f k).val := by
        funext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      -- Reduce Matrix.of under the column function before rewriting that function.
      change (fun i => ∑ k, (f k).val i * (b k).val j) ∈ S
      rw [h]
      exact S.sum_mem (fun k _ => S.smul_mem _ (f k).property)
    · intro i
      have h : (fun j => ∑ k, (f k).val i * (b k).val j) =
          ∑ k, (f k).val i • (b k).val := by
        funext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      -- Reduce the partial application of Matrix.of to the row function.
      change (fun j => ∑ k, (f k).val i * (b k).val j) ∈ T
      rw [h]
      exact T.sum_mem (fun k _ => T.smul_mem _ (b k).property)
  map_add' f g := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    -- Reduce the constructor of this map and pointwise addition to their entries.
    change (∑ k, ((f k).val i + (g k).val i) * (b k).val j) =
      (∑ k, (f k).val i * (b k).val j) + ∑ k, (g k).val i * (b k).val j
    simp only [add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    -- Reduce the constructor of this map and pointwise scalar action to their entries.
    change (∑ k, (c * (f k).val i) * (b k).val j) =
      c * ∑ k, (f k).val i * (b k).val j
    rw [Finset.mul_sum]
    simp only [mul_assoc]

/-- An entry of the assembled matrix is the corresponding row basis sum. -/
private theorem rowColumnBasisMap_apply {ι : Type*} [Fintype ι]
    (S : Submodule K (m → K)) {T : Submodule K (n → K)} (b : Basis ι K T)
    (f : ι → S) (i : m) (j : n) :
    (rowColumnBasisMap S b f).val i j = ∑ k, (f k).val i * (b k).val j :=
  rfl

/-- Each constrained matrix has a unique family of columns of row coordinates. -/
private theorem rowColumnBasisMap_bijective {ι : Type*} [Fintype ι] [Finite n]
    (S : Submodule K (m → K)) {T : Submodule K (n → K)} (b : Basis ι K T) :
    Function.Bijective (rowColumnBasisMap S b) := by
  classical
  cases nonempty_fintype n
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    funext k
    apply Subtype.ext
    funext i
    have hrow : ∑ l, (f l).val i • b l = 0 := by
      apply Subtype.ext
      funext j
      have hj := congrArg (fun A : rowColumnSubmodule S T => A.val i j) hf
      have hzero : (0 : Matrix m n K) i j = 0 := rfl
      simpa only [rowColumnBasisMap_apply, Submodule.coe_sum, Submodule.coe_smul,
        Submodule.coe_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, hzero] using hj
    exact Fintype.linearIndependent_iff.mp b.linearIndependent _ hrow k
  · intro A
    have hA := (mem_rowColumnSubmodule_iff S T A.val).mp A.property
    choose ψ hψ using fun k => LinearMap.exists_extend (b.coord k)
    have hcoord (k : ι) (i : m) : ψ k (A.val i) = b.repr ⟨A.val i, hA.right i⟩ k :=
      congrArg (fun g : T →ₗ[K] K => g ⟨A.val i, hA.right i⟩) (hψ k)
    have hmem (k : ι) : (fun i => ψ k (A.val i)) ∈ S := by
      have heq : (fun i => ψ k (A.val i)) =
          ∑ j, ψ k (fun l => if j = l then 1 else 0) • (fun i => A.val i j) := by
        funext i
        rw [LinearMap.pi_apply_eq_sum_univ (ψ k) (A.val i)]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [heq]
      exact S.sum_mem (fun j _ => S.smul_mem _ (hA.left j))
    refine ⟨fun k => ⟨fun i => ψ k (A.val i), hmem k⟩, ?_⟩
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    rw [rowColumnBasisMap_apply]
    have hsum := congrArg (fun v : T => v.val j) (b.sum_repr ⟨A.val i, hA.right i⟩)
    simpa only [hcoord, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] using hsum

/-- The tensor product of `S` and `T` is linearly equivalent to the constrained matrix space. -/
noncomputable def tensorProductRowColumnEquiv [Finite n]
    (S : Submodule K (m → K)) (T : Submodule K (n → K)) :
    (S ⊗[K] T) ≃ₗ[K] rowColumnSubmodule S T := by
  classical
  letI : Fintype n := Fintype.ofFinite n
  let b := finBasis K T
  exact (TensorProduct.equivFinsuppOfBasisRight b).trans
    ((Finsupp.linearEquivFunOnFinite K S _).trans
      (LinearEquiv.ofBijective (rowColumnBasisMap S b) (rowColumnBasisMap_bijective S b)))

/-- The entry of the matrix of a pure tensor is the product of the two vector entries. -/
@[simp] theorem tensorProductRowColumnEquiv_tmul_apply [Finite n]
    (S : Submodule K (m → K)) (T : Submodule K (n → K))
    (s : S) (t : T) (i : m) (j : n) :
    (S.tensorProductRowColumnEquiv T (s ⊗ₜ[K] t)).val i j = s.val i * t.val j := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  let b := finBasis K T
  -- Reduce the composition to the basis map on the right-factor coordinates.
  change (rowColumnBasisMap S b
    (fun k => (TensorProduct.equivFinsuppOfBasisRight b (s ⊗ₜ[K] t)) k)).val i j =
      s.val i * t.val j
  have hcoeff (k : _) :
      (TensorProduct.equivFinsuppOfBasisRight b (s ⊗ₜ[K] t)) k = b.repr t k • s := by
    simp
  rw [rowColumnBasisMap_apply]
  have hsum : (∑ k, b.repr t k * (b k).val j) = t.val j := by
    have h := congrArg (fun v : T => v.val j) (b.sum_repr t)
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] using h
  calc
    _ = ∑ k, s.val i * (b.repr t k * (b k).val j) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hcoeff]
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      ac_rfl
    _ = s.val i * t.val j := by rw [← Finset.mul_sum, hsum]

/-- The finite rank of the constrained matrix space is the product of the two finite ranks. -/
theorem finrank_rowColumnSubmodule [Finite n]
    (S : Submodule K (m → K)) (T : Submodule K (n → K)) :
    finrank K (rowColumnSubmodule S T) = finrank K S * finrank K T :=
  (tensorProductRowColumnEquiv S T).finrank_eq.symm.trans Module.finrank_tensorProduct

end Submodule
