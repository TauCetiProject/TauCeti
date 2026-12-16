/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Pi

/-!
# Matrices with prescribed row and column subspaces

The matrices whose columns lie in `S` and whose rows lie in `T` form a subspace.
If the column index type is finite, this subspace is linearly equivalent to `S ⊗[K] T`.
The equivalence uses the coordinates of the rows in a basis of `T`.

## Main results

* `Matrix.rowColumnSubmodule`: the subspace given by the row and column conditions.
* `Matrix.tensorProductRowColumnEquiv`: the linear equivalence from the tensor product.
* `Matrix.finrank_rowColumnSubmodule`: the dimension formula for this subspace.

## References

* `Module.Basis.sum_repr` gives the expansion of a vector in a finite basis.
-/

public section

open Module
open scoped BigOperators TensorProduct

namespace Matrix

variable {K m n : Type*} [Field K]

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

/-- Assemble a matrix from its row basis and its columns of row coordinates. -/
private noncomputable def rowColumnBasisMap {ι : Type*} [Fintype ι]
    (S : Submodule K (m → K)) {T : Submodule K (n → K)} (b : Basis ι K T) :
    (ι → S) →ₗ[K] rowColumnSubmodule S T where
  toFun f := by
    refine ⟨Matrix.of (fun i j => ∑ k, (f k).val i * (b k).val j), ?_⟩
    refine ⟨fun j => ?_, fun i => ?_⟩
    · change (fun i => ∑ k, (f k).val i * (b k).val j) ∈ S
      rw [show (fun i => ∑ k, (f k).val i * (b k).val j) =
          ∑ k, (b k).val j • (f k).val by
        funext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]]
      exact S.sum_mem (fun k _ => S.smul_mem _ (f k).property)
    · change (fun j => ∑ k, (f k).val i * (b k).val j) ∈ T
      rw [show (fun j => ∑ k, (f k).val i * (b k).val j) =
          ∑ k, (f k).val i • (b k).val by
        funext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
      exact T.sum_mem (fun k _ => T.smul_mem _ (b k).property)
  map_add' f g := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change (∑ k, ((f k).val i + (g k).val i) * (b k).val j) =
      (∑ k, (f k).val i * (b k).val j) + ∑ k, (g k).val i * (b k).val j
    simp only [add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change (∑ k, (c * (f k).val i) * (b k).val j) =
      c * ∑ k, (f k).val i * (b k).val j
    rw [Finset.mul_sum]
    simp only [mul_assoc]

/-- Each constrained matrix has a unique family of columns of row coordinates. -/
private theorem rowColumnBasisMap_bijective {ι : Type*} [Fintype ι] [Fintype n]
    (S : Submodule K (m → K)) {T : Submodule K (n → K)} (b : Basis ι K T) :
    Function.Bijective (rowColumnBasisMap S b) := by
  classical
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    funext k
    apply Subtype.ext
    funext i
    have hrow : ∑ l, (f l).val i • b l = 0 := by
      apply Subtype.ext
      have hj (j : n) := congrArg (fun A : rowColumnSubmodule S T => A.val i j) hf
      funext j
      have hj' : (∑ l, (f l).val i * (b l).val j) = 0 := hj j
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hj'
    exact Fintype.linearIndependent_iff.mp b.linearIndependent _ hrow k
  · intro A
    have hA : (∀ j, (fun i => A.val i j) ∈ S) ∧ ∀ i, A.val i ∈ T := A.property
    choose ψ hψ using fun k => LinearMap.exists_extend (b.coord k)
    have hcoord (k : ι) (i : m) : ψ k (A.val i) = b.repr ⟨A.val i, hA.2 i⟩ k :=
      congrArg (fun g : T →ₗ[K] K => g ⟨A.val i, hA.2 i⟩) (hψ k)
    have hmem (k : ι) : (fun i => ψ k (A.val i)) ∈ S := by
      have heq : (fun i => ψ k (A.val i)) =
          ∑ j, ψ k (fun l => if j = l then 1 else 0) • (fun i => A.val i j) := by
        funext i
        rw [LinearMap.pi_apply_eq_sum_univ (ψ k) (A.val i)]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [heq]
      exact S.sum_mem (fun j _ => S.smul_mem _ (hA.1 j))
    refine ⟨fun k => ⟨fun i => ψ k (A.val i), hmem k⟩, ?_⟩
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change (∑ k, ψ k (A.val i) * (b k).val j) = A.val i j
    simp only [hcoord]
    have hsum := congrArg (fun v : T => v.val j) (b.sum_repr ⟨A.val i, hA.2 i⟩)
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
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

/-- The dimension of the constrained matrix space is the product of the two dimensions. -/
theorem finrank_rowColumnSubmodule [Finite n]
    (S : Submodule K (m → K)) (T : Submodule K (n → K)) :
    finrank K (rowColumnSubmodule S T) = finrank K S * finrank K T :=
  (tensorProductRowColumnEquiv S T).finrank_eq.symm.trans Module.finrank_tensorProduct

end Matrix
