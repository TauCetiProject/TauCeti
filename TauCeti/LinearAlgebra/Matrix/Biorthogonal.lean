/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic

/-!
# Completeness of biorthogonal families

Let `φ` and `ψ` be families of functions on a finite type `n`, indexed by a type with as many
members. Then `φ` and `ψ` are biorthogonal, `∑ z, φ j z * ψ l z = δ j l`, exactly when they are
complete, `∑ j, φ j w * ψ j z = δ w z`. Both say that the matrices with these rows are inverse to
each other, up to a transpose. If in addition the functions `ψ j` are eigenvectors of a matrix `A`,
the entries of the powers of `A` are sums over the family.

## Main results

* `TauCeti.sum_mul_eq_ite_iff_of_card_eq`: biorthogonality is equivalent to completeness.
* `TauCeti.sum_sum_mul_mul_sum_mul_mul_eq_sum`: the pairing of combinations of two families that are
  biorthogonal for a weight is the dot product of the coefficients.
* `TauCeti.pow_apply_eq_sum_of_mulVec_eq_smul`: the expansion of the entries of `A ^ t` in a
  complete family of eigenvectors.
-/

public section

open Matrix

namespace TauCeti

/-- **Biorthogonal families of full size are complete, and conversely.** For families `φ` and `ψ`
of functions on `n`, indexed by a type `m` with as many members, `∑ z, φ j z * ψ l z` is `1` for
`j = l` and `0` otherwise exactly when `∑ j, φ j w * ψ j z` is `1` for `w = z` and `0`
otherwise. -/
theorem sum_mul_eq_ite_iff_of_card_eq {R m n : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (hmn : Fintype.card m = Fintype.card n) {φ ψ : m → n → R} :
    (∀ j l, ∑ z, φ j z * ψ l z = if j = l then 1 else 0) ↔
      ∀ w z, ∑ j, φ j w * ψ j z = if w = z then 1 else 0 := by
  have h₁ : (of φ * (of ψ)ᵀ = 1) ↔ ∀ j l, ∑ z, φ j z * ψ l z = if j = l then 1 else 0 := by
    simp [← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]
  have h₂ : ((of ψ)ᵀ * of φ = 1) ↔ ∀ w z, ∑ j, φ j w * ψ j z = if w = z then 1 else 0 := by
    rw [forall_comm]
    simp [← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm]
  rw [← h₁, ← h₂]
  exact mul_eq_one_comm_of_card_eq _ _ _ hmn

/-- **Parseval's identity for biorthogonal families.** If the families `f` and `g` of functions on
`n` are biorthogonal for the weight `w`, the weighted pairing of `∑ i, a i * f i` and
`∑ j, b j * g j` is the dot product `∑ j, a j * b j` of the coefficients. For `f = g` this is the
inner product of two combinations of an orthonormal family. -/
theorem sum_sum_mul_mul_sum_mul_mul_eq_sum {R ι n : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] [Fintype n] {f g : ι → n → R} {w : n → R}
    (h : ∀ i j, ∑ x, f i x * g j x * w x = if i = j then 1 else 0) (a b : ι → R) :
    ∑ x, (∑ i, a i * f i x) * (∑ j, b j * g j x) * w x = ∑ j, a j * b j := by
  calc ∑ x, (∑ i, a i * f i x) * (∑ j, b j * g j x) * w x
      = ∑ x, ∑ i, ∑ j, a i * b j * (f i x * g j x * w x) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i, ∑ j, a i * b j * ∑ x, f i x * g j x * w x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = ∑ j, a j * b j := by simp [h]

/-- **Expansion of the powers of a matrix in eigenvectors.** Let `ψ j` be eigenvectors of `A` with
eigenvalues `μ j`, and let `φ` complete them, `∑ j, ψ j w * φ j z = δ w z`. Then the entries of
`A ^ t` are `∑ j, μ j ^ t * ψ j x * φ j z`. -/
theorem pow_apply_eq_sum_of_mulVec_eq_smul {R ι n : Type*} [CommSemiring R] [Fintype ι] [Fintype n]
    [DecidableEq n] {A : Matrix n n R} {μ : ι → R} {φ ψ : ι → n → R}
    (heig : ∀ j, A *ᵥ ψ j = μ j • ψ j)
    (hcompl : ∀ w z, ∑ j, ψ j w * φ j z = if w = z then 1 else 0) (t : ℕ) (x z : n) :
    (A ^ t) x z = ∑ j, μ j ^ t * ψ j x * φ j z := by
  calc (A ^ t) x z = ∑ w, (A ^ t) x w * ∑ j, ψ j w * φ j z := by simp [hcompl]
    _ = ∑ j, ((A ^ t) *ᵥ ψ j) x * φ j z := by
        simp only [mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = _ := by simp only [pow_mulVec_eq_pow_smul (heig _) t, Pi.smul_apply, smul_eq_mul]

end TauCeti
