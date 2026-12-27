/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Permutation

/-!
# The Pfaffian as the diagonal of a multilinear map

On skew-symmetric matrices of size `2 k` the Pfaffian is a homogeneous polynomial of degree `k`.
This file writes it as the diagonal of a multilinear map: for matrices indexed by a finite linear
order `α` with `2 k` elements, listed increasingly as `e : Fin (2 * k) ≃o α`, the map

`(A₁, …, A_k) ↦ ∑ σ, sign σ * ∏ j, A_j (e (σ (2 j))) (e (σ (2 j + 1)))`

(`Matrix.pfaffianPolarization`), a sum over the permutations of `Fin (2 * k)`, is symmetric
(`Matrix.pfaffianPolarization_comp_perm`), and its value at `(A, …, A)` for `Aᵀ = -A` is
`2 ^ k * k!` times the Pfaffian of `A` (`Matrix.pfaffianPolarization_apply_const`). This holds over
every commutative ring.
-/

public section

open Equiv Finset TauCeti
open scoped Nat

namespace Matrix

variable {α R : Type*} [Fintype α] [LinearOrder α] [CommRing R] {k : ℕ}

variable (R) in
/-- The multilinear map `(A₁, …, A_k) ↦ ∑ σ, sign σ * ∏ j, A_j (e (σ (2 j))) (e (σ (2 j + 1)))` of
matrices indexed by a finite linear order with `2 k` elements, listed increasingly by `e`. Its value
at `(A, …, A)` for `Aᵀ = -A` is `2 ^ k * k!` times the Pfaffian of `A`
(`Matrix.pfaffianPolarization_apply_const`). -/
def pfaffianPolarization (h : Fintype.card α = 2 * k) :
    MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ Matrix α α R) R :=
  ∑ σ : Perm (Fin (2 * k)), ((σ.sign : ℤ) : R) •
    (MultilinearMap.mkPiAlgebra R (Fin k) R).compLinearMap fun j ↦ entryLinearMap R R
      (Fintype.orderIsoFinOfCardEq α h (σ (finSumFinInterleaveEquiv k (.inl j))))
      (Fintype.orderIsoFinOfCardEq α h (σ (finSumFinInterleaveEquiv k (.inr j))))

theorem pfaffianPolarization_apply (h : Fintype.card α = 2 * k) (A : Fin k → Matrix α α R) :
    pfaffianPolarization R h A = ∑ σ : Perm (Fin (2 * k)), ((σ.sign : ℤ) : R) *
      ∏ j, A j (Fintype.orderIsoFinOfCardEq α h (σ (finSumFinInterleaveEquiv k (.inl j))))
        (Fintype.orderIsoFinOfCardEq α h (σ (finSumFinInterleaveEquiv k (.inr j)))) := by
  simp [pfaffianPolarization]

/-- The map `Matrix.pfaffianPolarization` is symmetric: a permutation of the `k` matrices permutes
the pairs of positions `(2 j, 2 j + 1)`, which is an even permutation of the `2 k` positions. -/
theorem pfaffianPolarization_comp_perm (h : Fintype.card α = 2 * k) (A : Fin k → Matrix α α R)
    (τ : Perm (Fin k)) : pfaffianPolarization R h (A ∘ τ) = pfaffianPolarization R h A := by
  rw [pfaffianPolarization_apply, pfaffianPolarization_apply]
  let π : Perm (Fin (2 * k)) := (finSumFinInterleaveEquiv k).permCongr (Perm.sumCongr τ τ)
  have hπ : π.sign = 1 := by
    rw [Perm.sign_permCongr, Perm.sign_sumCongr, Int.units_mul_self]
  refine Fintype.sum_equiv (Equiv.mulRight π⁻¹) _ _ fun σ ↦ ?_
  rw [Equiv.coe_mulRight, Perm.sign_mul, Perm.sign_inv, hπ, mul_one]
  congr 1
  refine Fintype.prod_equiv τ _ _ fun j ↦ ?_
  have hl : π⁻¹ (finSumFinInterleaveEquiv k (.inl (τ j))) = finSumFinInterleaveEquiv k (.inl j) :=
    Perm.inv_eq_iff_eq.2 (by simp [π])
  have hr : π⁻¹ (finSumFinInterleaveEquiv k (.inr (τ j))) = finSumFinInterleaveEquiv k (.inr j) :=
    Perm.inv_eq_iff_eq.2 (by simp [π])
  rw [Perm.mul_apply, Perm.mul_apply, hl, hr, Function.comp_apply]

/-- The value of `Matrix.pfaffianPolarization` at `(A, …, A)` for a skew-symmetric matrix `A` is
`2 ^ k * k!` times the Pfaffian of `A`. -/
theorem pfaffianPolarization_apply_const (h : Fintype.card α = 2 * k) {A : Matrix α α R}
    (hA : Aᵀ = -A) :
    pfaffianPolarization R h (fun _ ↦ A) = 2 ^ k * k ! * A.pfaffian := by
  let e : Fin (2 * k) ≃o α := Fintype.orderIsoFinOfCardEq α h
  have he : (A.submatrix e e)ᵀ = -A.submatrix e e := by
    ext i j
    simpa using congrFun₂ hA (e i) (e j)
  rw [pfaffianPolarization_apply, ← pfaffian_submatrix_orderIso A e]
  exact sum_sign_mul_prod_eq_two_pow_mul_factorial_mul_pfaffian he

end Matrix
