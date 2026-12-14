/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
import TauCeti.LinearAlgebra.Matrix.Pfaffian.DividedPower

/-!
# The Pfaffian under congruence

For an alternating matrix `A` (that is, `Aᵀ = -A` with zero diagonal) and an arbitrary square
matrix `B` over a commutative ring, the Pfaffian transforms under congruence by the determinant:

`Pf (B * A * Bᵀ) = det B * Pf A`

(`Matrix.pfaffian_mul_mul_transpose`). Consequently a matrix of determinant one preserves the
Pfaffian of every alternating matrix, which is why `SL₂ₙ` acts on alternating forms by
isometries of the Pfaffian, and a matrix `h` with `h J hᵀ = r J` for an alternating `J` of size
`2n` and Pfaffian one has determinant `rⁿ` (`Matrix.det_eq_pow_of_mul_mul_transpose_eq_smul`).

The proof reads the Pfaffian off the top divided power of a two-form in an exterior algebra
(`TauCeti.ExteriorAlgebra.coe_evenDividedPowers_dpow_eq_pfaffian_smul_ιMulti`). Write `νᵢ` for
the generators of the exterior algebra of `R²ⁿ` and `μₖ = ∑ᵢ Bᵢₖ νᵢ`. The two-form with
coefficients `A` in the `μₖ` is the two-form with coefficients `B A Bᵀ` in the `νᵢ`
(`Matrix.sum_lt_mul_mul_transpose_apply_smul_mul`), so its top divided power is both
`Pf (B A Bᵀ) ν₁ ⋯ ν₂ₙ` and `Pf A μ₁ ⋯ μ₂ₙ = Pf A det B ν₁ ⋯ ν₂ₙ`. Divided powers in the exterior
algebra are only available when it has no `ℤ`-torsion, so the identity is first proved for
such coefficient rings and then transported from the polynomial ring over `ℤ` in the entries of
a generic matrix and a generic alternating matrix to every commutative ring.

## Main results

* `Matrix.sum_lt_mul_mul_transpose_apply_smul_mul`: a linear change of anticommuting generators
  transforms the coefficient matrix of a two-form by congruence.
* `Matrix.pfaffian_mul_mul_transpose`: `Pf (B * A * Bᵀ) = det B * Pf A` for alternating `A`.
* `Matrix.det_eq_pow_of_mul_mul_transpose_eq_smul`: a similitude `h J hᵀ = r J` of an alternating
  form `J` of size `2n` whose Pfaffian is a non-zero-divisor has `det h = rⁿ`.

## References

* H. E. Haber, *Notes on antisymmetric matrices and the pfaffian*, for
  `Pf (B A Bᵀ) = det B Pf A` and the Pfaffian as the coefficient of the top exterior power of a
  two-form.
-/

public section

open Finset

namespace Matrix

variable {α β R : Type*} [CommRing R]

/-- **Two-forms under a linear change of generators.** Let `ν` be anticommuting elements of
square zero in an `R`-algebra, such as the generators of an exterior algebra. The two-form with
alternating coefficient matrix `M` in the combinations `μₖ = ∑ᵢ Bᵢₖ νᵢ` is the two-form with
coefficient matrix `B * M * Bᵀ` in the `νᵢ`. The matrix `B` need not be square. -/
theorem sum_lt_mul_mul_transpose_apply_smul_mul [Fintype α] [LinearOrder α] [Fintype β]
    [LinearOrder β] {A : Type*} [Ring A] [Algebra R A] (B : Matrix β α R) (M : Matrix α α R)
    (hM : Mᵀ = -M) (hM₀ : ∀ i, M i i = 0) {ν : β → A}
    (hν : ∀ i j, ν i * ν j + ν j * ν i = 0) (hν₀ : ∀ i, ν i * ν i = 0) :
    ∑ p ∈ ({p | p.1 < p.2} : Finset (β × β)), (B * M * Bᵀ) p.1 p.2 • (ν p.1 * ν p.2) =
      ∑ p ∈ ({p | p.1 < p.2} : Finset (α × α)),
        M p.1 p.2 • ((∑ i, B i p.1 • ν i) * ∑ i, B i p.2 • ν i) := by
  -- `M = U - Uᵀ` for its strictly upper triangular part `U`.
  set U : Matrix α α R := of fun k l ↦ if k < l then M k l else 0
  have hU : B * M * Bᵀ = B * U * Bᵀ - (B * U * Bᵀ)ᵀ := by
    have : M = U - Uᵀ := ext_of_lt_of_transpose_eq_neg hM
      (by rw [transpose_sub, transpose_transpose, neg_sub]) hM₀ (fun i ↦ by simp [U])
      fun k l h ↦ by simp [U, h, h.not_gt, Function.swap]
    rw [this, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc, Matrix.mul_assoc]
  -- the entries of `B * U * Bᵀ`, as a sum over pairs of indices
  have hBUB (i j : β) :
      (B * U * Bᵀ) i j = ∑ kl : α × α, B i kl.1 * U kl.1 kl.2 * B j kl.2 := by
    simp_rw [Fintype.sum_prod_type, Matrix.mul_apply, transpose_apply, sum_mul]
    exact sum_comm
  symm
  calc _ = ∑ kl : α × α, U kl.1 kl.2 • ((∑ i, B i kl.1 • ν i) * ∑ i, B i kl.2 • ν i) := by
        rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp [U, ite_smul]
    _ = ∑ kl : α × α, ∑ ij : β × β,
          (B ij.1 kl.1 * U kl.1 kl.2 * B ij.2 kl.2) • (ν ij.1 * ν ij.2) := by
        refine sum_congr rfl fun kl _ ↦ ?_
        rw [Fintype.sum_prod_type, sum_mul_sum, smul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [smul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [smul_mul_smul, smul_smul]
        congr 1
        ring
    -- exchange the pairs `(k, l)` and `(i, j)`
    _ = ∑ ij : β × β, (B * U * Bᵀ) ij.1 ij.2 • (ν ij.1 * ν ij.2) := by
        rw [sum_comm]
        simp_rw [hBUB, sum_smul]
    _ = _ := by
        rw [TauCeti.sum_univ_prod_eq_sum_lt_add_swap _ fun i ↦ by simp [hν₀]]
        refine sum_congr rfl fun p _ ↦ ?_
        rw [Prod.fst_swap, Prod.snd_swap, eq_neg_of_add_eq_zero_left (hν p.2 p.1), smul_neg,
          ← sub_eq_add_neg, ← sub_smul, hU, Matrix.sub_apply, Matrix.transpose_apply]

open ExteriorAlgebra in
/-- The Pfaffian under congruence when the exterior algebra has divided powers, that is, when
`R` has no `ℤ`-torsion. -/
private theorem pfaffian_mul_mul_transpose_of_hasUniqueDiv [HasUniqueDiv R] {n : ℕ}
    (B A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (hA : Aᵀ = -A) (hA₀ : ∀ i, A i i = 0) :
    (B * A * Bᵀ).pfaffian = B.det * A.pfaffian := by
  set e := Pi.basisFun R (Fin (2 * n))
  -- the columns of `B`, as vectors in `R²ⁿ`
  set w : Fin (2 * n) → Fin (2 * n) → R := fun k ↦ ∑ i, B i k • e i
  have key := (sum_lt_mul_mul_transpose_apply_smul_mul B A hA hA₀ (ν := fun i ↦ ι R (e i))
    (fun i j ↦ ι_add_mul_swap _ _) fun i ↦ ι_sq_zero _).symm
  simp only [← map_smul, ← map_sum] at key
  have hmem : ∑ p ∈ ({p | p.1 < p.2} : Finset (Fin (2 * n) × Fin (2 * n))),
      A p.1 p.2 • (ι R (w p.1) * ι R (w p.2)) ∈
        CliffordAlgebra.even (0 : QuadraticForm R (Fin (2 * n) → R)) :=
    Subalgebra.sum_mem _ fun p _ ↦ Subalgebra.smul_mem _ (by
      rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule]
      exact CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero _ _ _) _
  -- the top divided power of the two-form, computed in the `w` and in the `e`
  have h₁ := TauCeti.ExteriorAlgebra.coe_evenDividedPowers_dpow_eq_pfaffian_smul_ιMulti w A
    (u := ⟨_, hmem⟩) rfl
  have h₂ := TauCeti.ExteriorAlgebra.coe_evenDividedPowers_dpow_eq_pfaffian_smul_ιMulti e
    (B * A * Bᵀ) (u := ⟨_, hmem⟩) key
  -- read off the coefficients of the volume element `ι e₀ ⋯ ι e₂ₙ₋₁`
  have h₃ := congrArg (liftAlternating
    (Pi.single (2 * n) e.det : ∀ i, (Fin (2 * n) → R) [⋀^Fin i]→ₗ[R] R)) (h₂.symm.trans h₁)
  have hw : Matrix.of w = Bᵀ := by
    ext k i
    simp [w, e, Pi.single_apply]
  simp only [map_smul, liftAlternating_apply_ιMulti, Pi.single_eq_same, Module.Basis.det_self,
    smul_eq_mul, mul_one, e, Pi.basisFun_det_apply, hw, det_transpose] at h₃
  rw [h₃, mul_comm]

/-- The Pfaffian under congruence for matrices indexed by `Fin (2 * n)`, transported from the
generic case over a polynomial ring over `ℤ`. -/
private theorem pfaffian_mul_mul_transpose_fin {n : ℕ}
    (B A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (hA : Aᵀ = -A) (hA₀ : ∀ i, A i i = 0) :
    (B * A * Bᵀ).pfaffian = B.det * A.pfaffian := by
  let σ := (Fin (2 * n) × Fin (2 * n)) ⊕ {p : Fin (2 * n) × Fin (2 * n) // p.1 < p.2}
  -- a generic matrix and a generic alternating matrix
  let B' : Matrix (Fin (2 * n)) (Fin (2 * n)) (MvPolynomial σ ℤ) :=
    of fun i j ↦ MvPolynomial.X (.inl (i, j))
  let A' : Matrix (Fin (2 * n)) (Fin (2 * n)) (MvPolynomial σ ℤ) :=
    ofStrictUpper fun p ↦ MvPolynomial.X (.inr p)
  let φ : MvPolynomial σ ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    (Sum.elim (fun p ↦ B p.1 p.2) fun p ↦ A p.val.1 p.val.2)
  have hB : B'.map φ = B := by ext; simp [B', φ]
  have hA' : A'.map φ = A := ext_of_lt_of_transpose_eq_neg
    (transpose_map_of_transpose_eq_neg φ (transpose_ofStrictUpper _)) hA (fun i ↦ by simp [A'])
    hA₀ fun i j h ↦ by simp [A', φ, ofStrictUpper_apply, h]
  -- transport the identity for the generic matrices along `φ`
  rw [← hB, ← hA', ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, pfaffian_map,
    pfaffian_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_mul,
    pfaffian_mul_mul_transpose_of_hasUniqueDiv B' A' (transpose_ofStrictUpper _)
      (ofStrictUpper_apply_diag _)]

/-- **The Pfaffian under congruence**: for an alternating matrix `A` (with `Aᵀ = -A` and zero
diagonal) and any square matrix `B`, `Pf (B * A * Bᵀ) = det B * Pf A`. -/
theorem pfaffian_mul_mul_transpose [Fintype α] [LinearOrder α] (B A : Matrix α α R)
    (hA : Aᵀ = -A) (hA₀ : ∀ i, A i i = 0) :
    (B * A * Bᵀ).pfaffian = B.det * A.pfaffian := by
  rcases Nat.even_or_odd (Fintype.card α) with ⟨n, hn⟩ | h
  · let e : Fin (2 * n) ≃o α := Fintype.orderIsoFinOfCardEq α (by omega)
    have h := pfaffian_mul_mul_transpose_fin (B.submatrix e e) (A.submatrix e e)
      (by rw [transpose_submatrix, hA, submatrix_neg, Pi.neg_apply, Pi.neg_apply]) fun i ↦ hA₀ _
    have h₁ : B.submatrix e e * A.submatrix e e = (B * A).submatrix e e :=
      submatrix_mul_equiv B A e e.toEquiv e
    have h₂ : (B * A).submatrix e e * Bᵀ.submatrix e e = (B * A * Bᵀ).submatrix e e :=
      submatrix_mul_equiv (B * A) Bᵀ e e.toEquiv e
    have h₃ : (B.submatrix e e).det = B.det := det_submatrix_equiv_self e.toEquiv B
    rwa [transpose_submatrix, h₁, h₂, h₃, pfaffian_submatrix_orderIso,
      pfaffian_submatrix_orderIso] at h
  · simp [pfaffian_eq_zero_of_odd_card _ h]

/-- **Similitudes of an alternating form have determinant a power of the multiplier**: if `J` is
alternating of size `2n` with Pfaffian a non-zero-divisor (for instance `Pf J = 1`) and
`h J hᵀ = r J`, then `det h = rⁿ`. -/
theorem det_eq_pow_of_mul_mul_transpose_eq_smul [Fintype α] [LinearOrder α] {h J : Matrix α α R}
    {r : R} (hJ : Jᵀ = -J) (hJ₀ : ∀ i, J i i = 0) (hPf : J.pfaffian ∈ nonZeroDivisors R)
    (hh : h * J * hᵀ = r • J) : h.det = r ^ (Fintype.card α / 2) := by
  have h₁ := congrArg pfaffian hh
  rw [pfaffian_mul_mul_transpose _ _ hJ hJ₀, pfaffian_smul] at h₁
  rw [← sub_eq_zero]
  exact mem_nonZeroDivisors_iff_right.mp hPf _ (by rw [sub_mul, h₁, sub_self])

end Matrix
