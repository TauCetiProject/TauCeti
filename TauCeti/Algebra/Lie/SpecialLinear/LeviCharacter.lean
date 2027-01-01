/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.Algebra.Lie.Filtration.LeviCharacter
public import TauCeti.Algebra.Lie.GeneralLinear.Basic
import TauCeti.Algebra.Lie.SpecialLinear.Diagonal

/-!
# Characters of the diagonal matrices in `sl n`

A family `b` of elements of an `R`-module `A` defines the linear map `x ↦ ∑ᵢ xᵢᵢ bᵢ` on the
trace-zero matrices (`TauCeti.slDiagonalMap`). It is a character of the trace-zero diagonal
matrices, extended by zero to the matrices with zero diagonal. If `R` has no additive torsion and
`m + 1` is invertible in `R`, it is a Levi character (`TauCeti.IsLeviCharacter`) for the trace-zero
part of `diag (0, -1, …, -m)`, for which the strictly lower triangular matrices have negative weight
(`TauCeti.isLeviCharacter_slDiagonalMap`).

## Main definitions

* `TauCeti.slDiagonalMap`: the linear map `x ↦ ∑ᵢ xᵢᵢ bᵢ` on the trace-zero matrices.

## Main results

* `TauCeti.slDiagonalMap_slProjection_single`: if `∑ᵢ bᵢ = 0`, then `slDiagonalMap` takes the value
  `bᵢ` on the trace-zero part of the matrix unit `Eᵢᵢ`.
* `TauCeti.isLeviCharacter_slDiagonalMap`: if `R` has no additive torsion, then `slDiagonalMap`
  is a Levi character for the trace-zero part of `diag (0, -1, …, -m)`.
-/

public section

noncomputable section

open Finset Matrix LieAlgebra LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

section DiagonalMap

variable (R : Type*) [CommRing R] {n A : Type*} [Fintype n] [DecidableEq n]

/-- The linear map `x ↦ ∑ᵢ xᵢᵢ bᵢ` on the trace-zero matrices. -/
def slDiagonalMap [AddCommMonoid A] [Module R A] (b : n → A) : sl n R →ₗ[R] A :=
  Fintype.linearCombination R b ∘ₗ diagLinearMap n R R ∘ₗ (sl n R).incl.toLinearMap

variable {R}

/-- The value of `slDiagonalMap` on a trace-zero matrix. -/
@[simp]
theorem slDiagonalMap_apply [AddCommMonoid A] [Module R A] (b : n → A) (x : sl n R) :
    slDiagonalMap R b x = ∑ i, (x : Matrix n n R) i i • b i := by
  simp [slDiagonalMap, Fintype.linearCombination_apply]

/-- If the `bᵢ` have sum zero, then `slDiagonalMap` takes the value `bᵢ` on the trace-zero part of
the matrix unit `Eᵢᵢ`. -/
theorem slDiagonalMap_slProjection_single [AddCommGroup A] [Module R A]
    [Invertible (Fintype.card n : R)] {b : n → A} (hb : ∑ i, b i = 0) (i : n) :
    slDiagonalMap R b (slProjection R n (single i i 1)) = b i := by
  simp [sub_smul, sum_sub_distrib, ← smul_sum, hb, single_apply]

end DiagonalMap

variable {R A : Type*} [CommRing R] [AddCommMonoid A] [Module R A] {m : ℕ}
  [Invertible (Fintype.card (Fin (m + 1)) : R)]

/-- The entries of the bracket with the trace-zero part of `diag (0, -1, -2, …)`. -/
private theorem coe_lie_slProjection_diagonal_apply (x : sl (Fin (m + 1)) R) (i j : Fin (m + 1)) :
    ((⁅slProjection R (Fin (m + 1)) (diagonal fun i ↦ -(i.val : R)), x⁆ : sl (Fin (m + 1)) R) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) R) i j =
        ((j.val : R) - i.val) * (x : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i j := by
  rw [lie_apply_of_mem_specialLinearDiagonal]
  · simp [neg_add_eq_sub]
  · rw [mem_specialLinearDiagonal_iff, coe_slProjection]
    exact (isDiag_diagonal _).sub (isDiag_one.smul _)

/-- If `R` has no additive torsion, then `x ↦ ∑ᵢ xᵢᵢ bᵢ` is a Levi character for the trace-zero part
`h` of `diag (0, -1, …, -m)`: it vanishes on the image of `ad h` and on the commutators of the
centralizer of `h`, which consists of the diagonal matrices. -/
theorem isLeviCharacter_slDiagonalMap [HasUniqueDiv R] (b : Fin (m + 1) → A) :
    IsLeviCharacter (slProjection R (Fin (m + 1)) (diagonal fun i ↦ -(i.val : R)))
      (slDiagonalMap R b) where
  iSup_eigenspace_eq_top := by
    refine eq_top_iff.2 fun x _ ↦ ?_
    rw [← slProjection_coe x, matrix_eq_sum_single (x : Matrix (Fin (m + 1)) (Fin (m + 1)) R)]
    simp only [map_sum]
    refine sum_mem fun i _ ↦ sum_mem fun j _ ↦ Submodule.mem_iSup_of_mem ((j.val : ℤ) - i.val) ?_
    rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply, ← LieHom.map_lie,
      lie_single_of_mem_diagonalCartan (diagonal_mem_diagonalCartan _), map_smul]
    simp only [diagonal_apply_eq, neg_sub_neg, Int.cast_sub, Int.cast_natCast]
  apply_lie_left_eq_zero x := by
    simp only [slDiagonalMap_apply, coe_lie_slProjection_diagonal_apply, sub_self, zero_mul,
      zero_smul, sum_const_zero]
  apply_lie_eq_zero x y hx hy := by
    have hdiag {x : sl (Fin (m + 1)) R}
        (hx : ⁅slProjection R (Fin (m + 1)) (diagonal fun i ↦ -(i.val : R)), x⁆ = 0) :
        x ∈ specialLinearDiagonal m R := by
      refine (mem_specialLinearDiagonal_iff m R x).2 fun i j hij ↦ ?_
      have h := coe_lie_slProjection_diagonal_apply x i j
      rw [hx] at h
      refine (IsAddTorsionFree.zsmul_eq_zero_iff_right
        (by omega : (j.val : ℤ) - i.val ≠ 0)).1 ?_
      rw [zsmul_eq_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ← h,
        ZeroMemClass.coe_zero, Matrix.zero_apply]
    rw [lie_eq_zero_of_mem_specialLinearDiagonal (hdiag hx) (hdiag hy), map_zero]

end TauCeti
