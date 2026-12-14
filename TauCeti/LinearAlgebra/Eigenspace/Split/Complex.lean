/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.LinearAlgebra.Eigenspace.Split
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Diagonalizing complex endomorphisms of finite order

For `N ≠ 0`, an endomorphism satisfying `f ^ N = 1` has an eigenbasis with eigenvalues
`exp(2πi a_j / N)` for natural numbers `a_j < N`. The matrix version gives an explicit
change of basis.
-/

public section

open Complex Module Real
open scoped MatrixGroups

namespace Module.End

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **Endomorphisms of finite order are diagonal with root-of-unity eigenvalues**: if
`f ^ N = 1` with `N ≠ 0`, some basis diagonalizes `f` with eigenvalues `exp(2πi a_j / N)`, where
`a_j < N` are natural numbers. -/
theorem exists_basis_apply_eq_exp_smul {f : End ℂ V} {N : ℕ} (hN : N ≠ 0) (hf : f ^ N = 1) :
    ∃ (b : Basis (Fin (finrank ℂ V)) ℂ V) (a : Fin (finrank ℂ V) → ℕ), (∀ j, a j < N) ∧
      ∀ j, f (b j) = exp (2 * π * I * (a j / N)) • b j := by
  have := NeZero.mk hN
  have hζ := isPrimitiveRoot_exp N hN
  obtain ⟨b, d, hb, hd⟩ := exists_basis_apply_eq_smul_of_pow_eq_one hζ hf
  choose a ha had using fun j ↦ hζ.eq_pow_of_pow_eq_one (hd j)
  refine ⟨b, a, ha, fun j ↦ ?_⟩
  rw [hb, ← had, ← Complex.exp_natCast_mul]
  congr 2
  ring

end Module.End

namespace Matrix

/-- **Diagonalization by roots of unity.** A complex matrix `B` with `B ^ N = 1` for some `N ≥ 1`
has an invertible eigenbasis matrix `E` with `E⁻¹ B E = diag(exp(2πi a_j / N))`, for natural
numbers `a_j < N`. -/
theorem exists_inv_mul_mul_eq_diagonal_exp_of_pow_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} {N : ℕ} (hN : N ≠ 0) (hB : B ^ N = 1) :
    ∃ (E : GL ι ℂ) (a : ι → ℕ), (∀ j, a j < N) ∧
      (↑E⁻¹ : Matrix ι ι ℂ) * B * E = diagonal fun j ↦ exp (2 * π * I * (a j / N)) := by
  have hf : B.mulVecLin ^ N = 1 := by rw [← mulVecLin_pow, hB, mulVecLin_one, End.one_eq_id]
  obtain ⟨b₀, a₀, ha₀, hb₀⟩ := End.exists_basis_apply_eq_exp_smul hN hf
  -- Index the eigenbasis by `ι`.
  let e : Fin (finrank ℂ (ι → ℂ)) ≃ ι :=
    (Fintype.equivFinOfCardEq (finrank_fintype_fun_eq_card ℂ).symm).symm
  let b := b₀.reindex e
  set s := Pi.basisFun ℂ ι
  refine ⟨⟨s.toMatrix b, b.toMatrix s, s.toMatrix_mul_toMatrix_flip b,
    b.toMatrix_mul_toMatrix_flip s⟩, fun j ↦ a₀ (e.symm j), fun j ↦ ha₀ _, ?_⟩
  have hdiag : LinearMap.toMatrix b b (B.mulVecLin) =
      diagonal fun j ↦ exp (2 * π * I * (a₀ (e.symm j) / N)) := by
    apply (b.toMatrix_eq_diagonal_iff b B.mulVecLin _).2
    intro j
    rw [Basis.reindex_apply, hb₀]
  have key := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix (b := b) (b' := s)
    (c := b) (c' := s) (B.mulVecLin)
  rw [Units.inv_mk, Units.val_mk, Units.val_mk]
  rwa [LinearMap.toMatrix_eq_toMatrix', toMatrix'_mulVecLin, hdiag] at key

end Matrix
