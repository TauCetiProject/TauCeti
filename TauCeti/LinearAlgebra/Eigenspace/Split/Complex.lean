/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.LinearAlgebra.Eigenspace.Split

/-!
# Diagonalizing complex endomorphisms of finite order

For `N ≠ 0`, an endomorphism `f` of a finite-dimensional complex space satisfying `f ^ N = 1` has
an eigenbasis with eigenvalues `exp(2πi a_j / N)` for natural numbers `a_j < N`. The matrix
version gives an explicit change of basis. Both are the diagonalization over a field containing a
primitive `N`-th root of unity (`TauCeti.LinearAlgebra.Eigenspace.Split`), with the `N`-th roots
of unity written as exponentials.

## Main results

* `Module.End.exists_basis_apply_eq_exp_smul`: the eigenbasis of `f`.
* `Matrix.exists_inv_mul_mul_eq_diagonal_exp_of_pow_eq_one`: the diagonalization
  `E⁻¹ * B * E = diagonal (exp(2πi a_j / N))` of a complex matrix `B` with `B ^ N = 1`.
-/

public section

open Complex Module Real
open scoped MatrixGroups

/-- A family of complex `N`-th roots of unity has the form `exp(2πi a_j / N)` with natural numbers
`a_j < N`. -/
private theorem exists_forall_lt_and_exp_eq {ι : Type*} {N : ℕ} [NeZero N] {d : ι → ℂ}
    (hd : ∀ j, d j ^ N = 1) :
    ∃ a : ι → ℕ, (∀ j, a j < N) ∧ ∀ j, exp (2 * π * I * (a j / N)) = d j := by
  choose a ha h using fun j ↦
    (Complex.mem_rootsOfUnity N _).1 (rootsOfUnity.mkOfPowEq (d j) (hd j)).property
  exact ⟨a, ha, fun j ↦ (h j).trans (rootsOfUnity.coe_mkOfPowEq (hd j))⟩

namespace Module.End

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **Endomorphisms of finite order are diagonal with root-of-unity eigenvalues**: if
`f ^ N = 1` with `N ≠ 0`, some basis diagonalizes `f` with eigenvalues `exp(2πi a_j / N)`, where
`a_j < N` are natural numbers. -/
theorem exists_basis_apply_eq_exp_smul {f : End ℂ V} {N : ℕ} (hN : N ≠ 0) (hf : f ^ N = 1) :
    ∃ (b : Basis (Fin (finrank ℂ V)) ℂ V) (a : Fin (finrank ℂ V) → ℕ), (∀ j, a j < N) ∧
      ∀ j, f (b j) = exp (2 * π * I * (a j / N)) • b j := by
  have := NeZero.mk hN
  obtain ⟨b, d, hb, hd⟩ :=
    exists_basis_apply_eq_smul_of_pow_eq_one (isPrimitiveRoot_exp N hN) hf
  obtain ⟨a, ha, had⟩ := exists_forall_lt_and_exp_eq hd
  exact ⟨b, a, ha, fun j ↦ by rw [hb, had]⟩

end Module.End

namespace Matrix

/-- **Diagonalization by roots of unity.** A complex matrix `B` with `B ^ N = 1` for some `N ≥ 1`
has an invertible eigenbasis matrix `E` with `E⁻¹ B E = diag(exp(2πi a_j / N))`, for natural
numbers `a_j < N`. -/
theorem exists_inv_mul_mul_eq_diagonal_exp_of_pow_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} {N : ℕ} (hN : N ≠ 0) (hB : B ^ N = 1) :
    ∃ (E : GL ι ℂ) (a : ι → ℕ), (∀ j, a j < N) ∧
      (↑E⁻¹ : Matrix ι ι ℂ) * B * E = diagonal fun j ↦ exp (2 * π * I * (a j / N)) := by
  have := NeZero.mk hN
  obtain ⟨E, d, hd, hE⟩ :=
    exists_inv_mul_mul_eq_diagonal_of_pow_eq_one (isPrimitiveRoot_exp N hN) hB
  obtain ⟨a, ha, had⟩ := exists_forall_lt_and_exp_eq hd
  exact ⟨E, a, ha, by simp_rw [hE, had]⟩

end Matrix
