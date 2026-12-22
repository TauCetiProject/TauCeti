/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Semisimple
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.InjOn
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.Eigenspace.Diagonalizable
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.Eigenspace.Split
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.RingTheory.RootsOfUnity.Complex.Exp

/-!
# Diagonalizing complex endomorphisms with exponential eigenvalues

A complex matrix `B` admits a diagonal witness `E⁻¹ B E = diag(exp(2πi r_j))`, with `E` invertible
and complex exponents `r_j`, exactly when `B` is invertible and semisimple. The exponents can be
normalized to have real part in `[0, 1)`; each is then the unique such exponent of its eigenvalue
(`Complex.existsUnique_re_mem_Ico_exp_two_pi_I_mul_eq`), and any other choice differs from it by an
integer (`Complex.exp_two_pi_mul_I_mul_eq_exp_two_pi_mul_I_mul_iff`). An eigenvalue has norm one
exactly when its exponents are real (`Complex.norm_exp_two_pi_mul_I_mul_eq_one_iff`). The same holds
for an endomorphism of a finite-dimensional complex space and a basis of eigenvectors.

For `N ≠ 0`, an endomorphism `f` satisfying `f ^ N = 1` is of this kind, with rational exponents:
it has an eigenbasis with eigenvalues `exp(2πi a_j / N)` for natural numbers `a_j < N`. This is the
diagonalization over a field containing a primitive `N`-th root of unity
(`TauCeti.LinearAlgebra.Eigenspace.Split`), with the `N`-th roots of unity written as exponentials.

Diagonal witnesses also read off the intertwiners. If `E⁻¹ B E = diag(exp(2πi r_j))` and
`E'⁻¹ B' E' = diag(exp(2πi s_l))`, a matrix `P` satisfies `P B = B' P` exactly when, at each nonzero
entry of `E'⁻¹ P E`, the difference `r_j - s_l` is an integer. So only equal eigenvalues mix,
whatever exponents were chosen for them, and an intertwiner with nonzero determinant matches the
two exponent families up to a permutation and integer shifts.

## Main results

* `Module.End.exists_basis_apply_eq_exp_smul_iff`: an endomorphism has a basis of eigenvectors
  with eigenvalues `exp(2πi r_j)`, `Re r_j ∈ [0, 1)`, exactly when it is invertible and semisimple.
* `Matrix.exists_inv_mul_mul_eq_diagonal_exp_iff`: the matrix form,
  `E⁻¹ * B * E = diagonal (exp(2πi r_j))` with `Re r_j ∈ [0, 1)` for some invertible `E` exactly
  when `B` is invertible and semisimple.
* `Module.End.exists_basis_apply_eq_exp_smul`: the eigenbasis of `f` with `f ^ N = 1`.
* `Matrix.exists_inv_mul_mul_eq_diagonal_exp_of_pow_eq_one`: the diagonalization
  `E⁻¹ * B * E = diagonal (exp(2πi a_j / N))` of a complex matrix `B` with `B ^ N = 1`.
* `Matrix.mul_diagonal_exp_eq_diagonal_exp_mul_iff`: `P` intertwines `diag(exp(2πi r_j))` and
  `diag(exp(2πi s_l))` exactly when `r_j - s_l` is an integer wherever `P l j ≠ 0`.
* `Matrix.mul_eq_mul_iff_of_inv_mul_mul_eq_diagonal_exp`: the same test for `P B = B' P`, read in
  the coordinates `E'⁻¹ P E` of two diagonal witnesses.
* `Matrix.exists_perm_exists_int_of_mul_eq_mul`: an intertwiner with nonzero determinant matches
  the exponents of two diagonal witnesses by a permutation, up to integers.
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
  obtain ⟨b, d, hb, hd⟩ :=
    exists_basis_apply_eq_smul_of_pow_eq_one (isPrimitiveRoot_exp N hN) hf
  choose a ha had using fun j ↦ TauCeti.exists_lt_and_exp_two_pi_I_mul_div_eq (hd j)
  exact ⟨b, a, ha, fun j ↦ by rw [hb, had]⟩

/-- **Diagonal witnesses with normalized exponents.** An endomorphism `f` of a finite-dimensional
complex space is invertible and semisimple exactly when some basis diagonalizes it with eigenvalues
`exp(2πi r_j)`, where the exponents `r_j` have real part in `[0, 1)`. -/
theorem exists_basis_apply_eq_exp_smul_iff {f : End ℂ V} :
    (∃ (b : Basis (Fin (finrank ℂ V)) ℂ V) (r : Fin (finrank ℂ V) → ℂ),
      (∀ j, (r j).re ∈ Set.Ico 0 1) ∧ ∀ j, f (b j) = exp (2 * π * I * r j) • b j) ↔
      IsUnit f ∧ f.IsSemisimple := by
  constructor
  · rintro ⟨b, r, -, hb⟩
    refine ⟨?_, TauCeti.isSemisimple_of_iSup_eigenspace_eq_top (b.iSup_eigenspace_eq_top hb)⟩
    rw [LinearMap.isUnit_iff_isUnit_det, ← LinearMap.det_toMatrix b,
      (b.toMatrix_eq_diagonal_iff b f _).2 hb, Matrix.det_diagonal]
    exact (Finset.prod_ne_zero_iff.2 fun j _ ↦ Complex.exp_ne_zero _).isUnit
  · rintro ⟨hu, hs⟩
    obtain ⟨b, d, hb⟩ := exists_basis_apply_eq_smul hs.iSup_eigenspace_eq_top
    -- The eigenvalues of the invertible endomorphism `f` are nonzero.
    have hd (j) : d j ≠ 0 := by
      intro h
      have := hb j
      rw [h, zero_smul, map_eq_zero_iff f ((isUnit_iff f).1 hu).injective] at this
      exact b.ne_zero j this
    choose r hr using fun j ↦ (existsUnique_re_mem_Ico_exp_two_pi_I_mul_eq (hd j)).exists
    exact ⟨b, r, fun j ↦ (hr j).1, fun j ↦ by rw [(hr j).2, hb]⟩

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
  choose a ha had using fun j ↦ TauCeti.exists_lt_and_exp_two_pi_I_mul_div_eq (hd j)
  exact ⟨E, a, ha, by simp_rw [hE, had]⟩

/-- **Diagonal translation witnesses.** A complex matrix `B` satisfies
`E⁻¹ * B * E = diagonal (exp(2πi r_j))` for an invertible matrix `E` and exponents `r_j` with real
part in `[0, 1)` exactly when `B` is invertible and semisimple. -/
theorem exists_inv_mul_mul_eq_diagonal_exp_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} :
    (∃ (E : GL ι ℂ) (r : ι → ℂ), (∀ j, (r j).re ∈ Set.Ico 0 1) ∧
      (↑E⁻¹ : Matrix ι ι ℂ) * B * E = diagonal fun j ↦ exp (2 * π * I * r j)) ↔
      IsUnit B ∧ End.IsSemisimple (toLin' B) := by
  constructor
  · rintro ⟨E, r, -, h⟩
    refine ⟨?_, isSemisimple_toLin'_of_inv_mul_mul_eq_diagonal h⟩
    have hB : B = (E : Matrix ι ι ℂ) * (diagonal fun j ↦ exp (2 * π * I * r j)) *
        (↑E⁻¹ : Matrix ι ι ℂ) := by
      rw [← h]
      simp [mul_assoc]
    rw [hB]
    exact (E.isUnit.mul (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun j ↦
      (Complex.exp_ne_zero _).isUnit))).mul E⁻¹.isUnit
  · rintro ⟨hu, hs⟩
    obtain ⟨P, d, hP⟩ := exists_mul_eq_mul_diagonal_of_iSup_eigenspace_eq_top
      (by simpa only [toLin'_apply'] using hs.iSup_eigenspace_eq_top)
    let E : GL ι ℂ := SpecialLinearGroup.toGL P
    have hBE : B * E = E * diagonal d := by
      simpa only [E, SpecialLinearGroup.coe_GL_coe_matrix] using hP
    have hE : (↑E⁻¹ : Matrix ι ι ℂ) * B * E = diagonal d := by
      simp [mul_assoc, hBE]
    -- The eigenvalues of the invertible matrix `B` are nonzero.
    have hd : IsUnit d := isUnit_diagonal.1 (hE ▸ (E⁻¹.isUnit.mul hu).mul E.isUnit)
    choose r hr using fun j ↦
      (existsUnique_re_mem_Ico_exp_two_pi_I_mul_eq (Pi.isUnit_iff.1 hd j).ne_zero).exists
    exact ⟨E, r, fun j ↦ (hr j).1, hE.trans (congrArg diagonal (funext fun j ↦ (hr j).2.symm))⟩

section Intertwiner

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Intertwiners of exponential diagonal matrices.** A matrix `P` satisfies
`P * diag(exp(2πi r_j)) = diag(exp(2πi s_l)) * P` exactly when the exponents of each nonzero entry
`P l j` differ by an integer: `r_j = s_l + d` for some `d : ℤ`. Equal eigenvalues may mix whatever
exponents were chosen for them; distinct eigenvalues cannot. -/
theorem mul_diagonal_exp_eq_diagonal_exp_mul_iff {r : ι → ℂ} {s : κ → ℂ} {P : Matrix κ ι ℂ} :
    (P * diagonal fun j ↦ exp (2 * π * I * r j)) = (diagonal fun l ↦ exp (2 * π * I * s l)) * P ↔
      ∀ l j, P l j ≠ 0 → ∃ d : ℤ, r j = s l + d := by
  rw [TauCeti.mul_diagonal_eq_diagonal_mul_iff]
  refine forall₂_congr fun l j ↦ ⟨fun h hP ↦ ?_, fun h hne ↦ ?_⟩
  · exact exp_two_pi_mul_I_mul_eq_exp_two_pi_mul_I_mul_iff.1
      (of_not_not fun hne ↦ hP (h fun h' ↦ hne h'.symm))
  · exact of_not_not fun hP ↦ hne (exp_two_pi_mul_I_mul_eq_exp_two_pi_mul_I_mul_iff.2 (h hP)).symm

/-- **Intertwiners in diagonal translation coordinates.** Let `E⁻¹ B E = diag(exp(2πi r_j))` and
`E'⁻¹ B' E' = diag(exp(2πi s_l))` for invertible matrices `E` and `E'`. A matrix `P`, which need not
be square or invertible, satisfies `P B = B' P` exactly when the exponents `r_j` and `s_l` differ by
an integer at each nonzero entry of `E'⁻¹ P E`. -/
theorem mul_eq_mul_iff_of_inv_mul_mul_eq_diagonal_exp {B : Matrix ι ι ℂ} {B' : Matrix κ κ ℂ}
    {E : GL ι ℂ} {E' : GL κ ℂ} {r : ι → ℂ} {s : κ → ℂ}
    (hE : (↑E⁻¹ : Matrix ι ι ℂ) * B * E = diagonal fun j ↦ exp (2 * π * I * r j))
    (hE' : (↑E'⁻¹ : Matrix κ κ ℂ) * B' * E' = diagonal fun l ↦ exp (2 * π * I * s l))
    (P : Matrix κ ι ℂ) :
    P * B = B' * P ↔ ∀ l j, ((↑E'⁻¹ : Matrix κ κ ℂ) * P * (E : Matrix ι ι ℂ)) l j ≠ 0 →
      ∃ d : ℤ, r j = s l + d := by
  rw [TauCeti.mul_eq_mul_iff_of_inv_mul_mul_eq_diagonal hE hE',
    ← TauCeti.mul_diagonal_eq_diagonal_mul_iff, mul_diagonal_exp_eq_diagonal_exp_mul_iff]

/-- **Invertible intertwiners match exponents.** Let `E⁻¹ B E = diag(exp(2πi r_j))` and
`E'⁻¹ B' E' = diag(exp(2πi s_j))`. If `P B = B' P` for a matrix `P` with nonzero determinant, then
some permutation `e` matches each exponent `r_j` with `s_{e j}` up to an integer. -/
theorem exists_perm_exists_int_of_mul_eq_mul {B B' : Matrix ι ι ℂ} {E E' : GL ι ℂ}
    {r s : ι → ℂ} (hE : (↑E⁻¹ : Matrix ι ι ℂ) * B * E = diagonal fun j ↦ exp (2 * π * I * r j))
    (hE' : (↑E'⁻¹ : Matrix ι ι ℂ) * B' * E' = diagonal fun j ↦ exp (2 * π * I * s j))
    {P : Matrix ι ι ℂ} (hP : P.det ≠ 0) (h : P * B = B' * P) :
    ∃ e : Equiv.Perm ι, ∀ j, ∃ d : ℤ, r j = s (e j) + d := by
  have hdet (M : GL ι ℂ) : (M : Matrix ι ι ℂ).det ≠ 0 :=
    ((isUnit_iff_isUnit_det _).1 M.isUnit).ne_zero
  have hQ : ((↑E'⁻¹ : Matrix ι ι ℂ) * P * (E : Matrix ι ι ℂ)).det ≠ 0 := by
    rw [det_mul, det_mul]
    exact mul_ne_zero (mul_ne_zero (hdet _) hP) (hdet _)
  obtain ⟨e, he⟩ := TauCeti.exists_perm_apply_eq_of_mul_diagonal_eq_diagonal_mul hQ
    (TauCeti.mul_diagonal_eq_diagonal_mul_iff.2 ((TauCeti.mul_eq_mul_iff_of_inv_mul_mul_eq_diagonal
      hE hE' P).1 h))
  exact ⟨e, fun j ↦ exp_two_pi_mul_I_mul_eq_exp_two_pi_mul_I_mul_iff.1 (he j).symm⟩

end Intertwiner

end Matrix
