/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.DifferentiationIndex
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Differentiation indices of model pencils

An ordinary differential equation `u' + A u = d` (the pencil with `B = 1`) has differentiation
index `0`: the equation itself gives `u'`. A purely algebraic system `A u = d` with `A`
invertible (`B = 0`, at least one unknown) has index `1`: one differentiation gives `A u' = d'`.
The pencil `B = (0, 1; 0, 0)`, `A = 1`, whose nilpotent block is a single Jordan block of
size `2`, has index `2`.
-/

public section

open Matrix

namespace TauCeti.DifferentiationIndexExamples

variable {K : Type*} [Field K] {n : ℕ}

/-- The Weierstrass form of the pencil of an ordinary differential equation `u' + A u = d`: the
differential block is everything and the nilpotent block is empty. -/
abbrev odeWeierstrassForm (A : Matrix (Fin n) (Fin n) K) : WeierstrassForm 1 A where
  r := n
  q := 0
  e := Equiv.sumEmpty (Fin n) (Fin 0)
  P := 1
  Q := 1
  C := A
  N := 0
  isUnit_det_P := by simp
  isUnit_det_Q := by simp
  isNilpotent_N := IsNilpotent.zero
  eq_B := by
    ext i j
    simp [reindex_apply]
  eq_A := by
    ext i j
    simp [reindex_apply]

/-- An ordinary differential equation has differentiation index `0`. -/
theorem diffIndex_one (A : Matrix (Fin n) (Fin n) K) : diffIndex 1 A = 0 := by
  rw [(odeWeierstrassForm A).diffIndex_eq_nilpotencyClass.2]
  exact nilpotencyClass_eq_zero_of_subsingleton

/-- The Weierstrass form of the pencil `λ N + 1` with `N` nilpotent: the differential block is
empty and the nilpotent block is everything. -/
abbrev algebraicWeierstrassForm (N : Matrix (Fin n) (Fin n) K) (hN : IsNilpotent N) :
    WeierstrassForm N 1 where
  r := 0
  q := n
  e := Equiv.emptySum (Fin 0) (Fin n)
  P := 1
  Q := 1
  C := 0
  N := N
  isUnit_det_P := by simp
  isUnit_det_Q := by simp
  isNilpotent_N := hN
  eq_B := by
    ext i j
    simp [reindex_apply]
  eq_A := by
    ext i j
    simp [reindex_apply]

/-- The pencil `λ N + 1` with `N` nilpotent has the nilpotency index of `N` as differentiation
index. -/
theorem diffIndex_of_isNilpotent (N : Matrix (Fin n) (Fin n) K) (hN : IsNilpotent N) :
    diffIndex N 1 = nilpotencyClass N :=
  (algebraicWeierstrassForm N hN).diffIndex_eq_nilpotencyClass.2

/-- A purely algebraic system `A u = d` with `A` invertible and at least one unknown has
differentiation index `1`. -/
theorem diffIndex_zero_of_isUnit [NeZero n] {A : Matrix (Fin n) (Fin n) K} (hA : IsUnit A.det) :
    diffIndex 0 A = 1 := by
  let W : WeierstrassForm 0 A :=
    { r := 0
      q := n
      e := Equiv.emptySum (Fin 0) (Fin n)
      P := A⁻¹
      Q := 1
      C := 0
      N := 0
      isUnit_det_P := isUnit_nonsing_inv_det A hA
      isUnit_det_Q := by simp
      isNilpotent_N := IsNilpotent.zero
      eq_B := by
        ext i j
        simp [reindex_apply]
      eq_A := by
        rw [Matrix.mul_one, nonsing_inv_mul A hA]
        ext i j
        simp [reindex_apply] }
  rw [W.diffIndex_eq_nilpotencyClass.2]
  exact nilpotencyClass_zero

/-- A single Jordan block of size `2` in the nilpotent block gives differentiation index `2`. -/
theorem diffIndex_jordanBlock_two : diffIndex !![(0 : K), 1; 0, 0] 1 = 2 := by
  have h2 : !![(0 : K), 1; 0, 0] ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq]
  rw [diffIndex_of_isNilpotent _ ⟨2, h2⟩, nilpotencyClass_eq_succ_iff]
  refine ⟨h2, fun h ↦ ?_⟩
  rw [pow_one] at h
  simpa using congr_fun (congr_fun h 0) 1

end TauCeti.DifferentiationIndexExamples
