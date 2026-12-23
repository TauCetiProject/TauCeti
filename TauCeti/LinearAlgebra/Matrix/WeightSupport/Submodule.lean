/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.Algebra.Module.Submodule.Defs
public import TauCeti.LinearAlgebra.Matrix.WeightSupport

/-!
# The grading of matrices by weights

Let `μ : n → X` be a family of weights in an additive group. A square matrix `M` is supported in
weight `β` for `μ` if `M a b = 0` unless `μ a - μ b = β`. If the basis vectors `v_b` have weights
`μ b`, this says that `M` raises weights by `β`. The matrices supported in weight `β` form a
submodule. By `Matrix.mul_apply_eq_zero_of_sub_ne_add`, weights add under multiplication, so these
submodules form a graded monoid.

## Main definitions

* `Matrix.weightSubmodule`: the submodule of the matrices supported in weight `β`.

## Main results

* `Matrix.weightSubmodule.gradedMonoid`: `1` has weight `0`, and weights add under multiplication.
* `Matrix.diagonal_mul_mul_diagonal_of_mem_weightSubmodule`: conjugation by the diagonal matrix with
  entries `q^(p (μ a))` scales a matrix of weight `β` by `q^(p β)`.
* `Matrix.eq_zero_of_mem_weightSubmodule`: a matrix of weight `β` is zero if no two weights differ
  by `β`.
-/

public section

namespace Matrix

variable (R : Type*) {n X : Type*} [Semiring R]

/-- The matrices supported in weight `β` for the family of weights `μ`: those with `M a b = 0`
unless `μ a - μ b = β`. -/
def weightSubmodule [Sub X] (μ : n → X) (β : X) : Submodule R (Matrix n n R) where
  carrier := {M | ∀ a b, μ a - μ b ≠ β → M a b = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {M N} hM hN a b h := by rw [Matrix.add_apply, hM a b h, hN a b h, add_zero]
  smul_mem' c M hM a b h := by rw [Matrix.smul_apply, hM a b h, smul_zero]

variable {R}

theorem mem_weightSubmodule [Sub X] {μ : n → X} {β : X} {M : Matrix n n R} :
    M ∈ weightSubmodule R μ β ↔ ∀ a b, μ a - μ b ≠ β → M a b = 0 :=
  Iff.rfl

/-- A matrix has weight `β` if and only if `μ a = μ b + β` for each of its nonzero entries
`M a b`. -/
theorem mem_weightSubmodule_iff_eq_add [AddCommGroup X] {μ : n → X} {β : X} {M : Matrix n n R} :
    M ∈ weightSubmodule R μ β ↔ ∀ a b, M a b ≠ 0 → μ a = μ b + β :=
  mem_weightSubmodule.trans <| forall₂_congr fun a b => by
    rw [← sub_eq_iff_eq_add']
    exact not_imp_comm

/-- If no two weights differ by `β`, then every matrix of weight `β` is zero. -/
theorem eq_zero_of_mem_weightSubmodule [Sub X] {μ : n → X} {β : X} {M : Matrix n n R}
    (hM : M ∈ weightSubmodule R μ β) (hβ : ∀ a b, μ a - μ b ≠ β) : M = 0 := by
  ext a b
  exact mem_weightSubmodule.mp hM a b (hβ a b)

/-- A diagonal matrix has weight `0`. -/
theorem diagonal_mem_weightSubmodule_zero [AddGroup X] [DecidableEq n] (μ : n → X) (d : n → R) :
    diagonal d ∈ weightSubmodule R μ 0 :=
  mem_weightSubmodule.mpr fun a b h =>
    diagonal_apply_ne d fun hab => h (by rw [hab, sub_self])

/-- The identity matrix has weight `0`, and the weight of a product is the sum of the weights. -/
instance weightSubmodule.gradedMonoid [AddGroup X] [Fintype n] [DecidableEq n] (μ : n → X) :
    SetLike.GradedMonoid (weightSubmodule R μ) where
  one_mem := by
    rw [← diagonal_one]
    exact diagonal_mem_weightSubmodule_zero μ _
  mul_mem β γ M N hM hN := mem_weightSubmodule.mpr <|
    mul_apply_eq_zero_of_sub_ne_add μ β γ M N (mem_weightSubmodule.mp hM)
      (mem_weightSubmodule.mp hN)

/-- Let `p` be an additive map from the weights to `ℤ`. For `q ≠ 0`, conjugation by the diagonal
matrix with entries `q^(p (μ a))` scales a matrix of weight `β` by `q^(p β)`. -/
theorem diagonal_mul_mul_diagonal_of_mem_weightSubmodule {K : Type*} [Semifield K] {q : K}
    (hq : q ≠ 0) [AddCommGroup X] [Fintype n] [DecidableEq n] {μ : n → X} (p : X →+ ℤ) {β : X}
    {M : Matrix n n K} (hM : M ∈ weightSubmodule K μ β) :
    diagonal (fun a => q ^ p (μ a)) * M * diagonal (fun a => q ^ (-p (μ a))) = q ^ p β • M := by
  ext a b
  rw [mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases h : M a b = 0
  · simp [h]
  · rw [mem_weightSubmodule_iff_eq_add.mp hM a b h, map_add, mul_right_comm, ← zpow_add₀ hq,
      add_neg_cancel_comm]

end Matrix
