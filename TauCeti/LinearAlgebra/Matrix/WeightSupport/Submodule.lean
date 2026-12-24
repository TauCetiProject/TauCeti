/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
* `Matrix.pow_mem_weightSubmodule_natCast`: the `m`th power of a matrix of weight `1` has weight
  `m`.
* `Matrix.diagonal_mul_mul_diagonal_of_mem_weightSubmodule`: conjugation by the diagonal matrix with
  entries `q^(p (μ a))` scales a matrix of weight `β` by `q^(p β)`.
* `Matrix.eq_zero_of_mem_weightSubmodule`: a matrix of weight `β` is zero if no two weights differ
  by `β`.
* `Matrix.inv_mem_weightSubmodule_zero`: the inverse of a matrix of weight `0` has weight `0`.
* `Matrix.mulVec_indicator_of_mem_weightSubmodule`,
  `Matrix.indicator_vecMul_of_mem_weightSubmodule`: a matrix of weight `β` carries the part of
  weight `i` of a vector to the part of weight `β + i`, and the part of weight `i` of a row vector
  to the part of weight `-β + i`.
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

/-- Applying a zero-preserving map to the entries preserves the weight. -/
theorem map_mem_weightSubmodule {S F : Type*} [Semiring S] [FunLike F R S] [ZeroHomClass F R S]
    [Sub X] {μ : n → X} {β : X} {M : Matrix n n R} (hM : M ∈ weightSubmodule R μ β) (f : F) :
    M.map f ∈ weightSubmodule S μ β :=
  mem_weightSubmodule.2 fun a b h ↦ by rw [map_apply, mem_weightSubmodule.1 hM a b h, map_zero]

/-- For a matrix `M` of weight `β`, the entry of `M *ᵥ v` at `a` only depends on the entries of `v`
at the indices `b` with `μ a - μ b = β`. -/
theorem mulVec_congr_of_mem_weightSubmodule [Sub X] [Fintype n] {μ : n → X} {β : X}
    {M : Matrix n n R} (hM : M ∈ weightSubmodule R μ β) {a : n} {v w : n → R}
    (h : ∀ b, μ a - μ b = β → v b = w b) : (M *ᵥ v) a = (M *ᵥ w) a :=
  Finset.sum_congr rfl fun b _ ↦ by
    beta_reduce
    by_cases hb : μ a - μ b = β
    · rw [h b hb]
    · rw [mem_weightSubmodule.1 hM a b hb, zero_mul, zero_mul]

/-- For a matrix `M` of weight `β`, the entry of `v ᵥ* M` at `b` only depends on the entries of `v`
at the indices `a` with `μ a - μ b = β`. -/
theorem vecMul_congr_of_mem_weightSubmodule [Sub X] [Fintype n] {μ : n → X} {β : X}
    {M : Matrix n n R} (hM : M ∈ weightSubmodule R μ β) {b : n} {v w : n → R}
    (h : ∀ a, μ a - μ b = β → v a = w a) : (v ᵥ* M) b = (w ᵥ* M) b :=
  Finset.sum_congr rfl fun a _ ↦ by
    beta_reduce
    by_cases ha : μ a - μ b = β
    · rw [h a ha]
    · rw [mem_weightSubmodule.1 hM a b ha, mul_zero, mul_zero]

/-- A matrix of weight `β` carries the part of weight `i` of a vector to the part of weight
`β + i`. -/
theorem mulVec_indicator_of_mem_weightSubmodule [AddGroup X] [Fintype n] {μ : n → X} {β : X}
    {M : Matrix n n R} (hM : M ∈ weightSubmodule R μ β) (i : X) (v : n → R) :
    M *ᵥ (μ ⁻¹' {i}).indicator v = (μ ⁻¹' {β + i}).indicator (M *ᵥ v) := by
  ext a
  by_cases ha : μ a = β + i
  · rw [Set.indicator_of_mem (by exact ha)]
    refine mulVec_congr_of_mem_weightSubmodule hM fun b hb ↦ Set.indicator_of_mem ?_ v
    exact (add_right_inj β).1 ((sub_eq_iff_eq_add.1 hb).symm.trans ha)
  · rw [Set.indicator_of_notMem (by exact ha)]
    refine (mulVec_congr_of_mem_weightSubmodule hM (w := 0) fun b hb ↦
      Set.indicator_of_notMem (fun hi ↦ ha ?_) v).trans (congr_fun (mulVec_zero M) a)
    rw [← hb, ← show μ b = i from hi, sub_add_cancel]

/-- A matrix of weight `β`, acting on row vectors, carries the part of weight `i` to the part of
weight `-β + i`. -/
theorem indicator_vecMul_of_mem_weightSubmodule [AddGroup X] [Fintype n] {μ : n → X} {β : X}
    {M : Matrix n n R} (hM : M ∈ weightSubmodule R μ β) (i : X) (v : n → R) :
    (μ ⁻¹' {i}).indicator v ᵥ* M = (μ ⁻¹' {-β + i}).indicator (v ᵥ* M) := by
  ext b
  by_cases hb : μ b = -β + i
  · rw [Set.indicator_of_mem (by exact hb)]
    refine vecMul_congr_of_mem_weightSubmodule hM fun a ha ↦ Set.indicator_of_mem ?_ v
    rw [Set.mem_preimage, Set.mem_singleton_iff, sub_eq_iff_eq_add.1 ha, hb, add_neg_cancel_left]
  · rw [Set.indicator_of_notMem (by exact hb)]
    refine (vecMul_congr_of_mem_weightSubmodule hM (w := 0) fun a ha ↦
      Set.indicator_of_notMem (fun hi ↦ hb ?_) v).trans (congr_fun (zero_vecMul M) b)
    rw [← show μ a = i from hi, sub_eq_iff_eq_add.1 ha, neg_add_cancel_left]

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

/-- The `m`th power of a matrix of weight `1` has weight `m`. For a matrix of any weight `β`, the
`m`th power has weight `m • β` by `SetLike.pow_mem_graded`. -/
theorem pow_mem_weightSubmodule_natCast [AddGroupWithOne X] [Fintype n] [DecidableEq n]
    {μ : n → X} {M : Matrix n n R} (hM : M ∈ weightSubmodule R μ 1) (m : ℕ) :
    M ^ m ∈ weightSubmodule R μ m := by
  simpa using SetLike.pow_mem_graded m hM

/-- The inverse of a matrix of weight `0` has weight `0`. -/
theorem inv_mem_weightSubmodule_zero {S : Type*} [CommRing S] [AddGroup X] [Fintype n]
    [DecidableEq n] {μ : n → X} {M : Matrix n n S} (hM : M ∈ weightSubmodule S μ 0) :
    M⁻¹ ∈ weightSubmodule S μ 0 := by
  classical
  refine mem_weightSubmodule.2 fun a b hab ↦ ?_
  by_cases hu : IsUnit M.det
  swap
  · simp [nonsing_inv_apply_not_isUnit _ hu]
  -- `M` commutes with the projection `D` to the part of weight `μ a`, hence so does `M⁻¹`
  let D : Matrix n n S := diagonal fun x ↦ if μ x = μ a then 1 else 0
  have hD : M * D = D * M := by
    ext x y
    rw [mul_diagonal, diagonal_mul]
    by_cases h : M x y = 0
    · simp [h]
    · rw [sub_eq_zero.1 (not_imp_comm.1 (mem_weightSubmodule.1 hM x y) h), mul_comm]
  have h : D * M⁻¹ = M⁻¹ * D := calc
    D * M⁻¹ = M⁻¹ * (M * D) * M⁻¹ := by rw [nonsing_inv_mul_cancel_left _ _ hu]
    _ = M⁻¹ * D := by rw [hD, ← Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hu]
  have hb : μ b ≠ μ a := fun h ↦ hab (sub_eq_zero.2 h.symm)
  simpa [D, diagonal_mul, mul_diagonal, hb] using congr_fun₂ h a b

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
