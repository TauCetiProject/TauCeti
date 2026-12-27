/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Algebra.Notation.Support

/-!
# Lifting functions of matrices along a map from a subring

Let `O` be a subring of a ring `A` and `π : O → R` a map. A function `f` of matrices over `R` lifts
to a function of matrices over `A` (`Subring.matrixLift`): the lift is `f (π M)` at a matrix `M`
with entries in `O`, and `0` at a matrix with an entry outside `O`.

## Main definitions

* `Subring.matrixLift`: the lift of a function of matrices along a map `π : O → R`.

## Main results

* `Subring.matrixLift_map`, `Subring.matrixLift_of_not_forall_mem`: the values of the lift.
* `Subring.exists_map_eq_of_matrixLift_ne_zero`: a matrix where the lift does not vanish comes from
  a matrix over `O`.
* `Subring.matrixLift_submatrix`: lifting commutes with reindexing along surjective maps.

## References

Adapted from `New.liftIntegralFn` in `src/Lib/General/LinearAlgebra/IntegralLattices.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the functions are complex valued.
`Subring.matrixLift_submatrix` is adapted from a step of `New.Exchange.exchange_theorem` in
`src/New/Determinant/Exchange/TheoremForPartners.lean` of the same repository.
-/

public section

open Matrix

namespace Subring

variable {A R C m n : Type*} [NonAssocRing A] (O : Subring A) [Zero C]
  (π : O → R) (f : Matrix m n R → C)

/-- The lift of a function `f` of matrices over `R` along `π : O → R`, for a subring `O` of `A`:
the function of matrices over `A` that is `f (π M)` at a matrix `M` with entries in `O`, and `0` at
a matrix with an entry outside `O`. -/
noncomputable def matrixLift : Matrix m n A → C :=
  Function.extend (fun M : Matrix m n O ↦ M.map Subtype.val) (fun M ↦ f (M.map π)) 0

/-- The lift is the extension by zero of `M ↦ f (π M)` from the matrices over `O`. -/
theorem matrixLift_def : O.matrixLift π f =
    Function.extend (fun M : Matrix m n O ↦ M.map Subtype.val) (fun M ↦ f (M.map π)) 0 :=
  (rfl)

/-- At a matrix with entries in `O`, the lift is `f` of the image under `π`. -/
@[simp]
theorem matrixLift_map (M : Matrix m n O) : O.matrixLift π f (M.map Subtype.val) = f (M.map π) :=
  (Matrix.map_injective O.subtype_injective).extend_apply _ _ M

/-- At a matrix `x` with entries in `O`, the lift is `f` of the image of `x` under `π`. The priority
is low so that `matrixLift_map` is used first at a matrix `M.map Subtype.val`. -/
@[simp low]
theorem matrixLift_of_forall_mem {x : Matrix m n A} (hx : ∀ i j, x i j ∈ O) :
    O.matrixLift π f x = f (of fun i j ↦ π ⟨x i j, hx i j⟩) :=
  O.matrixLift_map π f (of fun i j ↦ ⟨x i j, hx i j⟩)

/-- At a matrix with an entry outside `O`, the lift vanishes. -/
@[simp]
theorem matrixLift_of_not_forall_mem {x : Matrix m n A} (hx : ¬∀ i j, x i j ∈ O) :
    O.matrixLift π f x = 0 :=
  Function.extend_apply' _ _ _ fun ⟨M, hM⟩ ↦ hx fun i j ↦ hM ▸ (M i j).property

variable {O π f} in
/-- A matrix where the lift does not vanish comes from a matrix `M` over `O` with
`f (π M) ≠ 0`. -/
theorem exists_map_eq_of_matrixLift_ne_zero {x : Matrix m n A} (hx : O.matrixLift π f x ≠ 0) :
    ∃ M : Matrix m n O, M.map Subtype.val = x ∧ f (M.map π) ≠ 0 := by
  rw [matrixLift_def, ← Function.mem_support] at hx
  obtain ⟨M, hM, he⟩ := Function.support_extend_zero_subset hx
  exact ⟨M, he, hM⟩

/-- Lifting commutes with reindexing along surjective maps: the lift of `M ↦ f (M.submatrix r c)`
is the lift of `f` composed with `x ↦ x.submatrix r c`. -/
theorem matrixLift_submatrix {m' n' : Type*} {r : m → m'} {c : n → n'}
    (hr : Function.Surjective r) (hc : Function.Surjective c) (x : Matrix m' n' A) :
    O.matrixLift π (fun M ↦ f (M.submatrix r c)) x = O.matrixLift π f (x.submatrix r c) := by
  by_cases hx : ∀ i j, x i j ∈ O
  · obtain ⟨M, rfl⟩ : ∃ M : Matrix m' n' O, M.map Subtype.val = x :=
      ⟨of fun i j ↦ ⟨x i j, hx i j⟩, rfl⟩
    simp only [submatrix_map, matrixLift_map]
  · rw [matrixLift_of_not_forall_mem _ _ _ hx, matrixLift_of_not_forall_mem _ _ _]
    intro h
    obtain ⟨i, j, hij⟩ : ∃ i j, x i j ∉ O := by simpa using hx
    obtain ⟨i', rfl⟩ := hr i
    obtain ⟨j', rfl⟩ := hc j
    exact hij (h i' j')

end Subring
