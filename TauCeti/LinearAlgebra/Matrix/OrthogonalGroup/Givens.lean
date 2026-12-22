/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.LinearCombination

/-!
# Givens rotations

A plane (Givens) rotation in the coordinates `p ≠ q` changes only the entries `p` and `q` of a
vector, by `x_p ↦ c x_p + s x_q` and `x_q ↦ -s x_p + c x_q`. For `c² + s² = 1` it is an
orthogonal matrix. When `p = q`, the matrix instead scales coordinate `p` by `c` and leaves all
other coordinates unchanged.

## Main definitions

* `TauCeti.givens p q c s`: the plane rotation matrix in the coordinates `p`, `q`.

## Main results

* `TauCeti.givens_mulVec_apply_left`, `TauCeti.givens_mulVec_apply_right`,
  `TauCeti.givens_mulVec_apply_of_ne`: the action of a plane rotation;
  `TauCeti.givens_self_mulVec_apply_self`: for `p = q`, entry `p` is scaled by `c`.
* `TauCeti.givens_transpose`: the transpose of a plane rotation is the rotation by `-s`.
* `TauCeti.givens_transpose_mul_self`, `TauCeti.givens_mul_transpose_self`,
  `TauCeti.givens_mem_orthogonalGroup`: a plane rotation with `c² + s² = 1` is orthogonal.
-/

public section

open Matrix

namespace TauCeti

variable {ι R : Type*} [DecidableEq ι]

/-- For `p ≠ q`, the Givens matrix is the identity with the block on coordinates `(p, q)`
replaced by `[[c, s], [-s, c]]`. For `p = q`, it is the identity with entry `(p, p)` set to `c`. -/
def givens [Zero R] [One R] [Neg R] (p q : ι) (c s : R) : Matrix ι ι R :=
  Matrix.of fun i j ↦
    if i = p ∧ j = p ∨ i = q ∧ j = q then c
    else if i = p ∧ j = q then s
    else if i = q ∧ j = p then -s
    else if i = j then 1 else 0

/-- The entries of `givens p q c s`. -/
theorem givens_apply [Zero R] [One R] [Neg R] (p q : ι) (c s : R) (i j : ι) :
    givens p q c s i j =
      if i = p ∧ j = p ∨ i = q ∧ j = q then c
      else if i = p ∧ j = q then s
      else if i = q ∧ j = p then -s
      else if i = j then 1 else 0 := (rfl)

/-- The transpose of a plane rotation is the rotation by `-s`. -/
@[simp]
theorem givens_transpose [Ring R] (p q : ι) (c s : R) :
    (givens p q c s)ᵀ = givens p q c (-s) := by
  ext i j
  simp only [transpose_apply, givens_apply, neg_neg]
  by_cases hip : i = p <;> by_cases hiq : i = q <;> by_cases hjp : j = p <;>
    by_cases hjq : j = q <;> simp_all [eq_comm]

section MulVec

variable [Fintype ι] [NonAssocRing R] {p q : ι} (c s : R) (x : ι → R)

/-- A plane rotation replaces the entry `p` by `c x_p + s x_q`. -/
@[simp]
theorem givens_mulVec_apply_left (hpq : p ≠ q) :
    (givens p q c s *ᵥ x) p = c * x p + s * x q := by
  rw [mulVec, dotProduct, Fintype.sum_eq_add p q hpq fun j hj ↦ ?_]
  · simp [givens_apply, hpq, Ne.symm hpq]
  · simp [givens_apply, hpq, hj.1, hj.2, Ne.symm hj.1]

/-- A plane rotation replaces the entry `q` by `-s x_p + c x_q`. -/
@[simp]
theorem givens_mulVec_apply_right (hpq : p ≠ q) :
    (givens p q c s *ᵥ x) q = -(s * x p) + c * x q := by
  rw [mulVec, dotProduct, Fintype.sum_eq_add p q hpq fun j hj ↦ ?_]
  · simp [givens_apply, hpq, Ne.symm hpq]
  · simp [givens_apply, Ne.symm hpq, hj.1, hj.2, Ne.symm hj.2]

/-- A plane rotation fixes the entries other than `p` and `q`. -/
@[simp]
theorem givens_mulVec_apply_of_ne {i : ι} (hp : i ≠ p) (hq : i ≠ q) :
    (givens p q c s *ᵥ x) i = x i := by
  rw [mulVec, dotProduct, Fintype.sum_eq_single i fun j hj ↦ ?_]
  · simp [givens_apply, hp, hq]
  · simp [givens_apply, hp, hq, Ne.symm hj]

/-- For `p = q`, the Givens matrix scales entry `p` of `x` by `c`. -/
@[simp]
theorem givens_self_mulVec_apply_self : (givens p p c s *ᵥ x) p = c * x p := by
  rw [mulVec, dotProduct, Fintype.sum_eq_single p fun j hj ↦ ?_]
  · simp [givens_apply]
  · simp [givens_apply, hj, Ne.symm hj]

end MulVec

/-- **A plane rotation is orthogonal**: for `p ≠ q` and `c² + s² = 1`,
`(givens p q c s)ᵀ * givens p q c s = 1`. -/
theorem givens_transpose_mul_self [Fintype ι] [CommRing R] {p q : ι} {c s : R} (hpq : p ≠ q)
    (hcs : c ^ 2 + s ^ 2 = 1) : (givens p q c s)ᵀ * givens p q c s = 1 := by
  refine ext_iff_mulVec.2 fun x ↦ funext fun i ↦ ?_
  rw [givens_transpose, ← mulVec_mulVec, one_mulVec]
  by_cases hip : i = p
  · subst hip
    simp only [givens_mulVec_apply_left _ _ _ hpq, givens_mulVec_apply_right _ _ _ hpq]
    linear_combination x i * hcs
  by_cases hiq : i = q
  · subst hiq
    simp only [givens_mulVec_apply_left _ _ _ hpq, givens_mulVec_apply_right _ _ _ hpq]
    linear_combination x i * hcs
  simp only [givens_mulVec_apply_of_ne _ _ _ hip hiq]

/-- **A plane rotation is orthogonal**, the right-sided form: for `p ≠ q` and `c² + s² = 1`,
`givens p q c s * (givens p q c s)ᵀ = 1`. -/
theorem givens_mul_transpose_self [Fintype ι] [CommRing R] {p q : ι} {c s : R} (hpq : p ≠ q)
    (hcs : c ^ 2 + s ^ 2 = 1) : givens p q c s * (givens p q c s)ᵀ = 1 := by
  simpa using givens_transpose_mul_self (s := -s) hpq (by rwa [neg_sq])

/-- For `p ≠ q` and `c² + s² = 1`, the plane rotation `givens p q c s` lies in the orthogonal
group. -/
theorem givens_mem_orthogonalGroup [Fintype ι] [CommRing R] {p q : ι} {c s : R} (hpq : p ≠ q)
    (hcs : c ^ 2 + s ^ 2 = 1) : givens p q c s ∈ Matrix.orthogonalGroup ι R :=
  (mem_orthogonalGroup_iff ι R).2 (givens_mul_transpose_self hpq hcs)

end TauCeti
