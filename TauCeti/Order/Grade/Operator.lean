/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Order.Grade
public import TauCeti.Algebra.DirectSum.PiDegree

import Mathlib.Tactic.Ring
import TauCeti.Order.Grade

/-!
# Raising, lowering and grading operators on a graded order

Let `α` be an `ℕ`-graded order and `K` a ring. The functions `α → K` form a free module with
basis vectors `e_x = Pi.single x 1`, and the linear-algebraic approach to Sperner theory studies
operators on this module that move each basis vector one level up or one level down:

* `Module.End.IsOrderRaising U`: every `U e_x` is a combination of the `e_y` with `x ⋖ y`;
* `Module.End.IsOrderLowering D`: every `D e_x` is a combination of the `e_y` with `y ⋖ x`;
* `TauCeti.gradeOp K α R`, for a natural number `R`: the diagonal operator multiplying `e_x`
  by `2 * grade ℕ x - R`.

When `R` bounds the grades, `gradeOp K α R` is the Cartan element of the `sl₂`-actions of
Stanley and Proctor: its eigenvalues `2 i - R` on level `i` are symmetric about zero under
`i ↦ R - i`. The main results here are the two commutation relations of such an action that only
use the shape of the operators: a raising operator raises the eigenvalue of `gradeOp K α R` by
`2` and a lowering operator lowers it by `2`. Over a domain of characteristic zero the
eigenspaces of `gradeOp K α R` are exactly the spans of the levels, the submodules
`TauCeti.piDegreePiece K (fun _ ↦ K) (grade ℕ) i` of vectors supported on the level of grade
`i`; this is how statements about `sl₂`-eigenspaces become statements about the levels of `α`.

## Main results

* `Module.End.IsOrderRaising.gradeOp_mul_sub_mul`: writing `H = gradeOp K α R`,
  `H * U - U * H = 2 • U` for an order-raising `U`.
* `Module.End.IsOrderLowering.gradeOp_mul_sub_mul`: `H * D - D * H = -(2 • D)` for an
  order-lowering `D`.
* `TauCeti.eigenspace_gradeOp`: the `(2 i - R)`-eigenspace of `gradeOp K α R` consists of the
  vectors supported on the level of grade `i`.
* `TauCeti.gradeOp_eq_zero_iff`: in characteristic zero, `gradeOp K α R` vanishes exactly when
  every element has grade `R / 2`, the case in which it cannot be the Cartan element of an
  `sl₂`-triple.

## References

* R. A. Proctor, *Representations of sl(2, ℂ) on posets and the Sperner property*, SIAM J.
  Algebraic Discrete Methods 3 (1982), 275–280.
* R. P. Stanley, *Algebraic Combinatorics: Walks, Trees, Tableaux, and More*, Springer, 2013,
  Chapter 4.
-/

public section

variable {K α : Type*}

namespace Module.End

section Semiring

variable [Semiring K] [Preorder α] [DecidableEq α]

/-- A linear operator `U` on `α → K` is *order-raising* if, for every `x`, the vector
`U (Pi.single x 1)` is supported on elements covering `x`. -/
def IsOrderRaising (U : Module.End K (α → K)) : Prop :=
  ∀ x y : α, U (Pi.single x 1) y ≠ 0 → x ⋖ y

/-- A linear operator `D` on `α → K` is *order-lowering* if, for every `x`, the vector
`D (Pi.single x 1)` is supported on elements covered by `x`. -/
def IsOrderLowering (D : Module.End K (α → K)) : Prop :=
  ∀ x y : α, D (Pi.single x 1) y ≠ 0 → y ⋖ x

theorem isOrderRaising_iff {U : Module.End K (α → K)} :
    U.IsOrderRaising ↔ ∀ x y : α, U (Pi.single x 1) y ≠ 0 → x ⋖ y := Iff.rfl

theorem isOrderLowering_iff {D : Module.End K (α → K)} :
    D.IsOrderLowering ↔ ∀ x y : α, D (Pi.single x 1) y ≠ 0 → y ⋖ x := Iff.rfl

/-- If `U` is order-raising, then `e_y` can only occur in `U e_x` when `y` covers `x`. -/
theorem IsOrderRaising.covBy {U : Module.End K (α → K)} (hU : U.IsOrderRaising) {x y : α}
    (h : U (Pi.single x 1) y ≠ 0) : x ⋖ y :=
  hU x y h

/-- If `D` is order-lowering, then `e_y` can only occur in `D e_x` when `x` covers `y`. -/
theorem IsOrderLowering.covBy {D : Module.End K (α → K)} (hD : D.IsOrderLowering) {x y : α}
    (h : D (Pi.single x 1) y ≠ 0) : y ⋖ x :=
  hD x y h

end Semiring

end Module.End

namespace TauCeti

section CommRing

variable [CommRing K] [Preorder α] [GradeOrder ℕ α]

/-- The grading operator of total rank `R` on `α → K`: the diagonal operator multiplying the
coordinate at `x` by `2 * grade ℕ x - R`. On the level of grade `i` it acts by the scalar
`2 i - R`. -/
def gradeOp (K α : Type*) [CommRing K] [Preorder α] [GradeOrder ℕ α] (R : ℕ) :
    Module.End K (α → K) :=
  LinearMap.mulLeft K fun x ↦ 2 * (grade ℕ x : K) - R

@[simp]
theorem gradeOp_apply (R : ℕ) (v : α → K) (x : α) :
    gradeOp K α R v x = (2 * grade ℕ x - R : K) * v x := (rfl)

/-- Each basis vector `Pi.single x c` is an eigenvector of `gradeOp K α R`, with eigenvalue
`2 * grade ℕ x - R`. -/
@[simp]
theorem gradeOp_single [DecidableEq α] (R : ℕ) (x : α) (c : K) :
    gradeOp K α R (Pi.single x c) = (2 * grade ℕ x - R : K) • Pi.single x c := by
  ext y
  rcases eq_or_ne y x with rfl | hyx
  · simp
  · simp [hyx]

/-- The commutator of `gradeOp K α R` with any operator `U`, evaluated on a basis vector: the
coefficient of `e_y` in `U e_x` is multiplied by twice the difference of the grades of `y`
and `x`. -/
theorem gradeOp_mul_sub_mul_apply_single [DecidableEq α] (R : ℕ) (U : Module.End K (α → K))
    (x y : α) :
    (gradeOp K α R * U - U * gradeOp K α R) (Pi.single x 1) y =
      2 * ((grade ℕ y : K) - grade ℕ x) * U (Pi.single x 1) y := by
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, gradeOp_single, map_smul,
    Pi.sub_apply, gradeOp_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Over a ring without zero divisors, a vector is a `μ`-eigenvector of `gradeOp K α R` exactly
when it is supported on elements `x` with `2 * grade ℕ x - R = μ`. -/
theorem mem_eigenspace_gradeOp_iff [NoZeroDivisors K] {R : ℕ} {μ : K} {v : α → K} :
    v ∈ (gradeOp K α R).eigenspace μ ↔ ∀ x, v x ≠ 0 → (2 * grade ℕ x - R : K) = μ := by
  simp only [Module.End.mem_eigenspace_iff, funext_iff, gradeOp_apply, Pi.smul_apply,
    smul_eq_mul, ← sub_eq_zero (b := μ * _), ← sub_mul, mul_eq_zero, sub_eq_zero]
  exact forall_congr' fun x ↦ or_iff_not_imp_right

/-- Over a domain of characteristic zero, the `(2 i - R)`-eigenspace of the grading operator of
total rank `R` consists of the vectors supported on the level of grade `i`. -/
theorem eigenspace_gradeOp [NoZeroDivisors K] [CharZero K] (R i : ℕ) :
    (gradeOp K α R).eigenspace (2 * i - R : K) = piDegreePiece K (fun _ ↦ K) (grade ℕ) i := by
  ext v
  rw [mem_eigenspace_gradeOp_iff, mem_piDegreePiece_iff]
  have hiff (x : α) : (2 * grade ℕ x - R : K) = 2 * i - R ↔ grade ℕ x = i := by
    rw [sub_left_inj, mul_right_inj' two_ne_zero, Nat.cast_inj]
  simp only [hiff]
  exact forall_congr' fun x ↦ not_imp_comm

/-- In characteristic zero, the grading operator of total rank `R` vanishes exactly when every
element has grade `R / 2`, that is, `2 * grade ℕ x = R` for all `x`. -/
theorem gradeOp_eq_zero_iff [CharZero K] {R : ℕ} :
    gradeOp K α R = 0 ↔ ∀ x : α, 2 * grade ℕ x = R := by
  classical
  refine ⟨fun h x ↦ ?_, fun h ↦ LinearMap.ext fun v ↦ funext fun x ↦ ?_⟩
  · have hx := congrFun (LinearMap.congr_fun h (Pi.single x 1)) x
    simp only [gradeOp_apply, Pi.single_eq_same, mul_one, LinearMap.zero_apply, Pi.zero_apply,
      sub_eq_zero] at hx
    exact_mod_cast hx
  · simp [← h x]

end CommRing

end TauCeti

namespace Module.End

open TauCeti

variable [CommRing K] [Preorder α] [GradeOrder ℕ α] [DecidableEq α] [Finite α]

/-- An order-raising operator raises the eigenvalue of the grading operator by `2`:
`gradeOp K α R * U - U * gradeOp K α R = 2 • U`. -/
theorem IsOrderRaising.gradeOp_mul_sub_mul {U : Module.End K (α → K)} (hU : U.IsOrderRaising)
    (R : ℕ) : gradeOp K α R * U - U * gradeOp K α R = 2 • U := by
  refine LinearMap.pi_ext' fun x ↦ LinearMap.ext_ring <| funext fun y ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.coe_single, gradeOp_mul_sub_mul_apply_single,
    LinearMap.comp_apply, LinearMap.coe_single, LinearMap.smul_apply, Pi.smul_apply]
  by_cases hxy : U (Pi.single x 1) y = 0
  · simp [hxy]
  · rw [(hU.covBy hxy).grade_eq_add_one]
    push_cast
    ring

/-- An order-lowering operator lowers the eigenvalue of the grading operator by `2`:
`gradeOp K α R * D - D * gradeOp K α R = -(2 • D)`. -/
theorem IsOrderLowering.gradeOp_mul_sub_mul {D : Module.End K (α → K)} (hD : D.IsOrderLowering)
    (R : ℕ) : gradeOp K α R * D - D * gradeOp K α R = -(2 • D) := by
  refine LinearMap.pi_ext' fun x ↦ LinearMap.ext_ring <| funext fun y ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.coe_single, gradeOp_mul_sub_mul_apply_single,
    LinearMap.comp_apply, LinearMap.coe_single, LinearMap.neg_apply, LinearMap.smul_apply,
    Pi.neg_apply, Pi.smul_apply]
  by_cases hxy : D (Pi.single x 1) y = 0
  · simp [hxy]
  · rw [(hD.covBy hxy).grade_eq_add_one]
    push_cast
    ring

end Module.End
