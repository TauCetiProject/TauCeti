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

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.Order.Grade

/-!
# Raising, lowering and grading operators on a graded order

Let `α` be an `ℕ`-graded order and `K` a ring. The module of functions `α → K` contains the
vectors `e_x = Pi.single x 1`, which are a basis when `α` is finite, and the linear-algebraic
approach to Sperner theory studies operators on this module that move each `e_x` one level up or
one level down:

* `Module.End.IsOrderRaising U`: every `U e_x` is supported on the `y` with `x ⋖ y`;
* `Module.End.IsOrderLowering D`: every `D e_x` is supported on the `y` with `y ⋖ x`;
* `TauCeti.gradeOp K α R`, for a natural number `R`: the diagonal operator multiplying the
  coordinate at `x` by `2 * grade ℕ x - R`.

When `R` bounds the grades, `gradeOp K α R` is the Cartan element of the `sl₂`-actions of
Stanley and Proctor: its eigenvalues `2 i - R` on level `i` are symmetric about zero under
`i ↦ R - i`. The main results here are the two commutation relations of such an action that only
use the shape of the operators: on a finite graded order, a raising operator raises the eigenvalue
of `gradeOp K α R` by `2` and a lowering operator lowers it by `2`. Both relations need `α` to be
finite: on an infinite order, an operator that kills every finitely supported vector is vacuously
order-raising and order-lowering, but need not satisfy them. Over a domain of characteristic zero
the eigenspaces of `gradeOp K α R` are exactly the submodules
`TauCeti.piDegreePiece K (fun _ ↦ K) (grade ℕ) i` of vectors supported on the level of grade `i`,
which for finite `α` are the spans of the levels; this is how statements about `sl₂`-eigenspaces
become statements about the levels of `α`.

## Main results

* `Module.End.IsOrderRaising.mapsTo_piDegreePiece`: on a finite graded order, an order-raising
  operator maps the vectors supported on level `i` to vectors supported on level `i + 1`.
* `Module.End.IsOrderLowering.mapsTo_piDegreePiece`: on a finite graded order, an order-lowering
  operator maps the vectors supported on level `i + 1` to vectors supported on level `i`.
* `Module.End.IsOrderRaising.gradeOp_mul_sub_mul`: on a finite graded order, writing
  `H = gradeOp K α R`, `H * U - U * H = 2 • U` for an order-raising `U`.
* `Module.End.IsOrderLowering.gradeOp_mul_sub_mul`: on a finite graded order,
  `H * D - D * H = -(2 • D)` for an order-lowering `D`.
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

/-- If `U` is order-raising, then `U e_x` can only be nonzero at `y` when `y` covers `x`. -/
theorem IsOrderRaising.covBy {U : Module.End K (α → K)} (hU : U.IsOrderRaising) {x y : α}
    (h : U (Pi.single x 1) y ≠ 0) : x ⋖ y :=
  hU x y h

/-- If `D` is order-lowering, then `D e_x` can only be nonzero at `y` when `x` covers `y`. -/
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

/-- The operator `gradeOp K α R` multiplies `Pi.single x c`, the vector supported at `x` with
value `c`, by `2 * grade ℕ x - R`. -/
@[simp]
theorem gradeOp_single [DecidableEq α] (R : ℕ) (x : α) (c : K) :
    gradeOp K α R (Pi.single x c) = (2 * grade ℕ x - R : K) • Pi.single x c := by
  ext y
  rcases eq_or_ne y x with rfl | hyx
  · simp
  · simp [hyx]

/-- The commutator of `gradeOp K α R` with any operator `U`, evaluated on
`e_x = Pi.single x 1`: the value of `U e_x` at `y` is multiplied by twice the difference of the
grades of `y` and `x`. -/
theorem gradeOp_mul_sub_mul_apply_single [DecidableEq α] (R : ℕ) (U : Module.End K (α → K))
    (x y : α) :
    (gradeOp K α R * U - U * gradeOp K α R) (Pi.single x 1) y =
      2 * ((grade ℕ y : K) - grade ℕ x) * U (Pi.single x 1) y := by
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, gradeOp_single, map_smul,
    Pi.sub_apply, gradeOp_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Over a ring without zero divisors, a vector lies in the `μ`-eigenspace of `gradeOp K α R`
exactly when it is supported on elements `x` with `2 * grade ℕ x - R = μ`. -/
theorem mem_eigenspace_gradeOp_iff [NoZeroDivisors K] {R : ℕ} {μ : K} {v : α → K} :
    v ∈ (gradeOp K α R).eigenspace μ ↔ ∀ x, v x ≠ 0 → (2 * grade ℕ x - R : K) = μ := by
  simp only [Module.End.mem_eigenspace_iff, funext_iff, gradeOp_apply, Pi.smul_apply,
    smul_eq_mul]
  refine forall_congr' fun x ↦ ?_
  rw [← sub_eq_zero, ← sub_mul, mul_eq_zero, sub_eq_zero]
  exact or_iff_not_imp_right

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

/-- On a finite graded order, if the value of `U e_x` at `y` vanishes unless the grade of `y` is the
grade of `x` plus `c`, then `gradeOp K α R * U - U * gradeOp K α R = (2 * c) • U`. -/
theorem gradeOp_mul_sub_mul_of_grade_eq_add [DecidableEq α] [Finite α] {U : Module.End K (α → K)}
    {c : K} (hU : ∀ x y, U (Pi.single x 1) y ≠ 0 → (grade ℕ y : K) = grade ℕ x + c) (R : ℕ) :
    gradeOp K α R * U - U * gradeOp K α R = (2 * c) • U := by
  refine LinearMap.pi_ext' fun x ↦ LinearMap.ext_ring <| funext fun y ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.coe_single, gradeOp_mul_sub_mul_apply_single,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hxy : U (Pi.single x 1) y = 0
  · simp [hxy]
  · rw [hU x y hxy]
    ring

end CommRing

end TauCeti

namespace Module.End

open TauCeti

section Semiring

variable [Semiring K] [Preorder α] [GradeOrder ℕ α] [DecidableEq α] [Finite α]

/-- On a finite graded order, an operator maps the vectors supported on the level of grade `i`
to vectors supported on the level of grade `j` as soon as each `U e_x` with `x` of grade `i` is
supported on the level of grade `j`. -/
private theorem mapsTo_piDegreePiece_of_apply_single {U : Module.End K (α → K)} {i j : ℕ}
    (hU : ∀ x y, U (Pi.single x 1) y ≠ 0 → grade ℕ x = i → grade ℕ y = j) :
    Set.MapsTo U (piDegreePiece K (fun _ : α ↦ K) (grade ℕ) i)
      (piDegreePiece K (fun _ : α ↦ K) (grade ℕ) j) := by
  intro v hv
  rw [SetLike.mem_coe, mem_piDegreePiece_iff] at hv ⊢
  intro y hy
  cases nonempty_fintype α
  rw [← Finset.univ_sum_single v, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : grade ℕ x = i
  · have hsingle : Pi.single x (v x) = v x • Pi.single x (1 : K) := by
      simp [← Pi.single_smul']
    simp [hsingle, not_imp_comm.1 (hU x y) fun h ↦ hy (h hx)]
  · rw [hv x hx, Pi.single_zero, map_zero, Pi.zero_apply]

/-- On a finite graded order, an order-raising operator maps the vectors supported on the level
of grade `i` to vectors supported on the level of grade `i + 1`. -/
theorem IsOrderRaising.mapsTo_piDegreePiece {U : Module.End K (α → K)} (hU : U.IsOrderRaising)
    (i : ℕ) :
    Set.MapsTo U (piDegreePiece K (fun _ : α ↦ K) (grade ℕ) i)
      (piDegreePiece K (fun _ : α ↦ K) (grade ℕ) (i + 1)) :=
  mapsTo_piDegreePiece_of_apply_single fun _ _ h hx ↦ hx ▸ (hU.covBy h).grade_eq_add_one

/-- On a finite graded order, an order-lowering operator maps the vectors supported on the level
of grade `i + 1` to vectors supported on the level of grade `i`. -/
theorem IsOrderLowering.mapsTo_piDegreePiece {D : Module.End K (α → K)} (hD : D.IsOrderLowering)
    (i : ℕ) :
    Set.MapsTo D (piDegreePiece K (fun _ : α ↦ K) (grade ℕ) (i + 1))
      (piDegreePiece K (fun _ : α ↦ K) (grade ℕ) i) :=
  mapsTo_piDegreePiece_of_apply_single fun _ _ h hx ↦
    Nat.succ_injective <| (hD.covBy h).grade_eq_add_one.symm.trans hx

end Semiring

section CommRing

variable [CommRing K] [Preorder α] [GradeOrder ℕ α] [DecidableEq α] [Finite α]

/-- On a finite graded order, an order-raising operator raises the eigenvalue of the grading
operator by `2`: `gradeOp K α R * U - U * gradeOp K α R = 2 • U`. -/
theorem IsOrderRaising.gradeOp_mul_sub_mul {U : Module.End K (α → K)} (hU : U.IsOrderRaising)
    (R : ℕ) : gradeOp K α R * U - U * gradeOp K α R = 2 • U := by
  rw [gradeOp_mul_sub_mul_of_grade_eq_add (c := 1) fun x y h ↦ by
    rw [(hU.covBy h).grade_eq_add_one, Nat.cast_succ]]
  module

/-- On a finite graded order, an order-lowering operator lowers the eigenvalue of the grading
operator by `2`: `gradeOp K α R * D - D * gradeOp K α R = -(2 • D)`. -/
theorem IsOrderLowering.gradeOp_mul_sub_mul {D : Module.End K (α → K)} (hD : D.IsOrderLowering)
    (R : ℕ) : gradeOp K α R * D - D * gradeOp K α R = -(2 • D) := by
  rw [gradeOp_mul_sub_mul_of_grade_eq_add (c := -1) fun x y h ↦ by
    rw [(hD.covBy h).grade_eq_add_one]; push_cast; ring]
  module

end CommRing

end Module.End
