/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Sl2
public import TauCeti.Order.Grade.Operator
public import TauCeti.Order.Peck.Basic

import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Lie.Sl2.Lefschetz
import TauCeti.Order.Peck.Stanley

/-!
# Proctor structures

A *Proctor structure* of total rank `R` on a finite `ℕ`-graded order `α` is a pair `(U, D)` of
linear operators on `α → K`, with `U` order-raising and `D` order-lowering, whose commutator
`U * D - D * U` is the grading operator `TauCeti.gradeOp K α R`, multiplying `Pi.single x 1` by
`2 * grade ℕ x - R`. Proctor showed that such a pair turns the order into a representation of
`sl₂` compatible with the grading, and that the hard-Lefschetz property of `sl₂`-representations
then makes the order Peck. Over a field of characteristic zero, this file applies Stanley's
criterion to conclude that the order is Peck.

Together with the two commutation relations of `TauCeti.Order.Grade.Operator`, which hold for
any raising and any lowering operator, the defining relation says that
`(gradeOp K α R, U, D)` satisfies the commutation relations of an `sl₂`-triple, and is one in
Mathlib's sense, `IsSl2Triple`, whenever `gradeOp K α R ≠ 0`. Here `Module.End K (α → K)` is
regarded as a Lie ring through the commutator bracket `LieRing.ofAssociativeRing`.

Over a field of characteristic zero the three relations are the hypotheses of the bijectivity
theorem `TauCeti.Sl2.bijOn_e_pow_eigenspace_neg`, and the eigenspaces of `gradeOp K α R` are the
submodules `TauCeti.piDegreePiece K (fun _ ↦ K) (grade ℕ) i` of vectors supported on a single
level, the spans of the levels. So for `2 i ≤ R` the power `U ^ (R - 2 i)` maps the span of
level `i` bijectively onto the span of level `R - i`, which is the hypothesis of Stanley's
criterion for the Peck property; and every element has grade at most `R`, since the level of a
larger grade `g` would be in bijection with the empty level `R - g`.

## Main definitions

* `Module.End.IsProctorStructure U D R`: `U` is order-raising, `D` is order-lowering, and
  `U * D - D * U = gradeOp K α R`.

## Main results

* `Module.End.IsProctorStructure.isSl2Triple`: a Proctor structure with nonzero grading operator
  is an `sl₂`-triple `(gradeOp K α R, U, D)`.
* `Module.End.IsProctorStructure.bijOn_pow_piDegreePiece`: for `2 i ≤ R`, `U ^ (R - 2 i)` maps
  the span of level `i` bijectively onto the span of level `R - i`.
* `Module.End.IsProctorStructure.grade_le`: over a domain of characteristic zero, the total
  rank of a Proctor structure bounds every grade.
* `Module.End.IsProctorStructure.isPeck`: a finite graded preorder with a Proctor structure
  over a field of characteristic zero is Peck.

## References

* R. A. Proctor, *Representations of sl(2, ℂ) on posets and the Sperner property*, SIAM J.
  Algebraic Discrete Methods 3 (1982), 275–280.
* R. P. Stanley, *Weyl groups, the hard Lefschetz theorem, and the Sperner property*, SIAM J.
  Algebraic Discrete Methods 1 (1980), 168–184.
-/

public section

open TauCeti

variable {K α : Type*}

namespace Module.End

section CommRing

variable [CommRing K] [Preorder α] [GradeOrder ℕ α] [DecidableEq α]

/-- A *Proctor structure* of total rank `R` on the graded order `α` is a pair of operators
`(U, D)` on `α → K` such that `U` is order-raising, `D` is order-lowering, and the commutator
`U * D - D * U` is the grading operator `gradeOp K α R`. -/
structure IsProctorStructure (U D : Module.End K (α → K)) (R : ℕ) : Prop where
  /-- The first operator is order-raising. -/
  isOrderRaising : U.IsOrderRaising
  /-- The second operator is order-lowering. -/
  isOrderLowering : D.IsOrderLowering
  /-- The commutator of the two operators is the grading operator of total rank `R`. -/
  mul_sub_mul : U * D - D * U = gradeOp K α R

variable [Finite α] {U D : Module.End K (α → K)} {R : ℕ}

section Sl2

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A Proctor structure `(U, D)` of total rank `R` whose grading operator `gradeOp K α R` is
nonzero is an `sl₂`-triple `(gradeOp K α R, U, D)` for the commutator Lie ring structure on
`Module.End K (α → K)`. -/
theorem IsProctorStructure.isSl2Triple (h : U.IsProctorStructure D R) (hR : gradeOp K α R ≠ 0) :
    IsSl2Triple (gradeOp K α R) U D where
  h_ne_zero := hR
  lie_e_f := by rw [LieRing.of_associative_ring_bracket, h.mul_sub_mul]
  lie_h_e_nsmul := by
    rw [LieRing.of_associative_ring_bracket, h.isOrderRaising.gradeOp_mul_sub_mul]
  lie_h_f_nsmul := by
    rw [LieRing.of_associative_ring_bracket, h.isOrderLowering.gradeOp_mul_sub_mul]

end Sl2

/-- Over a domain of characteristic zero, the total rank of a Proctor structure bounds the grade
of every element. -/
theorem IsProctorStructure.grade_le [IsDomain K] [CharZero K] (h : U.IsProctorStructure D R)
    (x : α) : grade ℕ x ≤ R := by
  by_contra! hx
  set k := 2 * grade ℕ x - R
  have hk : (k : K) = 2 * grade ℕ x - R := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  -- The basis vector of `x` is a `k`-eigenvector of the grading operator, on which `D ^ k` is
  -- injective.
  have hx1 : Pi.single x 1 ∈ (gradeOp K α R).eigenspace (k : K) :=
    mem_eigenspace_gradeOp_iff.2 fun y hy ↦ by
      obtain rfl : y = x := by_contra fun hyx ↦ hy (Pi.single_eq_of_ne hyx 1)
      rw [hk]
  -- But `D ^ k` sends it to the `(-k)`-eigenspace, which is zero: no grade `g'` satisfies
  -- `2 g' - R = R - 2 g`.
  have hD := Sl2.f_pow_apply_mem_eigenspace (h.isOrderLowering.gradeOp_mul_sub_mul R) hx1 k
  have h0 : (D ^ k) (Pi.single x 1) = 0 := funext fun y ↦ by_contra fun hy ↦ by
    have hy := mem_eigenspace_gradeOp_iff.1 hD y hy
    rw [hk] at hy
    have : ((2 * grade ℕ y + 2 * grade ℕ x : ℕ) : K) = ((2 * R : ℕ) : K) := by
      push_cast
      linear_combination hy
    have := Nat.cast_injective this
    omega
  have h1 := Sl2.injOn_f_pow_eigenspace (h.isOrderRaising.gradeOp_mul_sub_mul R)
    (h.isOrderLowering.gradeOp_mul_sub_mul R) h.mul_sub_mul le_rfl hx1 (zero_mem _)
    (h0.trans (map_zero _).symm)
  exact one_ne_zero (Pi.single_eq_zero_iff.1 h1)

end CommRing

section Field

variable [Field K] [CharZero K] [Preorder α] [GradeOrder ℕ α] [DecidableEq α] [Finite α]
  {U D : Module.End K (α → K)} {R : ℕ}

/-- **Proctor structures satisfy Stanley's hypothesis.** If `(U, D)` is a Proctor structure of
total rank `R` over a field of characteristic zero and `2 i ≤ R`, then `U ^ (R - 2 i)` maps the
vectors supported on the level of grade `i` bijectively onto the vectors supported on the level
of grade `R - i`. -/
theorem IsProctorStructure.bijOn_pow_piDegreePiece (h : U.IsProctorStructure D R) {i : ℕ}
    (hi : 2 * i ≤ R) :
    Set.BijOn (U ^ (R - 2 * i)) (piDegreePiece K (fun _ : α ↦ K) (grade ℕ) i : Set (α → K))
      (piDegreePiece K (fun _ : α ↦ K) (grade ℕ) (R - i)) := by
  have hbij := Sl2.bijOn_e_pow_eigenspace_neg (h.isOrderRaising.gradeOp_mul_sub_mul R)
    (h.isOrderLowering.gradeOp_mul_sub_mul R) h.mul_sub_mul (R - 2 * i)
  rwa [show -((R - 2 * i : ℕ) : K) = 2 * i - R by push_cast [hi]; ring,
    show ((R - 2 * i : ℕ) : K) = 2 * (R - i : ℕ) - R by
      push_cast [hi, show i ≤ R by omega]; ring,
    eigenspace_gradeOp, eigenspace_gradeOp] at hbij

omit [Finite α] in
/-- **Proctor's criterion.** A finite graded preorder with a Proctor structure of total rank
`R` over a field of characteristic zero is Peck with rank bound `R`. -/
theorem IsProctorStructure.isPeck [Fintype α] (h : U.IsProctorStructure D R) : IsPeck α R :=
  h.isOrderRaising.isPeck_of_bijOn h.grade_le h.bijOn_pow_piDegreePiece

end Field

end Module.End
