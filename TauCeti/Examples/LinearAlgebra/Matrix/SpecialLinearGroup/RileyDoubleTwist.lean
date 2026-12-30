/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Riley.DoubleTwist

/-!
# Riley's polynomial of small double twist knots

Riley's polynomial of `J(k, 2n)` in the variables `u = X 0` and `y = l ^ 2 + l⁻¹ ^ 2 = X 1`:

* for the unknot `J(1, 2)` it is `1`, so in every representation of the presented group
  `⟨a, b | a (a b) = (a b) b⟩` in `SL₂` of an algebraically closed field `a` and `b` commute;
* for the trefoil `J(2, 2)` it is `y - 1 - u`;
* for the figure-eight knot `J(2, -2)` it is `u ^ 2 + (3 - y) u + 3 - y`;
* for `J(4, 2)` and `J(2, 4)`, two presentations of the group of the same knot by different pairs
  of meridians, it is a cubic in `u`. The two cubics differ, but agree at `u = 0`.

The trefoil value also distinguishes the two homomorphisms from the free group to `SL₂(𝔽₂)` given
by Riley's pair at `l = 1`: at `u = 1` it extends to the trefoil group, and at `u = 0` it does not.
-/

public section

open Matrix MvPolynomial
open scoped MatrixGroups

namespace TauCeti.RileyDoubleTwistExamples

private theorem phi_neg_one : doubleTwistPhi ℤ (-1) = 1 := by
  simpa using doubleTwistPhi_two_mul_add_one (R := ℤ) (-1)

private theorem phi_zero : doubleTwistPhi ℤ 0 = 0 := by
  simpa using doubleTwistPhi_two_mul (R := ℤ) 0

private theorem phi_one : doubleTwistPhi ℤ 1 = 1 := by
  simpa using doubleTwistPhi_two_mul_add_one (R := ℤ) 0

private theorem phi_neg_two : doubleTwistPhi ℤ (-2) = -1 := by
  simpa using doubleTwistPhi_two_mul (R := ℤ) (-1)

private theorem phi_three : doubleTwistPhi ℤ 3 = Polynomial.X - 1 := by
  simpa using doubleTwistPhi_two_mul_add_one (R := ℤ) 1

private theorem phi_neg_four : doubleTwistPhi ℤ (-4) = -Polynomial.X := by
  have h := doubleTwistPhi_two_mul (R := ℤ) (-2)
  rwa [Polynomial.Chebyshev.S_neg_sub_one, show (2 : ℤ) - 1 = 1 by norm_num,
    Polynomial.Chebyshev.S_one, show (2 : ℤ) * -2 = -4 by norm_num] at h

/-- The trace polynomial of `w_2 = a b⁻¹ a⁻¹ b`. -/
theorem doubleTwistRileyTrace_two :
    doubleTwistRileyTrace 2 = X 0 ^ 2 + (2 - X 1) * X 0 + 2 := by
  rw [doubleTwistRileyTrace_def, phi_neg_two, show (2 : ℤ) + 1 = 3 by norm_num,
    show (2 : ℤ) - 1 = 1 by norm_num, phi_three, phi_one]
  simp only [map_neg, map_one, map_sub, Polynomial.aeval_X]
  ring

/-- Riley's polynomial of the trefoil `J(2, 2)` is `y - 1 - u`. -/
theorem doubleTwistRileyPolynomial_two_one : doubleTwistRileyPolynomial 2 1 = X 1 - 1 - X 0 := by
  rw [doubleTwistRileyPolynomial_one, doubleTwistRileyScalar_def, phi_neg_two,
    show (2 : ℤ) - 1 = 1 by norm_num, phi_one]
  simp only [map_neg, map_one]
  ring

/-- Riley's polynomial of the figure-eight knot `J(2, -2)` is `u ^ 2 + (3 - y) u + 3 - y`. -/
theorem doubleTwistRileyPolynomial_two_neg_one :
    doubleTwistRileyPolynomial 2 (-1) = X 0 ^ 2 + (3 - X 1) * X 0 + 3 - X 1 := by
  have h := doubleTwistRileyPolynomial_add_one 2 0
  rw [zero_add, zero_sub, doubleTwistRileyPolynomial_two_one,
    doubleTwistRileyPolynomial_zero, doubleTwistRileyTrace_two] at h
  linear_combination h

/-- Riley's polynomial of `J(2, 4)`. -/
theorem doubleTwistRileyPolynomial_two_two :
    doubleTwistRileyPolynomial 2 2 =
      -X 0 ^ 3 + (2 * X 1 - 3) * X 0 ^ 2 - (X 1 ^ 2 - 3 * X 1 + 4) * X 0 + 2 * X 1 - 3 := by
  have h := doubleTwistRileyPolynomial_add_one 2 1
  rw [one_add_one_eq_two, sub_self, doubleTwistRileyPolynomial_two_one,
    doubleTwistRileyPolynomial_zero, doubleTwistRileyTrace_two] at h
  linear_combination h

/-- Riley's polynomial of `J(4, 2)`. -/
theorem doubleTwistRileyPolynomial_four_one :
    doubleTwistRileyPolynomial 4 1 =
      -X 0 ^ 3 + (X 1 - 5) * X 0 ^ 2 + (3 * X 1 - 8) * X 0 + 2 * X 1 - 3 := by
  rw [doubleTwistRileyPolynomial_one, doubleTwistRileyScalar_def, phi_neg_four,
    show (4 : ℤ) - 1 = 3 by norm_num, phi_three]
  simp only [map_neg, map_one, map_sub, Polynomial.aeval_X]
  ring

/-- Riley's polynomial of the unknot `J(1, 2)` is `1`. -/
theorem doubleTwistRileyPolynomial_one_one : doubleTwistRileyPolynomial 1 1 = 1 := by
  rw [doubleTwistRileyPolynomial_one, doubleTwistRileyScalar_def, phi_neg_one, sub_self, phi_zero]
  simp

/-- In a representation of the group `⟨a, b | a (a b) = (a b) b⟩` of the unknot `J(1, 2)` in `SL₂`
of an algebraically closed field, the images of `a` and `b` commute, since Riley's polynomial has no
zeros. -/
theorem commute_of_doubleTwistGroup_one_one_hom {K : Type*} [Field K] [IsAlgClosed K]
    (ρ : DoubleTwistGroup 1 1 →* SL(2, K)) :
    Commute (ρ (PresentedGroup.of 0)) (ρ (PresentedGroup.of 1)) := by
  by_contra h
  obtain ⟨l, u, g, h0, -⟩ := exists_conj_rileyRep_of_doubleTwistGroup_hom ρ h
  rw [doubleTwistRileyPolynomial_one_one, map_one] at h0
  exact one_ne_zero h0

/-- Over `𝔽₂`, Riley's pair at `l = 1`, `u = 1` defines a representation of the trefoil group. -/
theorem exists_lift_doubleTwist_two_one_rileyRep_one_one_zmod_two :
    ∃ ρ : DoubleTwistGroup 2 1 →* SL(2, ZMod 2),
      ρ.comp (PresentedGroup.mk _) = rileyRep 1 1 := by
  rw [exists_lift_doubleTwist_iff, rileyValue_doubleTwistWord_zpow_neg,
    doubleTwistRileyPolynomial_two_one]
  simp

/-- Over `𝔽₂`, Riley's pair at `l = 1`, `u = 0` does not define a representation of the trefoil
group. -/
theorem not_exists_lift_doubleTwist_two_one_rileyRep_one_zero_zmod_two :
    ¬∃ ρ : DoubleTwistGroup 2 1 →* SL(2, ZMod 2),
      ρ.comp (PresentedGroup.mk _) = rileyRep 1 0 := by
  rw [exists_lift_doubleTwist_iff, rileyValue_doubleTwistWord_zpow_neg,
    doubleTwistRileyPolynomial_two_one]
  simp

end TauCeti.RileyDoubleTwistExamples
