/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import TauCeti.Algebra.Jordan.Basic
public import TauCeti.Algebra.Jordan.Quadratic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The fundamental formula for the quadratic representation

For a commutative Jordan ring in which doubling is injective, the quadratic operator
of `quadratic R x y` is the composite of the operators of `x`, `y` and `x`, in that order.

Write `T(x,y,z) = x * (y * z) + (x * y) * z - y * (x * z)` and `Q(x)y = T(x,y,x)`.
We prove `T(x,y,Q(x)z) = Q(x)T(y,x,z)` directly from the Jordan identity and its
linearization to avoid cancelling three.
Polarizing this step and setting the fourth argument to `Q(x)y` gives the formula.
No unit, spectral resolution or finite-dimensionality is required.
-/

public section

namespace TauCeti.Jordan

variable {J : Type*}

private def triple [Mul J] [Add J] [Sub J] (x y z : J) : J :=
  x * (y * z) + x * y * z - y * (x * z)

private theorem triple_outer_comm [CommMagma J] [AddCommMagma J] [Sub J] (x y z : J) :
    triple x y z = triple z y x := by
  simp only [triple, mul_comm, add_comm]

variable (R : Type*) [CommSemiring R] [NonUnitalNonAssocCommRing J] [Module R J]
  [SMulCommClass R J J]

private theorem triple_self (x y : J) : triple x y x = quadratic R x y := by
  simp only [triple, quadratic_apply, two_smul, mul_comm]

variable [IsCommJordan J] (h₂ : IsSMulRegular J (2 : ℕ))

include h₂

-- The last two terms use commutation of left multiplication by x and by x * x.
private theorem triple_quadratic (x y z : J) :
    triple x y (quadratic R x z) = quadratic R x (triple y x z) := by
  have L := mul_mul_mul_sub_add_add_eq_zero h₂
  linear_combination (norm := skip)
    L x x y (x * z) - L (x * y) x x z - (2 : ℕ) • L (x * z) x y x +
      x * ((2 : ℕ) • L x y z x - L x x y z) -
      IsJordan.lmul_lmul_comm_lmul x (y * z) - y * IsJordan.lmul_lmul_comm_lmul x z
  simp only [triple, quadratic_apply, two_smul, mul_add, mul_sub, mul_zero, mul_comm]
  abel

-- Double both sides so the linearized identities have integral coefficients.
private theorem triple_quadratic_left (x y z : J) :
    triple (quadratic R x y) y z = triple x (quadratic R y x) z := by
  have L := mul_mul_mul_sub_add_add_eq_zero h₂
  apply h₂
  linear_combination (norm := skip)
    L (x * x) y y z + L (y * y) x x z - (2 : ℕ) • ((2 : ℕ) • L (x * y) x y z) +
      (2 : ℕ) • (z * (L x y y x - L x x y y))
  simp only [triple, quadratic_apply, two_smul, mul_add, add_mul, mul_sub, mul_zero, mul_comm]
  abel

-- Subtract the equations at x + w and x - w, then remove the cubic term in w.
-- Polarizing the equal-pair identity in y cancels the remaining mixed terms.
private theorem two_triple_triple (x y z w : J) :
    (2 : ℕ) • triple x y (triple x z w) =
      triple (quadratic R x y) z w + quadratic R x (triple y w z) := by
  apply h₂
  have h := triple_quadratic R h₂
  have k := triple_quadratic_left R h₂
  linear_combination (norm := skip)
    h (x + w) y z - h (x - w) y z -
      (2 : ℕ) • (h w y z + k x (y + z) w - k x y w - k x z w)
  simp only [triple, quadratic_apply, two_smul, mul_add, add_mul, mul_sub, mul_comm]
  abel

/-- **The fundamental formula.** In a Jordan algebra without `2`-torsion, the quadratic
representation satisfies `Q(Q(x)y) = Q(x) ∘ Q(y) ∘ Q(x)`. -/
theorem fundamentalFormula (x y : J) :
    quadratic R (quadratic R x y) = quadratic R x ∘ₗ quadratic R y ∘ₗ quadratic R x := by
  refine LinearMap.ext fun z ↦ ?_
  -- Move Q(x) out twice, then apply the polarized identity with x and y exchanged.
  have h := two_triple_triple R h₂ x y z (quadratic R x y)
  rw [triple_quadratic R h₂, triple_outer_comm z x y, triple_quadratic R h₂, triple_self R,
    ← triple_quadratic_left R h₂, ← map_nsmul] at h
  rw [two_triple_triple R h₂, triple_self R, map_add] at h
  exact (add_left_cancel (h.trans (add_comm _ _))).symm

end TauCeti.Jordan
