/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import TauCeti.Algebra.Jordan.Basic
public import TauCeti.Algebra.Jordan.Quadratic.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Jordan.PowerAssoc

/-!
# The fundamental formula for the quadratic representation

For a commutative Jordan ring in which doubling is injective, the quadratic operator
`Q(x) = quadratic R x` satisfies the fundamental formula `Q(Q(x) y) = Q(x) ∘ Q(y) ∘ Q(x)`
(`TauCeti.Jordan.fundamentalFormula`). No unit, spectral resolution, or finite-dimensionality
is required.

In the structure theory of Jordan algebras, this identity is the main bridge between the
quadratic representation and invertibility: in a unital Jordan algebra, `Q(x) y` is invertible
precisely when `x` and `y` are, with `(Q(x) y)⁻¹ = Q(x⁻¹) y⁻¹`. In a Euclidean Jordan
algebra, the fundamental formula helps show that `Q(x)` preserves the symmetric cone of
invertible squares whenever `x` is invertible.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, §II.3, for the quadratic
  representation and the fundamental formula.
* The proof follows the classical algebraic Jordan-triple-product route (cf. O. Loos,
  *Jordan Pairs*, identities JP1-JP3; K. McCrimmon, *A Taste of Jordan Algebras*);
  the explicit `linear_combination` certificates deriving the degree-five triple identities
  from `IsJordan.lmul_lmul_comm_lmul` and `mul_mul_mul_sub_add_add_eq_zero` without
  cancelling `3` were found independently.
-/

public section

namespace TauCeti.Jordan

section Fundamental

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

-- Proof plan via the triple product `T(x, y, z) = x * (y * z) + x * y * z - y * (x * z)`
-- with `T(x, y, x) = Q(x) y`:
-- 1. `triple_quadratic`: `T(x, y, Q(x) z) = Q(x) T(y, x, z)`
-- 2. `triple_quadratic_left`: `T(Q(x) y, y, z) = T(x, Q(y) x, z)`
-- 3. `two_triple_triple`: polarizing (1) in `x` and simplifying with (2) gives the four-variable
--    identity `2 T(x, y, T(x, z, w)) = T(Q(x) y, z, w) + Q(x) T(y, w, z)`.
-- Setting `w = Q(x) y` in (3) and applying (1) and (2) gives `fundamentalFormula`.
-- The last two terms below use commutation of left multiplication by x and by x * x.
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

end Fundamental

section Consequences

/-- If doubling is injective on `J`, then `P(P(x) y)` is invertible iff both `P(x)` and `P(y)` are.
No unit or finiteness is needed. -/
theorem _root_.IsSMulRegular.isUnit_quadratic_apply_iff {R J : Type*} [CommSemiring R]
    [NonUnitalNonAssocCommRing J] [Module R J] [SMulCommClass R J J] [IsCommJordan J]
    (h₂ : IsSMulRegular J (2 : ℕ)) (x y : J) :
    IsUnit (quadratic R (quadratic R x y)) ↔ IsUnit (quadratic R x) ∧ IsUnit (quadratic R y) := by
  rw [fundamentalFormula R h₂, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ hx.mul (hy.mul hx)⟩
  obtain ⟨u, hu⟩ := id h
  have hx : IsUnit (quadratic R x) := isUnit_iff_exists_and_exists.mpr
    ⟨⟨quadratic R y * quadratic R x * ↑u⁻¹, by rw [← mul_assoc, ← hu, Units.mul_inv]⟩,
      ⟨↑u⁻¹ * (quadratic R x * quadratic R y), by
        rw [mul_assoc, mul_assoc, ← hu, Units.inv_mul]⟩⟩
  obtain ⟨v, hv⟩ := id hx
  rw [← hv, Units.isUnit_units_mul, Units.isUnit_mul_units] at h
  exact ⟨hx, h⟩

/-- If doubling is injective on `J`, the quadratic representation commutes with powers:
`P(x ^ n) = P(x) ^ n`. Powers in `J` are `npowRec`, since `J` is not associative. -/
theorem _root_.IsSMulRegular.quadratic_npowRec {R J : Type*} [CommSemiring R] [NonAssocCommRing J]
    [Module R J] [SMulCommClass R J J] [IsCommJordan J] (h₂ : IsSMulRegular J (2 : ℕ)) (x : J)
    (n : ℕ) : quadratic R (npowRec n x) = quadratic R x ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [npowRec]
  | one => simp [npowRec]
  | more n ih _ =>
    have step : npowRec (n + 2) x = quadratic R x (npowRec n x) := by
      have h : npowRec (n + 2) x = x * x * npowRec n x := by
        rw [Jordan.npowRec_add h₂ x n 2, mul_comm (npowRec n x)]
        simp [npowRec]
      have h' : x * (x * npowRec n x) = npowRec (n + 2) x := by
        rw [mul_comm x (npowRec n x), mul_comm x, npowRec, npowRec]
      rw [quadratic_apply, h', ← h, two_smul, add_sub_cancel_right]
    rw [step, fundamentalFormula R h₂, ih, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
      pow_succ, pow_succ' _ n]
    simp only [mul_assoc]

end Consequences

end TauCeti.Jordan
