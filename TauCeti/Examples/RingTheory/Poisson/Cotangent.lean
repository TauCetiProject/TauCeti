/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Poisson.Cotangent
public import TauCeti.RingTheory.Poisson.MvPolynomial
import Mathlib.Algebra.DualNumber

/-!
# Checks for the cotangent Lie–Rinehart algebra of a Poisson algebra

In the polynomial algebra `R[x, y]`, with `x = X 0` and `y = X 1`, the values below fix the signs of
the anchor and of the bracket for `{x, y} = 1` and for `{x, y} = x`. The zero bracket gives an
abelian Lie algebra with zero anchor. The algebra `k[x, y] / (x², y²)` over a ring with `2 ≠ 0` has
no Poisson bracket with `{x, y} = 1`, because `{x², y} = 2x{x, y}`.
-/

public section

open MvPolynomial LieRinehartAlgebra

namespace TauCeti.PoissonBracketChecks

open PoissonBracket

variable {R : Type*} [CommRing R]

/-! ### The bracket `{x, y} = 1` -/

variable (R) in
/-- The Poisson bracket on `R[x, y]` with `{x, y} = 1`. -/
noncomputable abbrev symplecticPlane : PoissonBracket R (MvPolynomial (Fin 2) R) := plane 1

/-- `⁅dx, dy⁆ = 0`. -/
example : ⁅(symplecticPlane R).d (X 0), (symplecticPlane R).d (X 1)⁆ = 0 := by simp

/-- The anchor sends `dx` to `∂_y`. -/
example : anchor R (MvPolynomial (Fin 2) R) _ ((symplecticPlane R).d (X 0)) = pderiv 1 :=
  derivation_ext fun i ↦ by fin_cases i <;> simp [pderiv_X]

/-- The anchor sends `dy` to `-∂_x`. -/
example : anchor R (MvPolynomial (Fin 2) R) _ ((symplecticPlane R).d (X 1)) = -pderiv 0 :=
  derivation_ext fun i ↦ by fin_cases i <;> simp [pderiv_X]

/-- `⁅dx, x dy⁆ = 0`, since `{x, x} = 0`. -/
example : ⁅(symplecticPlane R).d (X 0),
    (X 0 : MvPolynomial (Fin 2) R) • (symplecticPlane R).d (X 1)⁆ = 0 := by simp

/-- `⁅dy, x dy⁆ = -dy`, since `{y, x} = -1`. -/
example : ⁅(symplecticPlane R).d (X 1),
    (X 0 : MvPolynomial (Fin 2) R) • (symplecticPlane R).d (X 1)⁆ =
      -(symplecticPlane R).d (X 1) := by simp

/-! ### The bracket `{x, y} = x` -/

variable (R) in
/-- The Poisson bracket on `R[x, y]` with `{x, y} = x`. -/
noncomputable abbrev affinePlane : PoissonBracket R (MvPolynomial (Fin 2) R) := plane (X 0)

/-- `⁅dx, dy⁆ = dx`. -/
example : ⁅(affinePlane R).d (X 0), (affinePlane R).d (X 1)⁆ = (affinePlane R).d (X 0) := by simp

/-- The anchor of `dy` sends `x` to `-x`. -/
example : anchor R (MvPolynomial (Fin 2) R) _ ((affinePlane R).d (X 1)) (X 0) = -X 0 := by simp

/-! ### The zero bracket -/

/-- The bracket of differentials of the zero Poisson bracket is zero, and so is the anchor. -/
example {A : Type*} [CommRing A] [Algebra R A] (x y : (0 : PoissonBracket R A).Cotangent) :
    ⁅x, y⁆ = 0 ∧ anchor R A _ x = 0 := by
  have h (x : (0 : PoissonBracket R A).Cotangent) (a : A) : ⁅x, a⁆ = 0 := by
    induction x using Cotangent.inductionOn with
    | d b => simp
    | smul b x ih => simp [ih]
    | add x y hx hy => simp [hx, hy]
  exact ⟨(eq_lie_of_leibniz (0 : PoissonBracket R A) (β := fun _ _ ↦ 0) (by simp) (by simp)
    (by simp [h]) (by simp) x y).symm, by ext a; simp [h]⟩

/-! ### An algebra without the bracket `{x, y} = 1` -/

/-- `k[x, y] / (x², y²)` has no Poisson bracket with `{x, y} = 1` when `2 ≠ 0` in `k`. -/
example {k : Type*} [CommRing k] (hk : (2 : k) ≠ 0)
    (π : PoissonBracket k (MvPolynomial (Fin 2) k ⧸
      Ideal.span {(X 0 ^ 2 : MvPolynomial (Fin 2) k), X 1 ^ 2})) :
    π (Ideal.Quotient.mk _ (X 0)) (Ideal.Quotient.mk _ (X 1)) ≠ 1 := by
  intro h
  -- The homomorphism `x ↦ ε`, `y ↦ 0` to the dual numbers is defined on the quotient.
  let φ := Ideal.Quotient.lift (Ideal.span {(X 0 ^ 2 : MvPolynomial (Fin 2) k), X 1 ^ 2})
    (aeval (R := k) ![(DualNumber.eps : DualNumber k), 0]).toRingHom fun a ha ↦ by
      refine (Ideal.span_le (I := RingHom.ker _)).mpr ?_ ha
      rintro _ (rfl | rfl) <;> simp [pow_two]
  have hx : Ideal.Quotient.mk (Ideal.span {(X 0 ^ 2 : MvPolynomial (Fin 2) k), X 1 ^ 2}) (X 0) *
      Ideal.Quotient.mk _ (X 0) = 0 := by
    rw [← map_mul, ← pow_two, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have h2 := π.mul_apply (Ideal.Quotient.mk _ (X 0)) (Ideal.Quotient.mk _ (X 0))
    (Ideal.Quotient.mk _ (X 1))
  rw [hx, map_zero, h, mul_one] at h2
  -- It sends `{x², y} = 2x` to `2ε`, which is not zero.
  have h3 := congr(TrivSqZeroExt.snd (φ $h2))
  exact hk (by simpa [φ, one_add_one_eq_two] using h3.symm)

end TauCeti.PoissonBracketChecks
