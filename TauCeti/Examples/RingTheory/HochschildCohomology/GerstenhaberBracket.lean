/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import TauCeti.RingTheory.HochschildCohomology.CupProduct.Derivations
public import TauCeti.RingTheory.HochschildCohomology.CupProduct.GradedCommutative
public import TauCeti.RingTheory.HochschildCohomology.GerstenhaberBracket

/-!
# Gerstenhaber's composition and bracket in low degrees

Cases of Gerstenhaber's homotopy formula and of the Gerstenhaber bracket in which both sides are
explicit.

* For a degree-zero cochain `y` and a cochain `f` in any positive degree, both sides of the homotopy
  formula are `y f - f y` (`TauCeti.Examples.GerstenhaberBracket.homotopy_constOfIsEmpty`).
* For the derivative `∂` of `R[X]`, the cup product `∂ ∪ ∂` is the coboundary of minus the second
  divided derivative `∂^{[2]}`, over every commutative ring `R`
  (`TauCeti.Examples.GerstenhaberBracket.cup_derivative_derivative`). The homotopy formula gives
  only `2 (∂ ∪ ∂) = -δ(∂²)`.
* The bracket of the derivations `∂` and `X ∂` of `R[X]` is `∂`
  (`TauCeti.Examples.GerstenhaberBracket.bracket_derivative_X_mul_derivative`).
-/

public section

open MulOpposite MultilinearMap

namespace TauCeti.Examples.GerstenhaberBracket

section DegreeZero

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] {n : ℕ}

/-- The homotopy formula for `(p, q) = (n + 1, 0)`, with `y : A` as the cochain of degree zero: both
sides are `y f - f y`. -/
theorem homotopy_constOfIsEmpty (f : (Fin (n + 1) → A) →ₘₗ[R] A) (y : A) :
    (hochschildBimoduleCoboundary R A A (n + 1) f).gerstenhaberComp
          (constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ A) y) rfl +
        (hochschildBimoduleCoboundary R A A n
            (f.gerstenhaberComp (constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ A) y) rfl) -
          f.gerstenhaberComp (hochschildBimoduleCoboundary R A A 0
            (constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ A) y)) rfl) =
      y • f - op y • f := by
  have h := hochschildCupProduct_sub_smul_hochschildCupProduct f
    (constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ A) y) rfl
  rw [hochschildCupProduct_constOfIsEmpty_left, hochschildCupProduct_constOfIsEmpty_right,
    Nat.mul_zero, pow_zero, one_smul, one_smul] at h
  exact h.symm

end DegreeZero

section Polynomial

open Polynomial

variable (R : Type*) [CommRing R]

/-- For the derivative `∂` of `R[X]`, `∂ ∪ ∂ = -δ(∂^{[2]})`, where `∂^{[2]}` is the second Hasse
derivative, `∂^{[2]}(X^j) = (j choose 2) X^(j - 2)`. -/
theorem cup_derivative_derivative :
    hochschildCupProduct R R[X] 1 1 2 rfl
        (ofSubsingleton (RingHom.id R) _ _ 0 derivative)
        (ofSubsingleton (RingHom.id R) _ _ 0 derivative) =
      -hochschildBimoduleCoboundary R R[X] R[X] 1
        (ofSubsingleton (RingHom.id R) _ _ 0 (hasseDeriv 2)) := by
  ext1 a
  have h : hasseDeriv 2 (a 0 * a 1) =
      a 0 * hasseDeriv 2 (a 1) + derivative (a 0) * derivative (a 1) +
        hasseDeriv 2 (a 0) * a 1 := by
    simp [hasseDeriv_mul, Finset.Nat.antidiagonal_succ, add_assoc]
  rw [neg_apply, hochschildBimoduleCoboundary_apply_eq_add_sum_add]
  simp [Fin.tail, Fin.init, Fin.contractNth, h]
  ring

/-- The derivations `∂` and `X ∂` of `R[X]` have bracket `∂`, on Hochschild cochains. -/
theorem bracket_derivative_X_mul_derivative :
    (cupDerivations ![(derivative' : Derivation R R[X] R[X])]).gerstenhaberBracket
        (cupDerivations ![(X : R[X]) • (derivative' : Derivation R R[X] R[X])]) rfl =
      cupDerivations ![derivative'] := by
  ext1 a
  simp [cupDerivations_apply]

end Polynomial

end TauCeti.Examples.GerstenhaberBracket
