/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Data.Matrix.Basis
public import TauCeti.RingTheory.HochschildCohomology.CupProduct.Derivations
public import TauCeti.RingTheory.HochschildCohomology.CupProduct.GradedCommutative

/-!
# Graded commutativity of the cup product in low degrees

Cases of Gerstenhaber's homotopy formula, with the signs made explicit, and a cup square for which
the formula loses a factor of `2`.

* For cocycles `f` and `g` of degree one, that is, derivations of `A`,
  `f ∪ g + g ∪ f = -δ(f ∘ g)` (`TauCeti.hochschildCupProduct_one_one_add`). For the partial
  derivatives `∂₀` and `∂₁` of `R[x₀, x₁]` the cup products `∂₀ ∪ ∂₁` and `-(∂₁ ∪ ∂₀)` have the
  same class. The values of `∂₀ ∪ ∂₁` at `(x₀, x₁)` and `(x₁, x₀)`, which show that these are
  different cochains when `R` is nontrivial, are computed in
  `TauCeti.Examples.RingTheory.HochschildCohomology.HKR`.
* For a cochain `x` of degree zero and a cochain `g` of degree one, `g ∪ x - x ∪ g = δx ∘ g`. For
  `x = E₁₁` in the `2 × 2` integer matrices and `g = id`, both sides are `-E₁₂` at `E₁₂`.
* For a cochain `f` of any positive degree and a cochain `y` of degree zero, both sides of the
  homotopy formula are `y f - f y`
  (`TauCeti.Examples.HochschildCupProduct.homotopy_constOfIsEmpty`).
* For the derivative `∂` of `R[X]`, the cup product `∂ ∪ ∂` is the coboundary of minus the second
  divided derivative `∂^{[2]}`, over every commutative ring `R`
  (`TauCeti.Examples.HochschildCupProduct.cup_derivative_derivative`). The homotopy formula gives
  only `2 (∂ ∪ ∂) = -δ(∂²)`.
-/

public section

namespace TauCeti.Examples.HochschildCupProduct

section PartialDerivative

variable (R : Type*) [CommRing R]

/-- `∂₀ ∪ ∂₁` and `-(∂₁ ∪ ∂₀)` differ by the coboundary of the second derivative `∂₀∂₁`. -/
example :
    hochschildCupProduct R (MvPolynomial (Fin 2) R) 1 1 2 rfl
          (cupDerivations ![MvPolynomial.pderiv 0]) (cupDerivations ![MvPolynomial.pderiv 1]) +
        hochschildCupProduct R (MvPolynomial (Fin 2) R) 1 1 2 rfl
          (cupDerivations ![MvPolynomial.pderiv 1]) (cupDerivations ![MvPolynomial.pderiv 0]) =
      -hochschildBimoduleCoboundary R _ _ 1
        ((cupDerivations ![MvPolynomial.pderiv 0]).gerstenhaberComp
          (cupDerivations ![MvPolynomial.pderiv 1]) rfl) :=
  hochschildCupProduct_one_one_add (cupDerivations_mem_cocycles _) (cupDerivations_mem_cocycles _)

end PartialDerivative

section Matrix

open Matrix

/-- The left side of the homotopy formula, for the matrix unit `x = E₁₁` as a cochain of degree zero
and the identity `g` as a cochain of degree one, is `-E₁₂` at `E₁₂`. -/
theorem hochschildCupProduct_id_single_sub_apply :
    (hochschildCupProduct ℤ (Matrix (Fin 2) (Fin 2) ℤ) 1 0 1 rfl
          (MultilinearMap.ofSubsingleton (RingHom.id ℤ) _ _ 0 LinearMap.id)
          (MultilinearMap.constOfIsEmpty (RingHom.id ℤ) _ (single 0 0 1)) -
        hochschildCupProduct ℤ (Matrix (Fin 2) (Fin 2) ℤ) 0 1 1 rfl
          (MultilinearMap.constOfIsEmpty (RingHom.id ℤ) _ (single 0 0 1))
          (MultilinearMap.ofSubsingleton (RingHom.id ℤ) _ _ 0 LinearMap.id))
        (fun _ ↦ single 0 1 1) =
      -single 0 1 1 := by
  simp

/-- The right side of the homotopy formula, `δx ∘ g`, is therefore `-E₁₂` at `E₁₂`. -/
theorem hochschildBimoduleCoboundary_single_gerstenhaberComp_id_apply :
    (hochschildBimoduleCoboundary ℤ (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ) 0
        (MultilinearMap.constOfIsEmpty (RingHom.id ℤ) _ (single 0 0 1))).gerstenhaberComp
        (MultilinearMap.ofSubsingleton (RingHom.id ℤ) _ _ 0 LinearMap.id) rfl
        (fun _ ↦ single 0 1 1) =
      -single 0 1 1 := by
  have h := hochschildCupProduct_sub_smul_hochschildCupProduct (n := 0)
    (MultilinearMap.constOfIsEmpty (RingHom.id ℤ) _ (single (0 : Fin 2) (0 : Fin 2) (1 : ℤ)))
    (MultilinearMap.ofSubsingleton (RingHom.id ℤ) _ _ 0 LinearMap.id) rfl
  simp only [zero_mul, pow_zero, one_smul, MultilinearMap.gerstenhaberComp_of_arity_zero,
    map_zero, sub_zero, smul_zero, add_zero] at h
  rw [← h, hochschildCupProduct_id_single_sub_apply]

end Matrix

section DegreeZero

open MulOpposite MultilinearMap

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

open MultilinearMap Polynomial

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

end Polynomial

end TauCeti.Examples.HochschildCupProduct
