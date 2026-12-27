/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.TwistedMatrix

/-!
# Shears of `𝔾ₐ²` and the order of composition

Worked examples for the description of homomorphisms of vector groups by matrices over the twisted
polynomial ring `R{F}` (`TauCeti.AdditiveGroup.vectorGroupHom`), over a commutative ring `R` in
which a prime `p` vanishes.

* The matrix `[[1, F], [0, 1]]` acts by the shear `(x, y) ↦ (x + y ^ p, y)`, and it is an
  automorphism of `𝔾ₐ²`, although it is not linear.
* The `1 × 1` matrices satisfy `[F] * [a] = [a ^ p * F]`. Accordingly the coordinate map of `[F]`
  followed by that of `[a]` sends `y` to `a ^ p * x ^ p`, while the opposite order gives
  `a * x ^ p`, the coordinate map of `[a] * [F]`.
-/

public section

open Module SkewPolynomial SymmetricAlgebra

namespace TauCeti.AdditiveGroup.TwistedMatrixExample

variable {R : Type*} [CommRing R] (p : ℕ)

/-- The matrix `[[1, F], [0, 1]]` sends a point `(x, y)` to `(x + y ^ p, y)`. -/
theorem shear_apply {S : Type*} [CommRing S] [Algebra R S]
    (x : SymmetricAlgebra R (Fin 2 → R) →ₐ[R] S) :
    (fun i ↦ x (vectorGroupHom p (Pi.basisFun R (Fin 2)) (Pi.basisFun R (Fin 2))
      !![1, SkewPolynomial.X; 0, 1] (ι R _ (Pi.basisFun R (Fin 2) i)))) =
      ![x (ι R _ (Pi.basisFun R (Fin 2) 0)) + x (ι R _ (Pi.basisFun R (Fin 2) 1)) ^ p,
        x (ι R _ (Pi.basisFun R (Fin 2) 1))] := by
  funext i
  rw [apply_vectorGroupHom_ι]
  fin_cases i <;> simp

variable [MulSemiringAction (Multiplicative ℕ) R]

/-- The matrix `[[1, F], [0, 1]]` is invertible, with inverse `[[1, -F], [0, 1]]`. -/
theorem isUnit_shear : IsUnit !![1, (SkewPolynomial.X : SkewPolynomial R); 0, 1] :=
  isUnit_iff_exists.2 ⟨!![1, -SkewPolynomial.X; 0, 1],
    by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

variable [Fact p.Prime]

/-- The shear `(x, y) ↦ (x + y ^ p, y)` is an automorphism of `𝔾ₐ²`. -/
theorem bijective_shear (hF : ∀ a : R, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a = a ^ p)
    (hR : (p : R) = 0) :
    Function.Bijective (vectorGroupHom p (Pi.basisFun R (Fin 2)) (Pi.basisFun R (Fin 2))
      !![1, SkewPolynomial.X; 0, 1]) :=
  (bijective_vectorGroupHom_iff p hF hR _).2 isUnit_shear

/-- The coordinate map of `[F]` followed by that of `[a]` is the coordinate map of
`[F] * [a] = [a ^ p * F]`: it sends `y` to `a ^ p * x ^ p`. -/
theorem frobenius_scalar (hF : ∀ a : R, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a = a ^ p)
    (hR : (p : R) = 0) (a : R) (b : Basis (Fin 1) R R) :
    vectorGroupHom p b b !![C a] (vectorGroupHom p b b !![SkewPolynomial.X] (ι R R (b 0))) =
      algebraMap R _ (a ^ p) * ι R R (b 0) ^ p := by
  rw [← AlgHom.comp_apply, ← vectorGroupHom_mul p hF hR b b b, vectorGroupHom_ι]
  simp [Matrix.mul_apply, ← monomial_one_one_eq_X, monomial_mul_C, hF]

/-- The coordinate map of `[a]` followed by that of `[F]` is the coordinate map of
`[a] * [F] = [a * F]`: it sends `y` to `a * x ^ p`. -/
theorem scalar_frobenius (hF : ∀ a : R, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a = a ^ p)
    (hR : (p : R) = 0) (a : R) (b : Basis (Fin 1) R R) :
    vectorGroupHom p b b !![SkewPolynomial.X] (vectorGroupHom p b b !![C a] (ι R R (b 0))) =
      algebraMap R _ a * ι R R (b 0) ^ p := by
  rw [← AlgHom.comp_apply, ← vectorGroupHom_mul p hF hR b b b, vectorGroupHom_ι]
  simp [Matrix.mul_apply, C_mul_X_eq_monomial]

end TauCeti.AdditiveGroup.TwistedMatrixExample
