/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.Coefficients.Matrix.Transport
public import TauCeti.NumberTheory.ModularForms.VectorValued.CuspDiagonalTransport
import TauCeti.Data.Matrix.Mul

/-!
# Invertible transport of coefficients in diagonal translation coordinates

A nonzero matrix entry of a diagonal monodromy intertwiner from the exponent lift `r j` to
`s l` reads degree `n - (r j - s l)` when computing the target degree `n`. The two degrees
have the same actual exponent.
When coordinate changes are composed, every nonzero path between two fixed components
has the same total shift. This gives the matrix multiplication law, including when
several nonzero paths cancel in the matrix product.

A diagonal monodromy intertwiner with a supplied two-sided inverse consequently induces a
linear equivalence on coefficient families. Its inverse is computed by the same coefficient
formula using the inverse matrix and the lifts in reverse order. In particular, normalization
by agreement with specified coefficients on a set of actual exponents is transported in both
directions, with the reference family transformed by the same equivalence.

The action is `TauCeti.ModularForms.VectorValued.Coefficients.mulVecCoefficients`, with
shifts supplied by `TauCeti.CuspDiagonalTransport.integerShift`.
-/

public section

open scoped BigOperators Matrix

namespace TauCeti.ModularForms.VectorValued.Coefficients

open CuspDiagonalTransport (actualExponent actualExponent_add_intCast)

variable {J L : Type*} [Fintype J]

/-- Matrix transport commutes with weighting coefficients by a function of their actual exponent.
Only nonzero matrix entries need to match actual exponents. -/
theorem mulVecCoefficients_mul_actualExponent {A : Matrix L J ℂ}
    {r : J → ℂ} {s : L → ℂ} {d : L → J → ℤ}
    (hd : ∀ l j, A l j ≠ 0 → r j = s l + d l j)
    (g : ℂ → ℂ) (c : J → ℤ → ℂ) (l : L) (n : ℤ) :
    mulVecCoefficients A d (fun j i ↦ g (actualExponent (r j) i) * c j i)
        l n = g (actualExponent (s l) n) * mulVecCoefficients A d c l n := by
  calc
    _ = A l ⬝ᵥ (g (actualExponent (s l) n) • fun j ↦ c j (n - d l j)) := by
      simp only [mulVecCoefficients_apply, dotProduct, ← smul_eq_mul (α := ℂ)]
      refine Finset.sum_smul_congr_of_ne_zero Finset.univ (A l) _ _ fun j _ h ↦ ?_
      rw [Pi.smul_apply, hd l j h, actualExponent_add_intCast, sub_add_cancel]
    _ = _ := by
      simpa only [mulVecCoefficients_apply, dotProduct, smul_eq_mul] using
        dotProduct_smul (g (actualExponent (s l) n)) (A l) (fun j ↦ c j (n - d l j))

/-- An injective matrix transport preserves and reflects agreement on a set of actual exponents
when each nonzero matrix entry matches the source and target lifts. -/
theorem mulVecCoefficients_eqOn_actualExponent_iff {A : Matrix L J ℂ}
    {r : J → ℂ} {s : L → ℂ} {d : L → J → ℤ}
    (hd : ∀ l j, A l j ≠ 0 → r j = s l + d l j)
    (hinj : Function.Injective (mulVecCoefficients A d)) (U : Set ℂ) (c a : J → ℤ → ℂ) :
    (∀ l n, actualExponent (s l) n ∈ U →
      mulVecCoefficients A d c l n = mulVecCoefficients A d a l n) ↔
      ∀ j n, actualExponent (r j) n ∈ U → c j n = a j n := by
  classical
  let g (z : ℂ) : ℂ := if z ∈ U then 1 else 0
  have mask_eq (z x y : ℂ) : g z * x = g z * y ↔ (z ∈ U → x = y) := by
    by_cases h : z ∈ U <;> simp [g, h]
  have transport_eq :
      mulVecCoefficients A d (fun j n ↦ g (actualExponent (r j) n) * c j n) =
        mulVecCoefficients A d (fun j n ↦ g (actualExponent (r j) n) * a j n) ↔
      (fun j n ↦ g (actualExponent (r j) n) * c j n) =
        fun j n ↦ g (actualExponent (r j) n) * a j n :=
    hinj.eq_iff
  simpa only [funext_iff, mask_eq, mulVecCoefficients_mul_actualExponent hd g] using transport_eq

end TauCeti.ModularForms.VectorValued.Coefficients

namespace TauCeti.CuspDiagonalTransport

open ModularForms.VectorValued.Coefficients

variable {J L : Type*} [Fintype J] [Fintype L]
  {P : Matrix L J ℂ} {Q : Matrix J L ℂ} {r : J → ℂ} {s : L → ℂ}

variable [DecidableEq J] [DecidableEq L]

omit [DecidableEq L] in
/-- A left inverse intertwiner gives a left inverse on coefficients, with each transport using the
actual exponent lifts in its direction. -/
theorem leftInverse_mulVecCoefficients (hP : Intertwines P r s) (hQ : Intertwines Q s r)
    (hQP : Q * P = 1) :
    Function.LeftInverse (mulVecCoefficients Q (integerShift Q s r hQ))
      (mulVecCoefficients P (integerShift P r s hP)) := by
  intro c
  have hzero (i j : J) (hij : (Q * P) i j ≠ 0) : r j = r i + ((0 : ℤ) : ℂ) := by
    rw [hQP] at hij
    simpa using Matrix.eq_of_one_apply_ne_zero (g := r) i j hij
  rw [P.mulVecCoefficients_mulVecCoefficients Q (fun _ _ ↦ integerShift_spec hP)
    (fun _ _ ↦ integerShift_spec hQ) hzero, hQP, mulVecCoefficients_one (fun _ ↦ rfl)]

/-- An invertible diagonal monodromy intertwiner, with its inverse supplied as a matrix,
gives a linear equivalence on coefficient families for the two choices of exponent lifts. -/
noncomputable def coefficientEquiv (hP : Intertwines P r s) (hQP : Q * P = 1)
    (hPQ : P * Q = 1) : (J → ℤ → ℂ) ≃ₗ[ℂ] (L → ℤ → ℂ) where
  toLinearMap := P.mulVecCoefficientsLinearMap (integerShift P r s hP)
  invFun := mulVecCoefficients Q (integerShift Q s r (hP.of_inverse hQP hPQ))
  left_inv c := by
    simpa only [LinearMap.toFun_eq_coe, Matrix.mulVecCoefficientsLinearMap_apply] using
      leftInverse_mulVecCoefficients hP (hP.of_inverse hQP hPQ) hQP c
  right_inv c := by
    simpa only [LinearMap.toFun_eq_coe, Matrix.mulVecCoefficientsLinearMap_apply] using
      leftInverse_mulVecCoefficients (hP.of_inverse hQP hPQ) hP hPQ c

/-- The forward coordinate equivalence uses the given matrix with the canonical shifts of its
nonzero entries. -/
@[simp]
theorem coefficientEquiv_apply (hP : Intertwines P r s) (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (c : J → ℤ → ℂ) :
    coefficientEquiv hP hQP hPQ c = mulVecCoefficients P (integerShift P r s hP) c :=
  P.mulVecCoefficientsLinearMap_apply _ c

/-- The inverse coordinate equivalence uses the inverse matrix and the reversed exponent lifts. -/
@[simp]
theorem coefficientEquiv_symm_apply (hP : Intertwines P r s) (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (c : L → ℤ → ℂ) :
    (coefficientEquiv hP hQP hPQ).symm c =
      mulVecCoefficients Q (integerShift Q s r (hP.of_inverse hQP hPQ)) c := (rfl)

/-- A coefficient normalization specified by agreement with a reference family on a set of
actual exponents holds before transport exactly when it holds after transporting both families. -/
theorem coefficientEquiv_eqOn_actualExponent_iff (hP : Intertwines P r s) (hQP : Q * P = 1)
    (hPQ : P * Q = 1) (U : Set ℂ) (c a : J → ℤ → ℂ) :
    (∀ l n, actualExponent (s l) n ∈ U →
      coefficientEquiv hP hQP hPQ c l n = coefficientEquiv hP hQP hPQ a l n) ↔
      ∀ j n, actualExponent (r j) n ∈ U → c j n = a j n := by
  have hinj : Function.Injective (mulVecCoefficients P (integerShift P r s hP)) := by
    simpa only [Function.Injective, coefficientEquiv_apply] using
      (coefficientEquiv hP hQP hPQ).injective
  simpa only [coefficientEquiv_apply] using
    mulVecCoefficients_eqOn_actualExponent_iff (A := P) (d := integerShift P r s hP)
      (fun _ _ ↦ integerShift_spec hP) hinj U c a

end TauCeti.CuspDiagonalTransport
