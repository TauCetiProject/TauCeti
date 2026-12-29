/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.Coefficients.Matrix.Transport
public import TauCeti.NumberTheory.ModularForms.VectorValued.CuspDiagonalTransport
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Invertible transport of coefficients in diagonal translation coordinates

A matrix entry from the exponent lift `r j` to `s l` reads degree `n - (r j - s l)`
when computing the target degree `n`. The two degrees have the same actual exponent.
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

variable {J L M : Type*} [Fintype J] [Fintype L]

/-- Successive matrix transports with compatible exponent lifts compose by matrix multiplication.
The arrays of shifts need to agree with the exponent differences only at nonzero entries. -/
theorem mulVecCoefficients_mul (A : Matrix L J ℂ) (B : Matrix M L ℂ)
    {r : J → ℂ} {s : L → ℂ} {t : M → ℂ}
    {d : L → J → ℤ} {e : M → L → ℤ} {f : M → J → ℤ}
    (hd : ∀ l j, A l j ≠ 0 → r j = s l + d l j)
    (he : ∀ m l, B m l ≠ 0 → s l = t m + e m l)
    (hf : ∀ m j, (B * A) m j ≠ 0 → r j = t m + f m j)
    (c : J → ℤ → ℂ) :
    mulVecCoefficients B e (mulVecCoefficients A d c) = mulVecCoefficients (B * A) f c := by
  funext m n
  -- A common shift is needed even at entries where the matrix product cancels.
  let shift (j : J) : ℤ := ⌊(r j - t m).re⌋
  have shift_eq (j : J) (z : ℤ) (hz : r j = t m + z) : shift j = z := by
    simp [shift, hz, Complex.intCast_re]
  calc
    _ = ∑ j, ∑ l, (B m l * A l j) * c j (n - e m l - d l j) := by
      simp only [mulVecCoefficients_apply, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ = ∑ j, ∑ l, (B m l * A l j) * c j (n - shift j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases h : B m l * A l j = 0
      · simp [h]
      have hsum : shift j = e m l + d l j := by
        apply shift_eq
        rw [hd l j (right_ne_zero_of_mul h), he m l (left_ne_zero_of_mul h),
          Int.cast_add, add_assoc]
      rw [hsum, sub_sub]
    _ = ∑ j, (B * A) m j * c j (n - shift j) := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
    _ = _ := by
      rw [mulVecCoefficients_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : (B * A) m j = 0
      · simp [h]
      rw [shift_eq j _ (hf m j h)]

/-- The identity matrix fixes every coefficient family when its diagonal shifts are zero. -/
@[simp]
theorem mulVecCoefficients_one [DecidableEq J] {d : J → J → ℤ} (hd : ∀ j, d j j = 0)
    (c : J → ℤ → ℂ) : mulVecCoefficients (1 : Matrix J J ℂ) d c = c := by
  funext j n
  rw [mulVecCoefficients_apply, Finset.sum_eq_single j]
  · simp [hd]
  · intro i _ hi
    simp [Matrix.one_apply_ne hi.symm]
  · simp

omit [Fintype L] in
/-- Matrix transport commutes with weighting coefficients by a function of their actual exponent.
Only nonzero matrix entries need to match actual exponents. -/
theorem mulVecCoefficients_mul_actualExponent {A : Matrix L J ℂ}
    {r : J → ℂ} {s : L → ℂ} {d : L → J → ℤ}
    (hd : ∀ l j, A l j ≠ 0 → r j = s l + d l j)
    (g : ℂ → ℂ) (c : J → ℤ → ℂ) (l : L) (n : ℤ) :
    mulVecCoefficients A d (fun j i ↦ g (CuspDiagonalTransport.actualExponent (r j) i) * c j i)
        l n = g (CuspDiagonalTransport.actualExponent (s l) n) * mulVecCoefficients A d c l n := by
  simp only [mulVecCoefficients_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : A l j = 0
  · simp [h]
  rw [hd l j h, CuspDiagonalTransport.actualExponent_add_intCast, sub_add_cancel, mul_left_comm]

end TauCeti.ModularForms.VectorValued.Coefficients

namespace TauCeti.CuspDiagonalTransport

open ModularForms.VectorValued.Coefficients

variable {J L : Type*} [Fintype J] [Fintype L]
  {P : Matrix L J ℂ} {Q : Matrix J L ℂ} {r : J → ℂ} {s : L → ℂ}

variable [DecidableEq J] [DecidableEq L]

omit [DecidableEq L] in
/-- Composing coefficient transports along inverse coordinate matrices recovers the source
coefficients. The two transports use the actual exponent lifts in their respective directions. -/
private theorem leftInverse_coefficients (hP : Intertwines P r s) (hQ : Intertwines Q s r)
    (hQP : Q * P = 1) :
    Function.LeftInverse (mulVecCoefficients Q (integerShift Q s r hQ))
      (mulVecCoefficients P (integerShift P r s hP)) := by
  intro c
  have hzero (i j : J) (hij : (Q * P) i j ≠ 0) : r j = r i + ((0 : ℤ) : ℂ) := by
    by_cases h : i = j
    · simp [h]
    · simp [hQP, Matrix.one_apply_ne h] at hij
  rw [mulVecCoefficients_mul P Q (fun _ _ ↦ integerShift_spec hP)
    (fun _ _ ↦ integerShift_spec hQ) hzero, hQP, mulVecCoefficients_one (fun _ ↦ rfl)]

/-- An invertible diagonal monodromy intertwiner, with its inverse supplied as a matrix,
gives a linear equivalence on coefficient families for the two choices of exponent lifts. -/
noncomputable def coefficientEquiv (hP : Intertwines P r s) (hQP : Q * P = 1)
    (hPQ : P * Q = 1) : (J → ℤ → ℂ) ≃ₗ[ℂ] (L → ℤ → ℂ) where
  toFun := mulVecCoefficients P (integerShift P r s hP)
  invFun := mulVecCoefficients Q (integerShift Q s r (hP.of_inverse hQP hPQ))
  left_inv := leftInverse_coefficients hP (hP.of_inverse hQP hPQ) hQP
  right_inv := leftInverse_coefficients (hP.of_inverse hQP hPQ) hP hPQ
  map_add' c c' := by
    ext l n
    simp only [mulVecCoefficients_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a c := by
    ext l n
    simp only [mulVecCoefficients_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, mul_left_comm]

/-- The forward coordinate equivalence uses the given matrix with the canonical shifts of its
nonzero entries. -/
@[simp]
theorem coefficientEquiv_apply (hP : Intertwines P r s) (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (c : J → ℤ → ℂ) :
    coefficientEquiv hP hQP hPQ c = mulVecCoefficients P (integerShift P r s hP) c := (rfl)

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
  classical
  let g (z : ℂ) : ℂ := if z ∈ U then 1 else 0
  have mask_eq (z x y : ℂ) : g z * x = g z * y ↔ (z ∈ U → x = y) := by
    by_cases h : z ∈ U <;> simp [g, h]
  have transport_eq :
      coefficientEquiv hP hQP hPQ (fun j n ↦ g (actualExponent (r j) n) * c j n) =
        coefficientEquiv hP hQP hPQ (fun j n ↦ g (actualExponent (r j) n) * a j n) ↔
      (fun j n ↦ g (actualExponent (r j) n) * c j n) =
        fun j n ↦ g (actualExponent (r j) n) * a j n :=
    (coefficientEquiv hP hQP hPQ).injective.eq_iff
  simpa only [funext_iff, coefficientEquiv_apply, mask_eq,
    mulVecCoefficients_mul_actualExponent (r := r) (s := s)
      (fun _ _ ↦ integerShift_spec hP) g] using transport_eq

end TauCeti.CuspDiagonalTransport
