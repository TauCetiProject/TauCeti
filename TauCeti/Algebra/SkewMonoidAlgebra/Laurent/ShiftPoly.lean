/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Support
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Shift polynomials of skew Laurent operators

`SkewMonoidAlgebra.shiftPoly` translates the support of a skew Laurent operator so its least
exponent is zero, keeping the coefficients in order. The degree of the resulting polynomial
is the Laurent support width. Its leading and trailing coefficients are the corresponding
extreme Laurent coefficients.
-/

public noncomputable section

open Multiplicative Polynomial

namespace SkewMonoidAlgebra

variable {K : Type*} [Semiring K]

/-- Regard a skew Laurent operator as an ordinary polynomial by shifting its least exponent
to zero. -/
def shiftPoly (P : SkewMonoidAlgebra K (Multiplicative ℤ)) : K[X] :=
  let f : ℕ → Multiplicative ℤ := fun n ↦ ofAdd (P.laurentInfDegree + n)
  have hf : Function.Injective f := by
    intro i j h
    simpa [f] using h
  .ofCoeff (P.coeff.comapDomain f hf.injOn)

@[simp] theorem coeff_shiftPoly (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (n : ℕ) :
    (shiftPoly P).coeff n = P.coeff (ofAdd (P.laurentInfDegree + n)) := by
  simp only [shiftPoly, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.comapDomain_apply]

/-- Coefficients at or above the least Laurent exponent appear at the translated index. -/
theorem coeff_shiftPoly_of_le {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {i : ℤ}
    (hi : P.laurentInfDegree ≤ i) :
    (shiftPoly P).coeff (i - P.laurentInfDegree).toNat = P.coeff (ofAdd i) := by
  rw [coeff_shiftPoly, Int.toNat_of_nonneg (by omega), add_sub_cancel]

@[simp] theorem shiftPoly_zero : shiftPoly (0 : SkewMonoidAlgebra K (Multiplicative ℤ)) = 0 := by
  ext n
  simp [coeff_zero]

/-- The least exponent of a shift polynomial is zero, including for the zero polynomial. -/
@[simp] theorem natTrailingDegree_shiftPoly
    (P : SkewMonoidAlgebra K (Multiplicative ℤ)) : (shiftPoly P).natTrailingDegree = 0 := by
  by_cases hP : P = 0
  · simp [hP]
  · apply Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero
    simpa only [Polynomial.constantCoeff_apply, coeff_shiftPoly, Nat.cast_zero, add_zero] using
      coeff_laurentInfDegree_ne_zero hP

/-- The highest exponent of the shift polynomial is the Laurent support width. -/
@[simp] theorem natDegree_shiftPoly (P : SkewMonoidAlgebra K (Multiplicative ℤ)) :
    (shiftPoly P).natDegree = P.degWidth := by
  by_cases hP : P = 0
  · simp [hP]
  rw [degWidth_eq_toNat_sub]
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
      rw [coeff_shiftPoly]
      exact coeff_eq_zero_of_lt_laurentInfDegree_or_laurentSupDegree_lt (.inr (by omega))) ?_
  rw [coeff_shiftPoly_of_le (laurentInfDegree_le_laurentSupDegree P)]
  exact coeff_laurentSupDegree_ne_zero hP

/-- The trailing coefficient of the shift polynomial is the least Laurent coefficient. -/
@[simp] theorem trailingCoeff_shiftPoly (P : SkewMonoidAlgebra K (Multiplicative ℤ)) :
    (shiftPoly P).trailingCoeff = P.coeff (ofAdd P.laurentInfDegree) := by
  rw [Polynomial.trailingCoeff, natTrailingDegree_shiftPoly, coeff_shiftPoly,
    Nat.cast_zero, add_zero]

/-- The leading coefficient of the shift polynomial is the greatest Laurent coefficient. -/
@[simp] theorem leadingCoeff_shiftPoly (P : SkewMonoidAlgebra K (Multiplicative ℤ)) :
    (shiftPoly P).leadingCoeff = P.coeff (ofAdd P.laurentSupDegree) := by
  rw [Polynomial.leadingCoeff, natDegree_shiftPoly, degWidth_eq_toNat_sub]
  exact coeff_shiftPoly_of_le (laurentInfDegree_le_laurentSupDegree P)

/-- For an operator with support in a window and nonzero endpoint coefficients, the shift
polynomial has the window's width as its degree and the same endpoint coefficients. -/
theorem shiftPoly_endpoints
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {a b : ℤ}
    (hsupp : ∀ i : ℤ, i < a ∨ b < i → P.coeff (ofAdd i) = 0)
    (ha : P.coeff (ofAdd a) ≠ 0) (hb : P.coeff (ofAdd b) ≠ 0) :
    (shiftPoly P).natDegree = (b - a).toNat ∧
    (shiftPoly P).natTrailingDegree = 0 ∧
    (shiftPoly P).trailingCoeff = P.coeff (ofAdd a) ∧
    (shiftPoly P).leadingCoeff = P.coeff (ofAdd b) := by
  have hP : P ≠ 0 := ne_of_apply_ne (fun Q ↦ Q.coeff (ofAdd a))
    (by simpa only [coeff_zero, zero_apply] using ha)
  have hlo := (laurentInfDegree_eq_iff hP).mpr ⟨ha, fun i hi ↦ hsupp i (.inl hi)⟩
  have hhi := (laurentSupDegree_eq_iff hP).mpr ⟨hb, fun i hi ↦ hsupp i (.inr hi)⟩
  simp only [natDegree_shiftPoly, degWidth_eq_toNat_sub, natTrailingDegree_shiftPoly,
    trailingCoeff_shiftPoly, leadingCoeff_shiftPoly, hlo, hhi, and_self]

end SkewMonoidAlgebra
