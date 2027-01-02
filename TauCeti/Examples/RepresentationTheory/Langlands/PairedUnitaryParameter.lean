/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.PairedUnitaryParameter.BaseChange
public import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum.IsSquare

/-!
# Checks for paired unitary parameters

* The polynomial of the empty parameter is `1`.
* In the Laurent polynomials, the polynomial `P` of a paired parameter of rank `N` satisfies
  `P (T) = (-T) ^ N P (T⁻¹)`.
* Over `ℤ`, the reverse of `X - 1` is `-(X - 1)`, and `X ^ 2 - 3 X + 1` is its own reverse.
* A paired parameter of rank one has the entry `1` and the polynomial `X - 1`.
* For a unit `a`, the pair `(a, a⁻¹)` is a paired parameter with the polynomial
  `X ^ 2 - (a + a⁻¹) X + 1`.
* Over `ℚ`, the reciprocal polynomial `X ^ 2 - 3 X + 1` has no root, so it is not the polynomial of
  a paired parameter.
* The condition on determinants in `TauCeti.mk_diagGL_eq_mk_diagGL_iff` is necessary: over `ℚ` the
  matrices `(2)` and `(1)` of size one have the same base change, but they are not twisted
  conjugate.
-/

public section

open Polynomial Matrix MonoidHom

namespace TauCeti.Examples.PairedUnitaryParameter

section CommRing

variable {L : Type*} [CommRing L]

example (α : Fin 0 → Lˣ) : ∏ i, (X - C (α i : L)) = 1 := by
  simp

example {α : Fin 1 → Lˣ} (hα : α ∈ pairedUnitaryParameters 1 L) :
    α 0 = 1 ∧ ∏ i, (X - C (α i : L)) = X - 1 := by
  have h : α 0 = 1 := (mem_pairedUnitaryParameters_iff.1 hα).2 0 rfl
  simp [h]

theorem pair_mem (a : Lˣ) : ![a, a⁻¹] ∈ pairedUnitaryParameters 2 L := by
  simp [mem_pairedUnitaryParameters_iff_of_even even_two, Fin.forall_fin_two]

example (a : Lˣ) :
    ∏ i, (X - C ((![a, a⁻¹] i : Lˣ) : L)) = X ^ 2 - C ((a : L) + (a⁻¹ : Lˣ)) * X + 1 := by
  have h : C (a : L) * C ((a⁻¹ : Lˣ) : L) = 1 := by rw [← C_mul, Units.mul_inv, C_1]
  simp only [Fin.prod_univ_two, cons_val_zero, cons_val_one, C_add]
  linear_combination h

example {N : ℕ} {α : Fin N → Lˣ} (hα : α ∈ pairedUnitaryParameters N L) :
    aeval (LaurentPolynomial.T 1 : LaurentPolynomial L) (∏ i, (X - C (α i : L))) =
      (-LaurentPolynomial.T 1) ^ N *
        aeval (LaurentPolynomial.T (-1) : LaurentPolynomial L) (∏ i, (X - C (α i : L))) := by
  have h : (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) : LaurentPolynomial L) = 1 := by
    rw [← LaurentPolynomial.invOf_T, mul_invOf_self]
  exact aeval_prod_X_sub_C_of_mem_pairedUnitaryParameters hα h

end CommRing

example : (X - 1 : ℤ[X]).reverse = -(X - 1) := by
  have h := reverse_prod_X_sub_C_of_mem_pairedUnitaryParameters
    (one_mem (pairedUnitaryParameters 1 ℤ))
  simpa using h

theorem reverse_quadratic {R : Type*} [Ring R] :
    (X ^ 2 - 3 * X + 1 : R[X]).reverse = X ^ 2 - 3 * X + 1 := by
  nontriviality R
  have h : (X ^ 2 - 3 * X + 1 : R[X]).natDegree = 2 := by compute_degree!
  ext n
  rw [reverse, h, coeff_reflect]
  obtain rfl | rfl | rfl | hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ 2 < n := by omega
  · simp [revAt_le, coeff_X, coeff_one]
  · simp [revAt_le, coeff_X, coeff_one]
  · simp [revAt_le, coeff_X, coeff_one]
  · rw [revAt_eq_self_of_lt hn]

example : (X ^ 2 - 3 * X + 1 : ℤ[X]).reverse = X ^ 2 - 3 * X + 1 :=
  reverse_quadratic

theorem not_isRoot_quadratic (x : ℚ) : ¬ (X ^ 2 - 3 * X + 1 : ℚ[X]).IsRoot x := by
  have h5 : ¬ IsSquare (5 : ℚ) := by norm_num
  have h := quadratic_ne_zero_of_discrim_ne_sq (a := (1 : ℚ)) (b := -3) (c := 1)
    (fun s hs ↦ h5 ⟨s, by rw [← sq, ← hs]; norm_num [discrim]⟩) x
  simpa [IsRoot.def, sq, sub_eq_add_neg] using h

example (α : Fin 2 → ℚˣ) : ∏ i, (X - C (α i : ℚ)) ≠ X ^ 2 - 3 * X + 1 := fun h ↦
  not_isRoot_quadratic (α 0) (h ▸ by simp [IsRoot.def, Fin.prod_univ_two])

example :
    let two : ℚˣ := .mk0 2 two_ne_zero
    (typeAGraphAutomorphism 0 ℚ).toMonoidHom.twistedNorm 2 (GeneralLinearGroup.diagonal ![two]) =
        (typeAGraphAutomorphism 0 ℚ).toMonoidHom.twistedNorm 2 (GeneralLinearGroup.diagonal ![1]) ∧
      TwistedConjClasses.mk (typeAGraphAutomorphism 0 ℚ).toMonoidHom
          (GeneralLinearGroup.diagonal ![two]) ≠
        TwistedConjClasses.mk (typeAGraphAutomorphism 0 ℚ).toMonoidHom
          (GeneralLinearGroup.diagonal ![1]) := by
  intro two
  constructor
  · rw [twistedNorm_typeAGraphAutomorphism_diagGL, twistedNorm_typeAGraphAutomorphism_diagGL]
    congr 1
    funext i
    have hi : i.rev = i := Fin.subsingleton_one.elim _ _
    simp [hi]
  · intro h
    have h2 : IsSquare two := by simpa [det_diagGL] using isSquare_det_div_det_of_mk_eq h
    rw [← Units.isSquare_coe_iff, Units.val_mk0] at h2
    norm_num at h2

end TauCeti.Examples.PairedUnitaryParameter
