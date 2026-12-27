/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.BigOperators.GroupWithZero.List
import TauCeti.Algebra.Polynomial.AlgebraMap

/-!
# Polynomial recovery of generalized weight idempotents

Suppose each right factor is killed in each coordinate by the corresponding shifted power.
Given a selector polynomial in each coordinate, congruent to one modulo the chosen weight's
power and to zero modulo the other powers, the product of their evaluations recovers the
chosen joint weight factor when the factors sum to one. The algebra may be noncommutative.

When each other root differs from the chosen root by a unit,
`Polynomial.exists_X_sub_C_pow_dvd_sub_one_and_forall_dvd` in
`TauCeti.Algebra.Polynomial.RingDivision` supplies the coordinate selectors.

This is the polynomial projection argument used for cyclotomic Hecke weight spaces in
Brundan and Kleshchev, *Blocks of cyclotomic Hecke algebras and Khovanov–Lauda algebras*,
§§3.1 and 4.1.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R] {κ : Type*} {B : Type*} [Ring B] [Algebra R B]

/-- When right factors with distinct joint weights sum to one, a product of polynomials
selecting a joint weight recovers its factor. In each coordinate the corresponding shifted
power must kill each right factor, and the selector must be congruent to one at the selected
factor power and zero at all the others. The product may list the coordinates in any order
as long as it includes every index. -/
theorem list_prod_map_aeval_eq_of_sub_pow_mul_eq_zero {ι σ : Type*} [Fintype ι]
    (x : σ → B) (e : ι → B) (w : ι → σ → κ) (hw : w.Injective)
    (he : ∑ i, e i = 1) (a : σ → κ → R) (N : σ → κ → ℕ)
    (hN : ∀ r i, (x r - algebraMap R B (a r (w i r))) ^ N r (w i r) * e i = 0)
    (j : ι) (p : σ → R[X])
    (hp : ∀ r, (X - C (a r (w j r))) ^ N r (w j r) ∣ p r - 1 ∧
      ∀ d, d ≠ w j r → (X - C (a r d)) ^ N r d ∣ p r)
    (rs : List σ) (hrs : ∀ r, r ∈ rs) :
    (rs.map fun r ↦ aeval (x r) (p r)).prod = e j := by
  classical
  have hact (i : ι) (r : σ) :
      aeval (x r) (p r) * e i = if w i r = w j r then e i else 0 := by
    have hkill : aeval (x r) ((X - C (a r (w i r))) ^ N r (w i r)) * e i = 0 := by
      simpa using hN r i
    by_cases h : w i r = w j r
    · have hdiv : (X - C (a r (w i r))) ^ N r (w i r) ∣ p r - 1 := by
        simpa only [h] using (hp r).1
      simpa only [h, ite_true, map_one, one_mul] using
        aeval_mul_eq_aeval_mul_of_dvd_sub hkill hdiv
    · have hdiv : (X - C (a r (w i r))) ^ N r (w i r) ∣ p r - 0 := by
        simpa using (hp r).2 _ h
      simpa only [h, ite_false, map_zero, zero_mul] using
        aeval_mul_eq_aeval_mul_of_dvd_sub hkill hdiv
  have heq (i : ι) : (∀ r ∈ rs, w i r = w j r) ↔ i = j :=
    ⟨fun h ↦ hw (funext fun r ↦ h r (hrs r)), by rintro rfl; simp⟩
  rw [← mul_one ((rs.map fun r ↦ aeval (x r) (p r)).prod), ← he, Finset.mul_sum]
  simp [rs.prod_map_mul_eq_ite (fun r ↦ aeval (x r) (p r)) _ _
    (fun r _ ↦ hact _ r), heq]

end Polynomial
