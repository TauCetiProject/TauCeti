/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Bruhat
public import TauCeti.GroupTheory.Coxeter.Length
public import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Uniqueness of the R-polynomial family

The R-polynomials of a Coxeter system are characterized by Bruhat support, diagonal one,
and the right-descent recursion. `TauCeti.RConditions` records these conditions using the
native Bruhat relation and descents. `TauCeti.RConditions.eq` proves that at most one family
satisfies them, by induction on the length of the upper endpoint. No choice of a preferred
reduced expression or finiteness of the Coxeter system is needed.

The recursion also forces the constant coefficient on comparable pairs to be the sign of the
length difference, evaluation at one to be the Kronecker delta, and gives the initial
value `R (1, s) = q - 1`. These results are conditional on the defining conditions; this file
does not construct the family or establish consistency between different descent choices.

## References

A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
Theorem 5.1.1 and Proposition 5.1.3.
-/

public section

open Polynomial

namespace TauCeti

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The defining support, normalization and right-descent recursion of the integer
R-polynomials. The indeterminate `X` is the parameter customarily denoted by `q`. -/
structure RConditions (R : W → W → ℤ[X]) : Prop where
  /-- The family vanishes outside Bruhat order. -/
  zero_of_not_bruhatLE : ∀ u v, ¬cs.BruhatLE u v → R u v = 0
  /-- Every diagonal entry is one. -/
  diagonal : ∀ w, R w w = 1
  /-- A common right descent cancels from both endpoints. -/
  descent : ∀ u v i, cs.IsRightDescent v i → cs.IsRightDescent u i →
    R u v = R (u * cs.simple i) (v * cs.simple i)
  /-- A right descent of the upper endpoint alone gives the two-term recursion. -/
  ascent : ∀ u v i, cs.IsRightDescent v i → ¬cs.IsRightDescent u i →
    R u v = X * R (u * cs.simple i) (v * cs.simple i) +
      (X - 1) * R u (v * cs.simple i)

namespace RConditions

variable {cs} {R S : W → W → ℤ[X]} (hR : RConditions cs R)

include hR

open Classical in
/-- At the identity upper endpoint only the diagonal entry survives. -/
theorem apply_one (u : W) : R u 1 = if u = 1 then 1 else 0 := by
  split_ifs with h
  · subst u
    exact hR.diagonal 1
  · exact hR.zero_of_not_bruhatLE u 1 (by simpa using h)

/-- The right-descent conditions determine at most one R-polynomial family. -/
theorem eq (hS : RConditions cs S) : R = S := by
  classical
  have h : ∀ n v, cs.length v = n → ∀ u, R u v = S u v := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv u
      by_cases hvone : v = 1
      · subst v
        rw [hR.apply_one, hS.apply_one]
      · obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hvone
        have hlt : cs.length (v * cs.simple i) < n := by
          simpa only [CoxeterSystem.IsRightDescent, hv] using hi
        by_cases hu : cs.IsRightDescent u i
        · rw [hR.descent u v i hi hu, hS.descent u v i hi hu,
            ih _ hlt _ rfl]
        · rw [hR.ascent u v i hi hu, hS.ascent u v i hi hu,
            ih _ hlt _ rfl, ih _ hlt _ rfl]
  exact funext fun u => funext fun v => h _ v rfl u

omit hR in
/-- Equivalently, the type of families satisfying the conditions is a subsingleton.
This does not assert existence of such a family. -/
theorem subsingleton : Subsingleton {R : W → W → ℤ[X] // RConditions cs R} :=
  ⟨fun R S => Subtype.ext (R.property.eq S.property)⟩

open Classical in
/-- Evaluation at `q = 1` of any R-family is the Kronecker delta. -/
theorem eval_one (u v : W) : (R u v).eval 1 = if u = v then 1 else 0 := by
  classical
  have h : ∀ n v, cs.length v = n → ∀ u,
      (R u v).eval 1 = if u = v then 1 else 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv u
      by_cases hvone : v = 1
      · subst v
        rw [hR.apply_one]
        split_ifs <;> simp
      · obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hvone
        have hlt : cs.length (v * cs.simple i) < n := by
          simpa only [CoxeterSystem.IsRightDescent, hv] using hi
        by_cases hu : cs.IsRightDescent u i
        · rw [hR.descent u v i hi hu, ih _ hlt _ rfl]
          simp only [mul_right_cancel_iff]
        · have huv : u ≠ v := by rintro rfl; exact hu hi
          have hus : u * cs.simple i ≠ v * cs.simple i :=
            fun h => huv (mul_right_cancel h)
          rw [hR.ascent u v i hi hu]
          simp [ih _ hlt _ rfl, huv, hus]
  exact h _ v rfl u

/-- On comparable pairs the constant coefficient is the sign of the length difference. -/
theorem coeff_zero {u v : W} (huv : cs.BruhatLE u v) :
    (R u v).coeff 0 = (-1 : ℤ) ^ (cs.length v - cs.length u) := by
  have h : ∀ n v, cs.length v = n → ∀ u, cs.BruhatLE u v →
      (R u v).coeff 0 = (-1 : ℤ) ^ (cs.length v - cs.length u) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv u huv
      by_cases hvone : v = 1
      · subst v
        have : u = 1 := cs.bruhatLE_one_iff.mp huv
        subst u
        simp [hR.diagonal]
      · obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hvone
        have hlt : cs.length (v * cs.simple i) < n := by
          simpa only [CoxeterSystem.IsRightDescent, hv] using hi
        have hvlen := cs.isRightDescent_iff.mp hi
        by_cases hu : cs.IsRightDescent u i
        · have hus : ¬cs.IsRightDescent (u * cs.simple i) i :=
            cs.isRightDescent_iff_not_isRightDescent_mul.mp hu
          have hsub := (huv.mul_simple_of_isRightDescent i hi).bruhatLE_mul_simple hus
          rw [hR.descent u v i hi hu, ih _ hlt _ rfl _ hsub]
          congr 1
          have hulen := cs.isRightDescent_iff.mp hu
          omega
        · have hsub := huv.bruhatLE_mul_simple hu
          have hle := hsub.length_le
          have hd : cs.length v - cs.length u =
              (cs.length (v * cs.simple i) - cs.length u) + 1 := by omega
          rw [hR.ascent u v i hi hu]
          simp [mul_coeff_zero, ih _ hlt _ rfl _ hsub, hd, pow_succ]
  exact h _ v rfl u huv

/-- The R-polynomial from the identity to a simple reflection is `q - 1`. -/
theorem one_simple (i : B) : R 1 (cs.simple i) = X - 1 := by
  have hi : cs.IsRightDescent (cs.simple i) i := by
    simp [CoxeterSystem.IsRightDescent]
  rw [hR.ascent 1 (cs.simple i) i hi (cs.not_isRightDescent_one i)]
  simp [hR.apply_one, cs.simple_ne_one]

end RConditions

end TauCeti
