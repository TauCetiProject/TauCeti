/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.QuadraticDiscriminant
public import Mathlib.FieldTheory.IsRealClosed.Basic

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import Mathlib.Tactic
import TauCeti.Algebra.Polynomial.Eval.Degree

/-! # Signs of quadratics over real closed fields

An irreducible quadratic over an ordered real closed field has negative discriminant.
Its value is therefore everywhere nonzero and has the sign of its leading coefficient.
The discriminant criterion also gives the converse characterization of irreducibility.
These facts supply the quadratic case of the algebraic polynomial intermediate value theorem.

`Polynomial.eq_sq_or_eq_C_mul_one_add_sq_of_nonneg` classifies nonnegative polynomials of
degree at most two as squares or positive multiples of one plus a square.

The general sign calculation in `TauCeti.Algebra.Polynomial.QuadraticDiscriminant` only
requires an ordered ring; real closedness is used to turn a nonnegative discriminant into a
square. The quadratic discriminant and root criteria are those of
`Mathlib.Algebra.QuadraticDiscriminant`.
-/

public section

namespace TauCeti

open _root_.Polynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable [IsRealClosed R]

/-- A genuine quadratic over a real closed field is irreducible exactly when its
discriminant is negative. -/
@[simp]
theorem irreducible_quadratic_iff_discrim_neg {a b c : R} (ha : a ≠ 0) :
    Irreducible (C a * X ^ 2 + C b * X + C c) ↔ discrim a b c < 0 := by
  let p : R[X] := C a * X ^ 2 + C b * X + C c
  have hdeg : p.natDegree = 2 := natDegree_quadratic ha
  constructor
  · intro hi
    by_contra hn
    have hd : 0 ≤ discrim a b c := le_of_not_gt hn
    obtain ⟨s, hs⟩ := (IsRealClosed.nonneg_iff_isSquare.mp hd)
    obtain ⟨x, hx⟩ := exists_quadratic_eq_zero ha ⟨s, hs⟩
    have hroot : p.IsRoot x := by
      simp only [p, IsRoot, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      nlinarith [hx]
    exact (hi.not_isRoot_of_natDegree_ne_one (by rw [hdeg]; decide)) hroot
  · intro hd
    have hnot : ∀ x, ¬ p.IsRoot x := by
      intro x
      have hsq : ∀ s : R, discrim a b c ≠ s ^ 2 := by
        intro s hs
        exact (not_le.mpr hd) (by rw [hs]; exact sq_nonneg s)
      simpa only [p, IsRoot, eval_add, eval_mul, eval_pow, eval_C, eval_X, sq] using
        quadratic_ne_zero_of_discrim_ne_sq hsq x
    exact irreducible_of_degree_le_three_of_not_isRoot (p := p)
      (by rw [Finset.mem_Icc, hdeg]; decide) hnot

/-- Positivity of the value of an irreducible quadratic over a real closed field is equivalent
to positivity of its leading coefficient. -/
theorem irreducible_quadratic_eval_pos_iff {a b c : R} (ha : a ≠ 0)
    (hi : Irreducible (C a * X ^ 2 + C b * X + C c)) (x : R) :
    0 < (C a * X ^ 2 + C b * X + C c).eval x ↔ 0 < a := by
  exact quadratic_pos_iff_of_discrim_neg ((irreducible_quadratic_iff_discrim_neg ha).mp hi) x

/-- The negative-sign counterpart of `irreducible_quadratic_eval_pos_iff`. -/
theorem irreducible_quadratic_eval_neg_iff {a b c : R} (ha : a ≠ 0)
    (hi : Irreducible (C a * X ^ 2 + C b * X + C c)) (x : R) :
    (C a * X ^ 2 + C b * X + C c).eval x < 0 ↔ a < 0 := by
  exact quadratic_neg_iff_of_discrim_neg ((irreducible_quadratic_iff_discrim_neg ha).mp hi) x

/-- The value of an irreducible polynomial of degree two is positive exactly when its leading
coefficient is positive. This form does not require a coefficient presentation. -/
@[simp]
theorem irreducible_quadratic_eval_pos_iff_leadingCoeff_pos {p : R[X]} (hi : Irreducible p)
    (hdeg : p.natDegree = 2) (x : R) : 0 < p.eval x ↔ 0 < p.leadingCoeff := by
  have hrepr := eq_quadratic_of_degree_le_two (p := p) (degree_le_of_natDegree_le hdeg.le)
  have ha : p.coeff 2 ≠ 0 := by
    simpa only [leadingCoeff, hdeg] using (leadingCoeff_ne_zero.mpr hi.ne_zero)
  have h := irreducible_quadratic_eval_pos_iff ha (hrepr ▸ hi) x
  rw [← hrepr] at h
  simpa only [leadingCoeff, hdeg] using h

/-- The negative-sign form for an arbitrary irreducible quadratic. -/
@[simp]
theorem irreducible_quadratic_eval_neg_iff_leadingCoeff_neg {p : R[X]} (hi : Irreducible p)
    (hdeg : p.natDegree = 2) (x : R) : p.eval x < 0 ↔ p.leadingCoeff < 0 := by
  have hrepr := eq_quadratic_of_degree_le_two (p := p) (degree_le_of_natDegree_le hdeg.le)
  have ha : p.coeff 2 ≠ 0 := by
    simpa only [leadingCoeff, hdeg] using (leadingCoeff_ne_zero.mpr hi.ne_zero)
  have h := irreducible_quadratic_eval_neg_iff ha (hrepr ▸ hi) x
  rw [← hrepr] at h
  simpa only [leadingCoeff, hdeg] using h

/-- An irreducible quadratic has the same nonzero sign at any two points. -/
theorem irreducible_quadratic_eval_mul_pos {p : R[X]} (hp : Irreducible p)
    (hdeg : p.natDegree = 2) (a b : R) : 0 < p.eval a * p.eval b := by
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hp.ne_zero) with h | h
  · exact mul_pos_of_neg_of_neg
      ((irreducible_quadratic_eval_neg_iff_leadingCoeff_neg hp hdeg a).mpr h)
      ((irreducible_quadratic_eval_neg_iff_leadingCoeff_neg hp hdeg b).mpr h)
  · exact mul_pos ((irreducible_quadratic_eval_pos_iff_leadingCoeff_pos hp hdeg a).mpr h)
      ((irreducible_quadratic_eval_pos_iff_leadingCoeff_pos hp hdeg b).mpr h)

end TauCeti

namespace Polynomial

variable {R : Type*} [Field R] [IsRealClosed R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Nonnegative polynomials of degree at most two.** Over an ordered real closed field, a
polynomial of degree at most two that is nonnegative on `R` is the square of a polynomial
`C m * X + C n`, or a positive multiple of `1 + (C σ * (X - C r)) ^ 2` with `σ ≠ 0`. -/
theorem eq_sq_or_eq_C_mul_one_add_sq_of_nonneg {p : R[X]} (hdeg : p.natDegree ≤ 2)
    (hp : ∀ x, 0 ≤ p.eval x) :
    (∃ m n : R, p = (C m * X + C n) ^ 2) ∨
      ∃ α σ r : R, 0 < α ∧ σ ≠ 0 ∧ p = C α * (1 + (C σ * (X - C r)) ^ 2) := by
  have hq := eq_quadratic_of_degree_le_two (degree_le_of_natDegree_le hdeg)
  set a := p.coeff 2
  set b := p.coeff 1
  set c := p.coeff 0
  have hev (x : R) : p.eval x = a * (x * x) + b * x + c := by
    rw [eval_eq_of_natDegree_le_two hdeg]
    ring
  have hdisc : b ^ 2 ≤ 4 * a * c := by
    have := discrim_le_zero fun x ↦ hev x ▸ hp x
    rw [discrim] at this
    linarith
  have hc : 0 ≤ c := by simpa [hev] using hp 0
  -- `C a * X ^ 2 + C b * X + C c` with `a = m², b = 2 m n, c = n²` is a square.
  have hsq (m n : R) (h₂ : m ^ 2 = a) (h₁ : 2 * m * n = b) (h₀ : n ^ 2 = c) :
      p = (C m * X + C n) ^ 2 := by
    rw [hq, ← h₂, ← h₁, ← h₀]
    simp only [map_pow, map_mul, map_ofNat]
    ring
  rcases eq_or_ne a 0 with ha | ha
  · obtain ⟨n, hn⟩ := IsSquare.of_nonneg hc
    have hb : b = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg b])
    exact .inl ⟨0, n, hsq 0 n (by rw [ha]; ring) (by rw [hb]; ring) (by rw [hn]; ring)⟩
  have hapos : 0 < a := by
    refine ha.lt_of_le' (not_lt.1 fun hneg ↦ ?_)
    nlinarith [hp 1, hp (-1), hev 1, hev (-1), sq_nonneg b]
  obtain ⟨m, hm⟩ := IsSquare.of_nonneg hapos.le
  have hm0 : m ≠ 0 := by rintro rfl; simp [hm] at ha
  rcases hdisc.eq_or_lt with hbac | hlt
  · refine .inl ⟨m, b / (2 * m), hsq _ _ (by rw [hm]; ring) (by field_simp) ?_⟩
    field_simp
    rw [hbac, hm]
    ring
  -- `p = α (1 + (a / α) (X - r)²)` with `α = (4 a c - b²) / (4 a) > 0` and `r = -b / (2 a)`.
  set α := (4 * a * c - b ^ 2) / (4 * a)
  have hα : 0 < α := div_pos (by linarith) (by positivity)
  obtain ⟨σ, hσ⟩ := IsSquare.of_nonneg (div_pos hapos hα).le
  have hσ0 : σ ≠ 0 := by rintro rfl; simp [div_eq_zero_iff, ha, hα.ne'] at hσ
  obtain ⟨r, hr⟩ : ∃ r : R, r = -b / (2 * a) := ⟨_, rfl⟩
  refine .inr ⟨α, σ, r, hα, hσ0, ?_⟩
  have e₂ : α * σ ^ 2 = a := by rw [sq, ← hσ]; field_simp
  have e₁ : -2 * (α * σ ^ 2) * r = b := by rw [e₂, hr]; field_simp
  have e₀ : α + α * σ ^ 2 * r ^ 2 = c := by rw [e₂, hr]; simp only [α]; field_simp; ring
  rw [hq, ← e₂, ← e₁, ← e₀]
  simp only [map_add, map_mul, map_pow, map_neg, map_ofNat]
  ring

end Polynomial
