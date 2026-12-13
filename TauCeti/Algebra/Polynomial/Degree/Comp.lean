/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Degree.PrimeQuotient

/-!
# Right cancellation and compositional inverses

Over a domain, the degree of a composition is the product of the degrees
(`Polynomial.natDegree_comp`), so two polynomials with `p.comp q = X` both have degree one. Over
a reduced commutative ring the same conclusion holds for the degree bound: modulo every prime
ideal the composition identity persists in a polynomial domain, so every coefficient of degree
at least two of `p` or `q` lies in every prime ideal, hence is nilpotent
(`Polynomial.isNilpotent_coeff_of_forall_natDegree_map_mk_le`) and thus zero.

Reducedness cannot be dropped: over `ℤ[ε]/(ε²)` the polynomials `X + ε X²` and `X - ε X²` are
inverse to each other under composition.

Conversely, over a field every polynomial of degree one has a two-sided compositional inverse.
Over a domain, composition on the right with a nonconstant polynomial is injective; both facts
are used to move linear changes of variable across decompositions `f = g.comp h`.

## Main results

* `Polynomial.natDegree_map_mk_eq_one_of_comp_eq_X`: over any commutative ring, `p.comp q = X`
  forces both `p` and `q` to have degree one modulo every prime ideal.
* `Polynomial.isNilpotent_coeff_of_comp_eq_X`: over any commutative ring, the coefficients of
  degree at least two of `p` and `q` are nilpotent.
* `Polynomial.natDegree_le_one_of_comp_eq_X_left`: over a reduced ring, `p.comp q = X` forces
  `p.natDegree ≤ 1`.
* `Polynomial.natDegree_le_one_of_comp_eq_X_right`: under the same hypothesis, `q.natDegree ≤ 1`.
* `Polynomial.exists_comp_eq_X_of_natDegree_eq_one`: over a field, a polynomial of degree one has
  a two-sided compositional inverse of degree one.
* `Polynomial.comp_right_cancel`: over a domain, `p.comp h = q.comp h` with `h` nonconstant
  implies `p = q`.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- Modulo a prime ideal, both factors of a compositional identity `p.comp q = X` have degree
one. This holds over any commutative ring, reduced or not. -/
theorem natDegree_map_mk_eq_one_of_comp_eq_X {p q : R[X]} (h : p.comp q = X)
    (P : Ideal R) [P.IsPrime] :
    (p.map (Ideal.Quotient.mk P)).natDegree = 1 ∧ (q.map (Ideal.Quotient.mk P)).natDegree = 1 := by
  have hmap : (p.map (Ideal.Quotient.mk P)).comp (q.map (Ideal.Quotient.mk P)) = X := by
    rw [← map_comp, h, map_X]
  have hdeg := congrArg natDegree hmap
  rw [natDegree_comp, natDegree_X] at hdeg
  exact ⟨Nat.eq_one_of_mul_eq_one_right hdeg, Nat.eq_one_of_mul_eq_one_left hdeg⟩

/-- Over any commutative ring, if `p.comp q = X` then the coefficients of degree at least two of
both `p` and `q` are nilpotent. In particular a nonnilpotent coefficient of degree at least two
rules out a compositional inverse on either side. -/
theorem isNilpotent_coeff_of_comp_eq_X {p q : R[X]} (h : p.comp q = X) {n : ℕ} (hn : 1 < n) :
    IsNilpotent (p.coeff n) ∧ IsNilpotent (q.coeff n) :=
  ⟨isNilpotent_coeff_of_forall_natDegree_map_mk_le
      (fun P _ => (natDegree_map_mk_eq_one_of_comp_eq_X h P).1.le) hn,
    isNilpotent_coeff_of_forall_natDegree_map_mk_le
      (fun P _ => (natDegree_map_mk_eq_one_of_comp_eq_X h P).2.le) hn⟩

/-- Over a reduced commutative ring, a polynomial `p` with a right compositional inverse, that
is `p.comp q = X`, has degree at most one. Without reducedness this fails: over `ℤ[ε]/(ε²)`,
`(X + ε X²).comp (X - ε X²) = X`. -/
theorem natDegree_le_one_of_comp_eq_X_left [IsReduced R] {p q : R[X]} (h : p.comp q = X) :
    p.natDegree ≤ 1 :=
  natDegree_le_iff_coeff_eq_zero.2 fun _ hn =>
    IsReduced.eq_zero _ (isNilpotent_coeff_of_comp_eq_X h (by exact_mod_cast hn)).1

/-- Over a reduced commutative ring, a polynomial `q` with a left compositional inverse, that is
`p.comp q = X`, has degree at most one. -/
theorem natDegree_le_one_of_comp_eq_X_right [IsReduced R] {p q : R[X]} (h : p.comp q = X) :
    q.natDegree ≤ 1 :=
  natDegree_le_iff_coeff_eq_zero.2 fun _ hn =>
    IsReduced.eq_zero _ (isNilpotent_coeff_of_comp_eq_X h (by exact_mod_cast hn)).2

/-- Over a domain, composition on the right with a nonconstant polynomial is injective. The
hypotheses are needed: over `ZMod 4`, `(2 * X).comp (2 * X) = 0 = (0 : (ZMod 4)[X]).comp (2 * X)`,
and `X.comp 3 = 3 = (3 : ℚ[X]).comp 3`. -/
theorem comp_left_injective [NoZeroDivisors R] {h : R[X]} (hh : 0 < h.natDegree) :
    Function.Injective fun p : R[X] ↦ p.comp h := by
  intro p q hpq
  have key : (p - q).comp h = 0 := by rw [sub_comp]; exact sub_eq_zero.mpr hpq
  rcases comp_eq_zero_iff.mp key with h0 | h0
  · exact sub_eq_zero.mp h0
  · rw [h0.2, natDegree_C] at hh
    exact absurd hh (lt_irrefl 0)

/-- **Right cancellation**: over a domain, `p.comp h = q.comp h` with `h` nonconstant implies
`p = q`. -/
theorem comp_right_cancel [NoZeroDivisors R] {p q h : R[X]} (hpq : p.comp h = q.comp h)
    (hh : 0 < h.natDegree) : p = q :=
  comp_left_injective hh hpq

/-- Over a field, a polynomial of degree one has a two-sided inverse under composition, itself
of degree one. -/
theorem exists_comp_eq_X_of_natDegree_eq_one {K : Type*} [Field K] {l : K[X]}
    (hl : l.natDegree = 1) : ∃ l' : K[X], l'.natDegree = 1 ∧ l.comp l' = X ∧ l'.comp l = X := by
  obtain ⟨a, ha, b, rfl⟩ := natDegree_eq_one.mp hl
  have h₁ : (C a * X + C b).comp (C a⁻¹ * (X - C b)) = X := by
    simp only [add_comp, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1,
      one_mul, sub_add_cancel]
  have h₂ : (C a⁻¹ * (X - C b)).comp (C a * X + C b) = X := by
    simp only [mul_comp, sub_comp, C_comp, X_comp, add_sub_cancel_right, ← mul_assoc, ← C_mul,
      inv_mul_cancel₀ ha, C_1, one_mul]
  refine ⟨_, ?_, h₁, h₂⟩
  have hdeg := congrArg natDegree h₂
  rwa [natDegree_comp, hl, mul_one, natDegree_X] at hdeg

end Polynomial
