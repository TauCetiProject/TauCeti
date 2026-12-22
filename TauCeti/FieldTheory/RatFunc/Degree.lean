/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# Degrees of polynomial fractions

The integer degree of a polynomial divided by a power of another polynomial
is the difference of the numerator and denominator degrees.

The *map degree* `RatFunc.mapDegree f = max (deg f.num) (deg f.denom)` of a rational function
`f ∈ k(t)`, read in lowest terms, is the degree of the morphism `ℙ¹ → ℙ¹` that `f` defines when
`f` is not constant, that is, the degree `[k(t) : k(f)]` of the field extension
(`RatFunc.finrank_eq_mapDegree`), and it vanishes exactly on the constants
(`RatFunc.mapDegree_eq_zero_iff`). A polynomial has map degree equal to its degree, and a quotient
`p / q` of polynomials has map degree at most `max (deg p) (deg q)`, because reducing the fraction
to lowest terms does not increase degrees (`RatFunc.mapDegree_div_le`), with equality when `p` and
`q` are relatively prime (`RatFunc.mapDegree_div_of_isCoprime`). This bounds the degree of
a functional `j`-invariant `c₄³ / Δ` by the degrees of its numerator and denominator.
-/

public section

open Polynomial

namespace RatFunc

variable {k : Type*} [Field k]

/-- The degree of a fraction with a power of a polynomial as denominator. -/
theorem intDegree_algebraMap_div_pow {r q : k[X]} (hr : r ≠ 0) (hq : q ≠ 0) (n : ℕ) :
    (algebraMap k[X] (RatFunc k) r / (algebraMap k[X] (RatFunc k) q) ^ n).intDegree =
      (r.natDegree : ℤ) - n * q.natDegree := by
  rw [← map_pow, RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hr)
    (RatFunc.algebraMap_ne_zero (pow_ne_zero _ hq)),
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial, natDegree_pow, Nat.cast_mul]

/-! ### The degree of the map `ℙ¹ → ℙ¹` defined by a rational function -/

/-- The *map degree* of a rational function `f`: the larger of the degrees of its numerator and
denominator in lowest terms. For nonconstant `f` this is the degree of the morphism `ℙ¹ → ℙ¹`
defined by `f`, and it is `0` for constant `f`. -/
noncomputable def mapDegree (f : RatFunc k) : ℕ :=
  max f.num.natDegree f.denom.natDegree

/-- The map degree is the larger of the degrees of the numerator and denominator. -/
theorem mapDegree_def (f : RatFunc k) : f.mapDegree = max f.num.natDegree f.denom.natDegree :=
  (rfl)

/-- The map degree of `f` is the degree of the field extension `k(t) / k(f)`. For constant `f`
this extension is infinite, and both sides are `0`. -/
theorem finrank_eq_mapDegree (f : RatFunc k) :
    Module.finrank (IntermediateField.adjoin k {f}) (RatFunc k) = f.mapDegree :=
  finrank_eq_max_natDegree f

/-- A rational function has map degree zero exactly when it is constant. -/
theorem mapDegree_eq_zero_iff {f : RatFunc k} : f.mapDegree = 0 ↔ ∃ c, f = C c := by
  rw [eq_C_iff, mapDegree_def, Nat.max_eq_zero_iff]

/-- A polynomial has map degree equal to its degree. -/
@[simp]
theorem mapDegree_algebraMap (p : k[X]) :
    (algebraMap k[X] (RatFunc k) p).mapDegree = p.natDegree := by
  simp [mapDegree_def, num_algebraMap, denom_algebraMap]

/-- Constant rational functions have map degree zero. -/
@[simp]
theorem mapDegree_C (c : k) : (C c : RatFunc k).mapDegree = 0 :=
  mapDegree_eq_zero_iff.2 ⟨c, rfl⟩

/-- The zero rational function has map degree zero. -/
@[simp]
theorem mapDegree_zero : (0 : RatFunc k).mapDegree = 0 :=
  mapDegree_eq_zero_iff.2 ⟨0, (map_zero C).symm⟩

/-- The rational function one has map degree zero. -/
@[simp]
theorem mapDegree_one : (1 : RatFunc k).mapDegree = 0 :=
  mapDegree_eq_zero_iff.2 ⟨1, (map_one C).symm⟩

/-- The variable has map degree one: it defines the identity of `ℙ¹`. -/
@[simp]
theorem mapDegree_X : (X : RatFunc k).mapDegree = 1 := by
  rw [← algebraMap_X, mapDegree_algebraMap, natDegree_X]

/-- Reducing a fraction `p / q` of polynomials to lowest terms does not increase degrees, so its
map degree is at most `max (deg p) (deg q)`. -/
theorem mapDegree_div_le (p q : k[X]) :
    (algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q).mapDegree ≤
      max p.natDegree q.natDegree := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  refine max_le_max ?_ ?_
  · rcases eq_or_ne p 0 with rfl | hp
    · simp
    exact natDegree_le_of_dvd (num_div_dvd p hq) hp
  · exact natDegree_le_of_dvd (denom_div_dvd p q) hq

/-- A fraction `p / q` of relatively prime polynomials is already in lowest terms, so its map degree
is `max (deg p) (deg q)`. -/
theorem mapDegree_div_of_isCoprime {p q : k[X]} (h : IsCoprime p q) :
    (algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q).mapDegree =
      max p.natDegree q.natDegree := by
  rcases eq_or_ne q 0 with rfl | hq
  · have hp : IsUnit p := isCoprime_zero_right.mp h
    simp [natDegree_eq_zero_of_isUnit hp]
  set f := algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q with hf
  have hcross : f.num * q = p * f.denom := (num_mul_eq_mul_denom_iff hq).2 hf
  have hnum : Associated f.num p := associated_of_dvd_dvd (num_div_dvd p hq)
    (h.dvd_of_dvd_mul_right (hcross ▸ dvd_mul_right p _))
  have hdenom : Associated f.denom q := associated_of_dvd_dvd (denom_div_dvd p q)
    (h.symm.dvd_of_dvd_mul_left (hcross ▸ dvd_mul_left q _))
  rw [mapDegree_def, natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hnum),
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hdenom)]

end RatFunc
