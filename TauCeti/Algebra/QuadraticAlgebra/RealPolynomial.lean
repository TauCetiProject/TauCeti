/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.ComputeDegree
import TauCeti.Algebra.QuadraticAlgebra.Basic

/-!
# Polynomials over `R` and their roots in a quadratic algebra

For a polynomial `T` over a commutative ring (or, for the second fact, semiring) `R`, viewed over
`QuadraticAlgebra R a b`:

* conjugation maps roots of `T` to roots (`QuadraticAlgebra.isRoot_map_star`);
* a root with zero imaginary part gives the root `Re z` of `T`
  (`QuadraticAlgebra.isRoot_re_of_isRoot_map`).

For `R[i] = QuadraticAlgebra R (-1) 0`, the real polynomial `X² - 2 Re(z) X + |z|²` is
`(X - z)(X - star z)` (`QuadraticAlgebra.map_X_sq_sub_C_mul_X_add_C_eq_mul_star`). If `R` has no
zero divisors, it divides `T` when `z` is a root of `T` with nonzero imaginary part
(`QuadraticAlgebra.X_sq_sub_C_mul_X_add_C_dvd_of_isRoot_map`). If `R[i]` is a domain, for instance
over a field in which `-1` is not a square, then moreover `{z, star z} ≤ roots`
(`QuadraticAlgebra.pair_star_le_roots_map`).

These facts are adapted from B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>, file
`POLY/RealRoots/Normal.lean`.
-/

public section

open Polynomial

namespace QuadraticAlgebra

section CommSemiring

variable {R : Type*} [CommSemiring R] {a b : R}

/-- A root in `QuadraticAlgebra R a b` with zero imaginary part of a polynomial over `R` gives
the root `Re z` of the polynomial. -/
theorem isRoot_re_of_isRoot_map {T : R[X]} {z : QuadraticAlgebra R a b}
    (hz : (T.map (algebraMap R (QuadraticAlgebra R a b))).IsRoot z) (h : z.im = 0) :
    T.IsRoot z.re := by
  rwa [← algebraMap_re_of_im_eq_zero h, IsRoot, eval_map, eval₂_at_apply,
    map_eq_zero_iff _ algebraMap_injective] at hz

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] {a b : R}

/-- Conjugation maps a root in `QuadraticAlgebra R a b` of a polynomial over `R` to a root. -/
theorem isRoot_map_star {T : R[X]} {z : QuadraticAlgebra R a b}
    (hz : (T.map (algebraMap R (QuadraticAlgebra R a b))).IsRoot z) :
    (T.map (algebraMap R (QuadraticAlgebra R a b))).IsRoot (star z) := by
  rw [IsRoot, eval_map_algebraMap] at hz ⊢
  rw [← starAlgEquiv_apply, aeval_algHom_apply, hz, map_zero]

/-- The real polynomial `X² - 2 Re(z) X + |z|²` is `(X - z)(X - star z)` over
`R[i] = QuadraticAlgebra R (-1) 0`. -/
theorem map_X_sq_sub_C_mul_X_add_C_eq_mul_star (z : QuadraticAlgebra R (-1) 0) :
    (X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2) : R[X]).map
        (algebraMap R (QuadraticAlgebra R (-1) 0)) = (X - C z) * (X - C (star z)) := by
  have h1 : algebraMap R (QuadraticAlgebra R (-1) 0) (2 * z.re) = z + star z := by
    ext <;> simp [two_mul]
  -- `Re(z)² + Im(z)²` is the norm of `z`
  have h2 : algebraMap R (QuadraticAlgebra R (-1) 0) (z.re ^ 2 + z.im ^ 2) = z * star z := by
    rw [← algebraMap_norm_eq_mul_star, norm_def]
    congr 1
    ring
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    map_X, map_C, h1, h2]
  simp only [Polynomial.C_add, Polynomial.C_mul]
  ring

/-- Let `R` be a commutative ring without zero divisors. If `z ∈ R[i]` with nonzero imaginary part
is a root of a polynomial `T` over `R`, then `X² - 2 Re(z) X + |z|²` divides `T`. -/
theorem X_sq_sub_C_mul_X_add_C_dvd_of_isRoot_map [NoZeroDivisors R] {T : R[X]}
    {z : QuadraticAlgebra R (-1) 0}
    (hz : (T.map (algebraMap R (QuadraticAlgebra R (-1) 0))).IsRoot z) (him : z.im ≠ 0) :
    (X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2) : R[X]) ∣ T := by
  have : Nontrivial R := nontrivial_of_ne _ _ him
  set D : R[X] := X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2) with hD
  have hDm : D.Monic := by
    rw [hD]
    monicity!
  have hDdeg : D.natDegree = 2 := by
    rw [hD]
    compute_degree!
  have hDz : aeval z D = 0 := by
    rw [← eval_map_algebraMap, hD, map_X_sq_sub_C_mul_X_add_C_eq_mul_star]
    simp
  rw [IsRoot, eval_map_algebraMap] at hz
  -- The remainder `u X + v` vanishes at `z`; its imaginary part there is `u * Im z`.
  obtain ⟨u, v, huv⟩ := exists_eq_X_add_C_of_natDegree_le_one (p := T %ₘ D) (by
    have := natDegree_modByMonic_lt T hDm (by rintro h; simp [h] at hDdeg)
    omega)
  have hr := aeval_modByMonic_eq_self_of_root (p := T) hDz
  rw [hz, huv, map_add, map_mul, aeval_C, aeval_C, aeval_X] at hr
  have hu : u = 0 := by simpa [him] using congrArg im hr
  have hv : v = 0 := by simpa [hu] using congrArg re hr
  rw [← modByMonic_eq_zero_iff_dvd hDm, huv, hu, hv]
  simp

/-- Suppose that `R[i]` is a domain, for instance `R` a field in which `-1` is not a square. If
`z ∈ R[i]` with nonzero imaginary part is a root of a nonzero polynomial `T` over `R`, then
`{z, star z}` is a submultiset of the roots of `T` in `R[i]`, counted with multiplicity. -/
theorem pair_star_le_roots_map [IsDomain (QuadraticAlgebra R (-1) 0)] {T : R[X]} (hT : T ≠ 0)
    {z : QuadraticAlgebra R (-1) 0}
    (hz : (T.map (algebraMap R (QuadraticAlgebra R (-1) 0))).IsRoot z) (him : z.im ≠ 0) :
    ({z, star z} : Multiset (QuadraticAlgebra R (-1) 0)) ≤
      (T.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots := by
  have hinj := algebraMap_injective (R := R) (a := -1) (b := 0)
  have hT' := (Polynomial.map_ne_zero_iff hinj).2 hT
  have : NoZeroDivisors R := hinj.noZeroDivisors _ (map_zero _) (map_mul _)
  have hdvd := Polynomial.map_dvd (algebraMap R (QuadraticAlgebra R (-1) 0))
    (X_sq_sub_C_mul_X_add_C_dvd_of_isRoot_map hz him)
  rw [map_X_sq_sub_C_mul_X_add_C_eq_mul_star] at hdvd
  have hle := roots.le_of_dvd hT' hdvd
  rwa [roots_mul (mul_ne_zero (X_sub_C_ne_zero z) (X_sub_C_ne_zero (star z))), roots_X_sub_C,
    roots_X_sub_C, Multiset.singleton_add] at hle

end CommRing

end QuadraticAlgebra
