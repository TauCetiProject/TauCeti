/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import TauCeti.Algebra.Ring.Semireal
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Linarith

/-!
# Polynomials over `R` and their roots in a quadratic algebra

For a polynomial `T` over a commutative ring `R`, viewed over `QuadraticAlgebra R a b`:

* conjugation maps roots of `T` to roots (`QuadraticAlgebra.isRoot_map_star`);
* an element with zero imaginary part is the image of its real part
  (`QuadraticAlgebra.algebraMap_re_of_im_eq_zero`), so a root with zero imaginary part gives the
  root `Re z` of `T` (`QuadraticAlgebra.isRoot_re_of_isRoot_map`);
* over a strictly ordered ring, an element with nonzero imaginary part differs from its conjugate
  (`QuadraticAlgebra.star_ne_self_of_im_ne_zero`).

For `R[i] = QuadraticAlgebra R (-1) 0`, the real polynomial `X² - 2 Re(z) X + |z|²` is
`(X - z)(X - star z)` (`QuadraticAlgebra.map_X_sq_sub_C_mul_X_add_C_eq_mul_star`). Over an ordered
field, where `R[i]` is a field, it divides `T` when `z` is a root of `T` with nonzero imaginary
part (`QuadraticAlgebra.X_sq_sub_C_mul_X_add_C_dvd_of_isRoot_map`), and then `z` and `star z` are
two distinct roots: `{z, star z} ≤ roots` (`QuadraticAlgebra.pair_star_le_roots_map`).

These facts are adapted from B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>, file
`POLY/RealRoots/Normal.lean`.
-/

public section

open Polynomial

namespace QuadraticAlgebra

section CommRing

variable {R : Type*} [CommRing R] {a b : R}

/-- Conjugation maps a root in `QuadraticAlgebra R a b` of a polynomial over `R` to a root. -/
theorem isRoot_map_star {T : R[X]} {z : QuadraticAlgebra R a b}
    (hz : (T.map (algebraMap R (QuadraticAlgebra R a b))).IsRoot z) :
    (T.map (algebraMap R (QuadraticAlgebra R a b))).IsRoot (star z) := by
  rw [IsRoot, eval_map_algebraMap] at hz ⊢
  rw [← starAlgEquiv_apply, aeval_algHom_apply, hz, map_zero]

/-- An element of `QuadraticAlgebra R a b` with zero imaginary part is the image of its real
part. -/
theorem algebraMap_re_of_im_eq_zero {z : QuadraticAlgebra R a b} (h : z.im = 0) :
    algebraMap R (QuadraticAlgebra R a b) z.re = z :=
  QuadraticAlgebra.ext (by simp) (by simp [h])

/-- A root in `QuadraticAlgebra R a b` with zero imaginary part of a polynomial over `R` gives
the root `Re z` of the polynomial. -/
theorem isRoot_re_of_isRoot_map {T : R[X]} {z : QuadraticAlgebra R a b}
    (hz : (T.map (algebraMap R (QuadraticAlgebra R a b))).IsRoot z) (h : z.im = 0) :
    T.IsRoot z.re := by
  rwa [← algebraMap_re_of_im_eq_zero h, IsRoot, eval_map, eval₂_at_apply,
    map_eq_zero_iff _ algebraMap_injective] at hz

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
  rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X,
    map_C, map_C, h1, h2, Polynomial.C_add, Polynomial.C_mul]
  ring

end CommRing

section Ordered

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}

/-- Over a strictly ordered ring, an element of `QuadraticAlgebra R a b` with nonzero imaginary
part differs from its conjugate. -/
theorem star_ne_self_of_im_ne_zero {z : QuadraticAlgebra R a b} (h : z.im ≠ 0) : star z ≠ z :=
  fun he ↦ h (by
    have him := congrArg im he
    rw [im_star] at him
    linarith)

end Ordered

section Field

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- If `z ∈ R[i] \ R` is a root of a polynomial `T` over an ordered field `R`, then
`X² - 2 Re(z) X + |z|²` divides `T`. -/
theorem X_sq_sub_C_mul_X_add_C_dvd_of_isRoot_map {T : R[X]} {z : QuadraticAlgebra R (-1) 0}
    (hz : (T.map (algebraMap R (QuadraticAlgebra R (-1) 0))).IsRoot z) (him : z.im ≠ 0) :
    (X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2) : R[X]) ∣ T := by
  set ι := algebraMap R (QuadraticAlgebra R (-1) 0)
  rw [← map_dvd_map' ι, map_X_sq_sub_C_mul_X_add_C_eq_mul_star]
  set U := T.map ι /ₘ (X - C z)
  have hU : (X - C z) * U = T.map ι := mul_divByMonic_eq_iff_isRoot.2 hz
  -- `star z` is a root of `T` other than `z`, hence a root of the quotient `U`
  have hroot : U.IsRoot (star z) := by
    have h := isRoot_map_star hz
    rw [← hU, IsRoot, eval_mul, eval_sub, eval_X, eval_C] at h
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 (star_ne_self_of_im_ne_zero him))
  rw [← hU]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.2 hroot)

/-- A root `z ∈ R[i] \ R` of a nonzero polynomial `T` over an ordered field `R` and its
conjugate are two distinct roots: `{z, star z}` is a submultiset of the roots of `T` in `R[i]`. -/
theorem pair_star_le_roots_map {T : R[X]} (hT : T ≠ 0) {z : QuadraticAlgebra R (-1) 0}
    (hz : (T.map (algebraMap R (QuadraticAlgebra R (-1) 0))).IsRoot z) (him : z.im ≠ 0) :
    ({z, star z} : Multiset (QuadraticAlgebra R (-1) 0)) ≤
      (T.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots := by
  have hT' := Polynomial.map_ne_zero (f := algebraMap R (QuadraticAlgebra R (-1) 0)) hT
  rw [Multiset.le_iff_subset (by simpa using (star_ne_self_of_im_ne_zero him).symm)]
  intro w hw
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact (mem_roots hT').2 hz
  · exact (mem_roots hT').2 (isRoot_map_star hz)

end Field

end QuadraticAlgebra
