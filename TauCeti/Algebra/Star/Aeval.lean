/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Radical.Basic
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.Nilpotent.Defs
import TauCeti.Algebra.Star.SelfAdjoint

/-!
# Polynomial evaluation in a star algebra

Let `A` be a star algebra over a commutative semiring `R`. This file relates `Polynomial.aeval`
to the star operation and to conjugation by unitaries. When the star of `A` is proper
(`star x * x = 0` only for `x = 0`), a polynomial vanishing to some power at a normal element
vanishes there, so a normal element killed by a nonzero polynomial over a field is killed by its
radical.

## Main results

* `Polynomial.commute_star_aeval_aeval`: if `x` is normal, `star (aeval x z)` commutes with
  `aeval x w`.
* `Polynomial.aeval_eq_zero_of_aeval_pow_eq_zero`: with a proper star, if `z ^ k` vanishes at a
  normal `x`, so does `z`.
* `IsStarNormal.aeval_radical_eq_zero`: with a proper star, a normal element killed by a nonzero
  polynomial `p` over a field is killed by the radical of `p`.
* `Polynomial.aeval_eq_mul_mul_star_of_mul_eq_mul`: if `x * c = c * y` for a unitary `c`, then
  `aeval x z = c * aeval y z * star c`.
-/

public section

namespace Polynomial

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [StarRing A]

/-- At a normal element `x`, the adjoint of `aeval x z` commutes with `aeval x w`. -/
theorem commute_star_aeval_aeval (x : A) [IsStarNormal x] (z w : R[X]) :
    Commute (star (aeval x z)) (aeval x w) := by
  have h : Commute (star x) (aeval x z) := Algebra.commute_of_mem_adjoin_singleton_of_commute
    (aeval_mem_adjoin_singleton R x) (star_comm_self' x)
  have h' : Commute (star (aeval x z)) x := by simpa using h.star_star.symm
  exact Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton R x) h'

/-- If the star is proper and `x` is normal, a polynomial vanishes at `x` as soon as one of its
powers does: for `N = aeval x z`, `star N * N` is self-adjoint and nilpotent, hence zero. -/
theorem aeval_eq_zero_of_aeval_pow_eq_zero [IsProperStar A] (x : A) [IsStarNormal x] {z : R[X]}
    {k : ℕ} (h : aeval x (z ^ k) = 0) : aeval x z = 0 := by
  have hnil : IsNilpotent (aeval x z) := ⟨k, by rwa [← map_pow]⟩
  exact star_mul_self_eq_zero.mp ((IsSelfAdjoint.star_mul_self _).eq_zero_of_isNilpotent
    (Commute.isNilpotent_mul_left (commute_star_aeval_aeval x z z) hnil))

/-- If `x * c = c * y` for a unitary `c`, then `aeval x z = c * aeval y z * star c`. -/
theorem aeval_eq_mul_mul_star_of_mul_eq_mul {x y : A} {c : unitary A} (hc : x * c = c * y)
    (z : R[X]) : aeval x z = c * aeval y z * star (c : A) := by
  have hx : x = Unitary.conjStarAlgAut R A c y := by
    simp [← hc, mul_assoc]
  rw [hx, aeval_algHom_apply (Unitary.conjStarAlgAut R A c), Unitary.conjStarAlgAut_apply]

end Polynomial

open Polynomial in
/-- If the star of a `K`-algebra `A` is proper, a normal element `a` killed by a nonzero
polynomial `p` over the field `K` is killed by the radical of `p`, since `p` divides a power of its
radical. -/
theorem IsStarNormal.aeval_radical_eq_zero {K A : Type*} [Field K] [DecidableEq K] [Ring A]
    [StarRing A] [Algebra K A] [IsProperStar A] {a : A} [IsStarNormal a] {p : K[X]}
    (hp : p ≠ 0) (h : aeval a p = 0) : aeval a (UniqueFactorizationMonoid.radical p) = 0 := by
  obtain ⟨k, hk⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow hp
  exact aeval_eq_zero_of_aeval_pow_eq_zero a (k := k) (zero_dvd_iff.mp (h ▸ map_dvd (aeval a) hk))
