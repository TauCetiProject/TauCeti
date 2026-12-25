/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Frobenius

/-!
# The `p`-th power map of a ring in which a prime `p` vanishes

If `p` is a prime and `p = 0` in a commutative semiring `R`, then `x ↦ x ^ p` is a ring
endomorphism of `R`. Mathlib's `frobenius R p` packages this under the hypothesis
`ExpChar R p`, which the zero ring does not satisfy for a prime `p`. The sections of the structure
sheaf of a scheme over `𝔽_p` include the zero ring (the sections over the empty open), so the
absolute Frobenius of such a scheme is built from `TauCeti.powRingHom`, which only asks that `p`
vanish in `R`.

## Main definitions

* `TauCeti.powRingHom R p h`: the ring endomorphism `x ↦ x ^ p` of `R`, for `h : (p : R) = 0`.

## Main results

* `TauCeti.iterate_powRingHom`: its `n`-th iterate is `x ↦ x ^ p ^ n`.
* `TauCeti.powRingHom_eq_frobenius`: when `R` has exponential characteristic `p`, it is
  `frobenius R p`.
* `TauCeti.powRingHom_injective`: it is injective when `R` is a reduced ring.
* `TauCeti.natCast_eq_zero_of_algebra`: the hypothesis `(p : A) = 0` holds in every algebra `A`
  over a semiring of characteristic `p`.
-/

public section

namespace TauCeti

variable (R : Type*) [CommSemiring R] (p : ℕ) [hp : Fact p.Prime]

/-- The `p`-th power map `x ↦ x ^ p` on a commutative semiring in which the prime `p` vanishes,
as a ring endomorphism. Unlike `frobenius R p`, it is defined for the zero ring. -/
def powRingHom (h : (p : R) = 0) : R →+* R where
  __ := powMonoidHom p
  map_zero' := zero_pow hp.out.ne_zero
  map_add' x y := by simp [add_pow_prime_eq hp.out, h]

variable {R p}

@[simp]
theorem powRingHom_apply (h : (p : R) = 0) (x : R) : powRingHom R p h x = x ^ p := (rfl)

/-- The `n`-th iterate of the `p`-th power map is the `p ^ n`-th power map. -/
theorem iterate_powRingHom (h : (p : R) = 0) (n : ℕ) (x : R) :
    (powRingHom R p h)^[n] x = x ^ p ^ n :=
  congrFun (pow_iterate p n) x

/-- When `R` has exponential characteristic `p`, the `p`-th power map is the Frobenius. -/
theorem powRingHom_eq_frobenius [ExpChar R p] (h : (p : R) = 0) :
    powRingHom R p h = frobenius R p :=
  RingHom.ext fun x ↦ by rw [powRingHom_apply, frobenius_def]

/-- The characteristic of a semiring vanishes in every algebra over it, including the zero ring,
which does not have that characteristic. -/
theorem natCast_eq_zero_of_algebra (R : Type*) [CommSemiring R] (p : ℕ) [CharP R p] (A : Type*)
    [Semiring A] [Algebra R A] : (p : A) = 0 := by
  rw [← map_natCast (algebraMap R A), CharP.cast_eq_zero, map_zero]

/-- In a reduced ring in which the prime `p` vanishes, the `p`-th power map is injective: an element
has at most one `p`-th root. -/
theorem powRingHom_injective {A : Type*} [CommRing A] [IsReduced A] (h : (p : A) = 0) :
    Function.Injective (powRingHom A p h) :=
  (injective_iff_map_eq_zero _).mpr fun _ hx ↦
    eq_zero_of_pow_eq_zero ((powRingHom_apply h _).symm.trans hx)

end TauCeti
