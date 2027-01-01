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
* `RingHom.powRingHom_comm`, `RingHom.powRingHom_pow_comm`: it and its powers commute with every
  ring homomorphism.
* `TauCeti.powRingHom_eq_frobenius`: when `R` has exponential characteristic `p`, it is
  `frobenius R p`.
* `TauCeti.powRingHom_injective`: it is injective when `R` is a reduced ring.
* `TauCeti.pow_expChar_pow_injective_of_ringHom`: `x ↦ x ^ p ^ n` is injective on a reduced ring
  that receives a ring map from a semiring of exponential characteristic `p`.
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
@[simp]
theorem iterate_powRingHom (h : (p : R) = 0) (n : ℕ) (x : R) :
    (powRingHom R p h)^[n] x = x ^ p ^ n := by
  rw [funext (powRingHom_apply h), pow_iterate]

/-- Every ring homomorphism commutes with the `p`-th power maps. This is `RingHom.frobenius_comm`
for `TauCeti.powRingHom`. -/
theorem _root_.RingHom.powRingHom_comm {S : Type*} [CommSemiring S] (g : R →+* S)
    (h : (p : R) = 0) (h' : (p : S) = 0) :
    g.comp (powRingHom R p h) = (powRingHom S p h').comp g :=
  RingHom.ext fun x ↦ by simp

/-- Every ring homomorphism commutes with the powers of the `p`-th power maps. -/
theorem _root_.RingHom.powRingHom_pow_comm {S : Type*} [CommSemiring S] (g : R →+* S)
    (h : (p : R) = 0) (h' : (p : S) = 0) (n : ℕ) :
    g.comp (powRingHom R p h ^ n) = (powRingHom S p h' ^ n).comp g :=
  RingHom.ext fun x ↦ by simp

/-- When `R` has exponential characteristic `p`, the `p`-th power map is the Frobenius. -/
theorem powRingHom_eq_frobenius [ExpChar R p] (h : (p : R) = 0) :
    powRingHom R p h = frobenius R p :=
  RingHom.ext fun x ↦ by rw [powRingHom_apply, frobenius_def]

/-- In a reduced ring in which the prime `p` vanishes, the `p`-th power map is injective: an element
has at most one `p`-th root. -/
theorem powRingHom_injective {A : Type*} [CommRing A] [IsReduced A] (h : (p : A) = 0) :
    Function.Injective (powRingHom A p h) :=
  (injective_iff_map_eq_zero _).mpr fun _ hx ↦
    eq_zero_of_pow_eq_zero ((powRingHom_apply h _).symm.trans hx)

/-- **Elements of a reduced ring are determined by their `p ^ n`-th powers**, if the ring receives
a ring map from a semiring of exponential characteristic `p`. For `p = 1` the target can have any
characteristic, and `p ^ n = 1`. -/
theorem pow_expChar_pow_injective_of_ringHom {S A : Type*} [NonAssocSemiring S] [CommRing A]
    [IsReduced A] (φ : S →+* A) (p : ℕ) [hS : ExpChar S p] (n : ℕ) :
    Function.Injective fun x : A ↦ x ^ p ^ n := by
  cases hS with
  | zero => exact fun x y h ↦ by simpa using h
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩
    have h : (p : A) = 0 := by rw [← map_natCast φ, CharP.cast_eq_zero, map_zero]
    simpa only [← iterate_powRingHom h] using (powRingHom_injective h).iterate n

end TauCeti
