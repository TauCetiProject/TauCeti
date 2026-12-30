/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Quadratic.Model
public import TauCeti.NumberTheory.QuadraticOrder.PrimeIdeal
public import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.Algebra.Squarefree
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Ideal.Operations

/-!
# Explicit prime ideals of the ring of integers of `ℚ(√d)`

Let `d` be a squarefree nonsquare integer and `K = QuadraticAlgebra ℚ d 0` the model of `ℚ(√d)`.
Through the coordinate equivalences `QuadraticAlgebra.ringOfIntegersEquiv` (`𝓞 K ≅ ℤ[√d]` for
`d ≢ 1 (mod 4)`) and `QuadraticAlgebra.ringOfIntegersEquivHalf` (`𝓞 K ≅ ℤ[(1 + √d)/2]` for
`d ≡ 1 (mod 4)`), this file transports the explicit prime ideals of an integral quadratic algebra
(`TauCeti.NumberTheory.QuadraticOrder.PrimeIdeal`) to `𝓞 K`. Write `√d ∈ 𝓞 K` for
`NumberField.integralSqrt` and `η = (1 + √d)/2` for `NumberField.halfGen`. For every rational
prime `p`, the prime `2` included:

* if `d ≢ 1 (mod 4)` and `r² ≡ d (mod p)`, then `(p, √d - r)` is a maximal ideal of norm `p` and
  `(p) = (p, √d - r) (p, √d + r)`;
* if `d ≡ 1 (mod 4)` and `r² - r ≡ (d - 1)/4 (mod p)`, then `(p, η - r)` is a maximal ideal of
  norm `p` and `(p) = (p, η - r) (p, η - (1 - r))`;
* otherwise, when the relevant polynomial has no root modulo `p`, the ideal `(p)` is maximal:
  `p` is inert.

Every prime of `𝓞 K` above `p` is one of these ideals. The two factors coincide exactly when `p`
divides the discriminant of `K`, which is `4d`, respectively `d`; then `(p)` is the square of the
single prime above `p`. So these statements cover split, ramified and inert primes. The ramified
primes are explicit: `(p) = (p, √d) ^ 2` for every prime `p ∣ d`, and
`(2) = (2, √d - 1) ^ 2` for `d ≡ 3 (mod 4)`. The factorization needs no case distinction at `2`,
because Dedekind's criterion holds at every `p` in the maximal order. By
contrast, in the order `ℤ[√d]` of conductor `2` with `d ≡ 1 (mod 4)` the criterion fails at `2`:
`(2, √d - 1)² ≠ (2)` (`QuadraticAlgebra.span_two_omega_sub_one_sq_eq_span_two_iff`).

## Main results

* `QuadraticAlgebra.map_ringOfIntegersEquiv_symm_span`,
  `map_ringOfIntegersEquivHalf_symm_span`: the ideal `(p, ω - r)` of the integral model
  corresponds to `(p, √d - r)`, respectively `(p, η - r)`, in `𝓞 K`.
* `QuadraticAlgebra.isMaximal_span_natCast_integralSqrt_sub`,
  `absNorm_span_natCast_integralSqrt_sub`,
  `span_natCast_integralSqrt_sub_mul_span_natCast_integralSqrt_add`,
  `isMaximal_span_natCast_iff_of_mod_four_ne_one`: the case `d ≢ 1 (mod 4)`.
* `QuadraticAlgebra.isMaximal_span_natCast_halfGen_sub`, `absNorm_span_natCast_halfGen_sub`,
  `span_natCast_halfGen_sub_mul_span_natCast_halfGen_sub`,
  `isMaximal_span_natCast_iff_of_mod_four_eq_one`: the case `d ≡ 1 (mod 4)`.
* `QuadraticAlgebra.isPrime_and_natCast_mem_iff_of_mod_four_ne_one`,
  `isPrime_and_natCast_mem_iff_of_mod_four_eq_one`: the complete list of primes above `p`.
* `QuadraticAlgebra.span_natCast_integralSqrt_sub_sq_eq_iff`,
  `span_natCast_halfGen_sub_sq_eq_iff`: `(p)` is the square of the prime above `p` exactly when
  `p` divides the discriminant, and the companion criteria for the two factors to coincide.
* `QuadraticAlgebra.span_natCast_integralSqrt_sq_eq_span_natCast`,
  `span_two_integralSqrt_sub_one_sq_eq_span_two`: the explicit ramified primes.

## References

* D. A. Marcus, *Number Fields*, Chapter 3, Theorem 25.
* D. A. Cox, *Primes of the Form x² + ny²*, §5.B.
-/

public section

open NumberField

namespace QuadraticAlgebra

variable {d : ℤ} [Fact (¬ IsSquare d)] {p : ℕ} {r : ℤ}

/-! ### Transport along a coordinate equivalence -/

section Transport

variable {a b : ℤ} (e : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ≃ₐ[ℤ] QuadraticAlgebra ℤ a b)

private theorem map_symm_span_pair (r : ℤ) :
    (Ideal.span {(p : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)}).map
        (e.symm : QuadraticAlgebra ℤ a b →+* 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)), e.symm ω - r} := by
  rw [Ideal.map_span, Set.image_pair, map_natCast, map_sub, map_intCast, RingHom.coe_coe]

private theorem map_symm_span_natCast :
    (Ideal.span {(p : QuadraticAlgebra ℤ a b)}).map
        (e.symm : QuadraticAlgebra ℤ a b →+* 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

private theorem isMaximal_map_symm_iff (I : Ideal (QuadraticAlgebra ℤ a b)) :
    (I.map (e.symm : QuadraticAlgebra ℤ a b →+* 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))).IsMaximal ↔
      I.IsMaximal :=
  Ideal.isMaximal_map_iff_of_bijective _ e.symm.bijective

private theorem map_symm_injective :
    Function.Injective
      (Ideal.map (e.symm : QuadraticAlgebra ℤ a b →+* 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))) :=
  (Ideal.relIsoOfBijective _ e.symm.bijective).symm.injective

/-- The primes of `𝓞 ℚ(√d)` above `p`, read off from those of an integral model. -/
private theorem isPrime_and_natCast_mem_iff_of_equiv [Fact p.Prime]
    {P : Ideal (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} :
    P.IsPrime ∧ (p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ∈ P ↔
      (P = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} ∧
          ∀ r : ℤ, ¬ (p : ℤ) ∣ r ^ 2 - b * r - a) ∨
        ∃ r : ℤ, (p : ℤ) ∣ r ^ 2 - b * r - a ∧
          P = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)), e.symm ω - r} := by
  obtain ⟨Q, rfl⟩ : ∃ Q : Ideal (QuadraticAlgebra ℤ a b),
      P = Q.map (e.symm : QuadraticAlgebra ℤ a b →+* 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) :=
    ⟨_, (Ideal.map_comap_of_surjective _ e.symm.surjective P).symm⟩
  have hmem : (p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ∈
      Q.map (e.symm : QuadraticAlgebra ℤ a b →+* 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ↔
      (p : QuadraticAlgebra ℤ a b) ∈ Q := by
    conv_rhs => rw [← Ideal.comap_map_of_bijective
      (e.symm : QuadraticAlgebra ℤ a b →+* 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) e.symm.bijective
      (I := Q), Ideal.mem_comap, map_natCast]
  simp_rw [Ideal.isPrime_map_iff_of_bijective e.symm e.symm.bijective, hmem,
    isPrime_and_natCast_mem_iff, ← map_symm_span_natCast e, ← map_symm_span_pair e,
    (map_symm_injective e).eq_iff]

end Transport

/-! ### The case `d ≢ 1 (mod 4)` -/

section ModFourNeOne

variable (hsf : Squarefree d) (hd4 : d % 4 ≠ 1)
include hsf hd4

/-- **Ideal transport for `d ≢ 1 (mod 4)`.** The ideal `(p, ω - r)` of `ℤ[√d]` corresponds to
the ideal `(p, √d - r)` of `𝓞 ℚ(√d)`. -/
theorem map_ringOfIntegersEquiv_symm_span (r : ℤ) :
    (Ideal.span {(p : QuadraticAlgebra ℤ d 0), ω - (r : QuadraticAlgebra ℤ d 0)}).map
        ((ringOfIntegersEquiv hsf hd4).symm : QuadraticAlgebra ℤ d 0 →+*
          𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        integralSqrt (omega_sq_eq_algebraMap_int (d := d)) - r} := by
  rw [map_symm_span_pair, ringOfIntegersEquiv_symm_omega]

/-- **The norm of `(p, √d - r)` is `p`.** -/
@[simp]
theorem absNorm_span_natCast_integralSqrt_sub (hr : (p : ℤ) ∣ r ^ 2 - d) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
      integralSqrt (omega_sq_eq_algebraMap_int (d := d)) - r}) = p := by
  rw [← map_ringOfIntegersEquiv_symm_span hsf hd4, Ideal.absNorm_map_of_ringEquiv_eq_natCard]
  exact card_quotient_span_natCast_omega_sub (by simpa using hr)

variable [Fact p.Prime]

/-- **The prime `(p, √d - r)`.** For `d ≢ 1 (mod 4)` and a square root `r` of `d` modulo `p`,
the ideal `(p, √d - r)` of `𝓞 ℚ(√d)` is maximal. -/
theorem isMaximal_span_natCast_integralSqrt_sub (hr : (p : ℤ) ∣ r ^ 2 - d) :
    (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
      integralSqrt (omega_sq_eq_algebraMap_int (d := d)) - r}).IsMaximal := by
  rw [← map_ringOfIntegersEquiv_symm_span hsf hd4, isMaximal_map_symm_iff]
  exact isMaximal_span_natCast_omega_sub_iff.mpr (by simpa using hr)

/-- **The factorization of `p` for `d ≢ 1 (mod 4)`.** For a square root `r` of `d` modulo a prime
`p`, the ideal `p 𝓞 ℚ(√d)` is the product `(p, √d - r) (p, √d + r)` of two maximal ideals of
norm `p`. The two factors coincide exactly when `p ∣ 2r` (`span_natCast_omega_sub_eq_iff`),
which is the ramified case. -/
theorem span_natCast_integralSqrt_sub_mul_span_natCast_integralSqrt_add
    (hr : (p : ℤ) ∣ r ^ 2 - d) :
    Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        integralSqrt (omega_sq_eq_algebraMap_int (d := d)) - r} *
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        integralSqrt (omega_sq_eq_algebraMap_int (d := d)) + r} =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} := by
  have hr' : (p : ℤ) ∣ r ^ 2 - 0 * r - d := by simpa using hr
  have h := (span_natCast_omega_sub_mul_span_natCast_omega_sub_eq_iff hr').mpr <| by
    simpa using TauCeti.Int.not_dvd_two_mul_and_sq_dvd_sq_sub_of_squarefree
      (Nat.prime_iff_prime_int.mp Fact.out).not_isUnit hsf hd4 r
  have h' := congrArg (Ideal.map ((ringOfIntegersEquiv hsf hd4).symm : QuadraticAlgebra ℤ d 0 →+*
    𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))) h
  rw [Ideal.map_mul, map_ringOfIntegersEquiv_symm_span, map_ringOfIntegersEquiv_symm_span,
    map_symm_span_natCast] at h'
  simpa [sub_eq_add_neg] using h'

/-- **Inert primes for `d ≢ 1 (mod 4)`.** The ideal `p 𝓞 ℚ(√d)` is maximal exactly when `d` is
not a square modulo `p`. -/
theorem isMaximal_span_natCast_iff_of_mod_four_ne_one :
    (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}).IsMaximal ↔
      ∀ r : ℤ, ¬ (p : ℤ) ∣ r ^ 2 - d := by
  rw [← map_symm_span_natCast (ringOfIntegersEquiv hsf hd4), isMaximal_map_symm_iff,
    isMaximal_span_natCast_iff]
  simp

/-- **The primes above `p` for `d ≢ 1 (mod 4)`.** A prime ideal `P` of `𝓞 ℚ(√d)` contains `p`
exactly when either `d` is not a square modulo `p` and `P = (p)`, or `P = (p, √d - r)` for a
square root `r` of `d` modulo `p`. -/
theorem isPrime_and_natCast_mem_iff_of_mod_four_ne_one
    {P : Ideal (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} :
    P.IsPrime ∧ (p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ∈ P ↔
      (P = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} ∧
          ∀ r : ℤ, ¬ (p : ℤ) ∣ r ^ 2 - d) ∨
        ∃ r : ℤ, (p : ℤ) ∣ r ^ 2 - d ∧
          P = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
            integralSqrt (omega_sq_eq_algebraMap_int (d := d)) - r} := by
  rw [isPrime_and_natCast_mem_iff_of_equiv (ringOfIntegersEquiv hsf hd4),
    ringOfIntegersEquiv_symm_omega]
  simp

omit [Fact p.Prime] in
/-- **Ramification for `d ≢ 1 (mod 4)`.** For a square root `r` of `d` modulo `p`, the two
ideals `(p, √d - r)` and `(p, √d + r)` coincide exactly when `p` divides the discriminant `4d` of
`ℚ(√d)`. For a prime `p` these are the primes above `p`; the statement holds for every modulus. -/
theorem span_natCast_integralSqrt_sub_eq_span_natCast_integralSqrt_add_iff
    (hr : (p : ℤ) ∣ r ^ 2 - d) :
    Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        integralSqrt (omega_sq_eq_algebraMap_int (d := d)) - r} =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        integralSqrt (omega_sq_eq_algebraMap_int (d := d)) + r} ↔
      (p : ℤ) ∣ NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0) := by
  have hadd : integralSqrt (omega_sq_eq_algebraMap_int (d := d)) + (r : 𝓞 _) =
      integralSqrt (omega_sq_eq_algebraMap_int (d := d)) - ((0 - r : ℤ) : 𝓞 _) := by
    push_cast; ring
  rw [hadd, ← map_ringOfIntegersEquiv_symm_span hsf hd4,
    ← map_ringOfIntegersEquiv_symm_span hsf hd4,
    (map_symm_injective (ringOfIntegersEquiv hsf hd4)).eq_iff,
    eq_comm, span_natCast_omega_sub_eq_iff (by simpa using hr),
    discr_eq_four_mul_of_mod_four_ne_one hsf hd4, zero_sub, sub_neg_eq_add, ← two_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [show 4 * d = (2 * r) * (2 * r) - 4 * (r ^ 2 - d) by ring]
    exact dvd_sub (h.mul_right _) (hr.mul_left 4)
  -- A common divisor of `d` and `r² - d` divides `r`, since `d` is squarefree.
  have hroot {m : ℤ} (hmd : m ∣ d) (hmr : m ∣ r ^ 2 - d) : m ∣ r :=
    (hsf.squarefree_of_dvd hmd).isRadical 2 r ((dvd_sub_left hmd).mp hmr)
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' (p : ℤ)
  · rw [hm] at h hr ⊢
    have hodd : ¬ (2 : ℤ) ∣ m := by
      rintro ⟨k, rfl⟩
      have h4 : (4 : ℤ) ∣ r ^ 2 - d := (Dvd.intro k (by ring)).trans hr
      have hd0 : ¬ (4 : ℤ) ∣ d := fun h ↦ Int.prime_two.not_isUnit (hsf 2 h)
      obtain ⟨t, rfl | rfl⟩ := Int.even_or_odd' r <;> ring_nf at h4 <;> omega
    have hmd : m ∣ d := ((Int.prime_two.coprime_iff_not_dvd.mpr hodd).symm).dvd_of_dvd_mul_left
      (Int.dvd_of_mul_dvd_mul_left two_ne_zero (by convert h using 1; ring))
    exact mul_dvd_mul_left 2 (hroot hmd ((Dvd.intro_left 2 rfl).trans hr))
  · have hcop : IsCoprime (p : ℤ) 4 := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
      exact IsCoprime.pow_right ⟨1, -m, by rw [hm]; ring⟩
    exact (hroot (hcop.dvd_of_dvd_mul_left h) hr).mul_left 2

/-- **Ramified primes for `d ≢ 1 (mod 4)`.** For a square root `r` of `d` modulo `p`, the
factorization `p 𝓞 ℚ(√d) = (p, √d - r) ^ 2` holds exactly when `p` divides the discriminant `4d`
of `ℚ(√d)`. Otherwise `p` splits into the two distinct primes `(p, √d ∓ r)`. -/
theorem span_natCast_integralSqrt_sub_sq_eq_iff (hr : (p : ℤ) ∣ r ^ 2 - d) :
    Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        integralSqrt (omega_sq_eq_algebraMap_int (d := d)) - r} ^ 2 =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} ↔
      (p : ℤ) ∣ NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0) := by
  rw [← span_natCast_integralSqrt_sub_eq_span_natCast_integralSqrt_add_iff hsf hd4 hr, sq,
    ← span_natCast_integralSqrt_sub_mul_span_natCast_integralSqrt_add hsf hd4 hr]
  exact mul_right_inj' (isMaximal_span_natCast_integralSqrt_sub hsf hd4 hr).ne_bot_of_isIntegral_int

end ModFourNeOne

/-- **The ramified prime above `2` for `d ≡ 3 (mod 4)`.** Then `2 𝓞 ℚ(√d) = (2, √d - 1) ^ 2`. -/
theorem span_two_integralSqrt_sub_one_sq_eq_span_two (hd : d % 4 = 3) :
    Ideal.span {(2 : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        integralSqrt (omega_sq_eq_algebraMap_int (d := d)) - 1} ^ 2 = Ideal.span {2} := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, d = 4 * k + 3 := ⟨d / 4, by omega⟩
  set s := integralSqrt (omega_sq_eq_algebraMap_int (d := d))
  have hs : s ^ 2 = 4 * k + 3 := by
    rw [integralSqrt_sq, eq_intCast]
    simpa using congrArg (Int.cast : ℤ → 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) hk
  exact Ideal.span_pair_sq_eq_span_singleton_of_isCoprime (m := 2 * k + 2 - s)
    (by linear_combination hs) ⟨2 * k + 2 - (k + 1) * s, s, by linear_combination -hs⟩

/-! ### The case `d ≡ 1 (mod 4)` -/

section ModFourEqOne

variable (hsf : Squarefree d) (hd4 : d % 4 = 1)
include hsf hd4

/-- **Ideal transport for `d ≡ 1 (mod 4)`.** The ideal `(p, ω - r)` of `ℤ[(1 + √d)/2]`
corresponds to the ideal `(p, η - r)` of `𝓞 ℚ(√d)`, where `η = (1 + √d)/2`. -/
theorem map_ringOfIntegersEquivHalf_symm_span (r : ℤ) :
    (Ideal.span {(p : QuadraticAlgebra ℤ ((d - 1) / 4) 1),
      ω - (r : QuadraticAlgebra ℤ ((d - 1) / 4) 1)}).map
        ((ringOfIntegersEquivHalf hsf hd4).symm : QuadraticAlgebra ℤ ((d - 1) / 4) 1 →+*
          𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        halfGen minpoly_integralSqrt_omega hd4 - r} := by
  rw [map_symm_span_pair, ringOfIntegersEquivHalf_symm_omega]

/-- **The norm of `(p, η - r)` is `p`.** -/
@[simp]
theorem absNorm_span_natCast_halfGen_sub (hr : (p : ℤ) ∣ r ^ 2 - r - (d - 1) / 4) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
      halfGen minpoly_integralSqrt_omega hd4 - r}) = p := by
  rw [← map_ringOfIntegersEquivHalf_symm_span hsf hd4, Ideal.absNorm_map_of_ringEquiv_eq_natCard]
  exact card_quotient_span_natCast_omega_sub (by simpa using hr)

variable [Fact p.Prime]

/-- **The prime `(p, η - r)`.** For `d ≡ 1 (mod 4)` and a root `r` of `X² - X - (d - 1)/4`
modulo `p`, the ideal `(p, η - r)` of `𝓞 ℚ(√d)`, `η = (1 + √d)/2`, is maximal. -/
theorem isMaximal_span_natCast_halfGen_sub (hr : (p : ℤ) ∣ r ^ 2 - r - (d - 1) / 4) :
    (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
      halfGen minpoly_integralSqrt_omega hd4 - r}).IsMaximal := by
  rw [← map_ringOfIntegersEquivHalf_symm_span hsf hd4, isMaximal_map_symm_iff]
  exact isMaximal_span_natCast_omega_sub_iff.mpr (by simpa using hr)

/-- **The conjugate prime `(p, η - (1 - r))`.** For `d ≡ 1 (mod 4)` and a root `r` of
`X² - X - (d - 1)/4` modulo `p`, the ideal `(p, η - (1 - r))` is maximal: `1 - r` is the other
root. -/
theorem isMaximal_span_natCast_halfGen_sub_one_sub (hr : (p : ℤ) ∣ r ^ 2 - r - (d - 1) / 4) :
    (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
      halfGen minpoly_integralSqrt_omega hd4 - (1 - r : ℤ)}).IsMaximal := by
  have hroot : (1 - r) ^ 2 - (1 - r) - (d - 1) / 4 = r ^ 2 - r - (d - 1) / 4 := by ring
  exact isMaximal_span_natCast_halfGen_sub hsf hd4 (hroot ▸ hr)

/-- **The factorization of `p` for `d ≡ 1 (mod 4)`.** For a root `r` of `X² - X - (d - 1)/4`
modulo a prime `p`, the ideal `p 𝓞 ℚ(√d)` is the product `(p, η - r) (p, η - (1 - r))` of two
maximal ideals of norm `p`, where `η = (1 + √d)/2`. The two factors coincide exactly when
`p ∣ 2r - 1` (`span_natCast_omega_sub_eq_iff`), which is the ramified case. -/
theorem span_natCast_halfGen_sub_mul_span_natCast_halfGen_sub
    (hr : (p : ℤ) ∣ r ^ 2 - r - (d - 1) / 4) :
    Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        halfGen minpoly_integralSqrt_omega hd4 - r} *
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        halfGen minpoly_integralSqrt_omega hd4 - (1 - r : ℤ)} =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} := by
  have hr' : (p : ℤ) ∣ r ^ 2 - 1 * r - (d - 1) / 4 := by simpa using hr
  have h := (span_natCast_omega_sub_mul_span_natCast_omega_sub_eq_iff hr').mpr <| by
    simpa using TauCeti.Int.not_dvd_two_mul_sub_one_and_sq_dvd_sq_sub_sub_of_squarefree
      (Nat.prime_iff_prime_int.mp Fact.out).not_isUnit hsf hd4 r
  have h' := congrArg (Ideal.map ((ringOfIntegersEquivHalf hsf hd4).symm :
    QuadraticAlgebra ℤ ((d - 1) / 4) 1 →+* 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))) h
  rwa [Ideal.map_mul, map_ringOfIntegersEquivHalf_symm_span,
    map_ringOfIntegersEquivHalf_symm_span, map_symm_span_natCast] at h'

/-- **Inert primes for `d ≡ 1 (mod 4)`.** The ideal `p 𝓞 ℚ(√d)` is maximal exactly when
`X² - X - (d - 1)/4` has no root modulo `p`. -/
theorem isMaximal_span_natCast_iff_of_mod_four_eq_one :
    (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}).IsMaximal ↔
      ∀ r : ℤ, ¬ (p : ℤ) ∣ r ^ 2 - r - (d - 1) / 4 := by
  rw [← map_symm_span_natCast (ringOfIntegersEquivHalf hsf hd4), isMaximal_map_symm_iff,
    isMaximal_span_natCast_iff]
  simp

/-- **The primes above `p` for `d ≡ 1 (mod 4)`.** A prime ideal `P` of `𝓞 ℚ(√d)` contains `p`
exactly when either `X² - X - (d - 1)/4` has no root modulo `p` and `P = (p)`, or
`P = (p, η - r)` for a root `r` of it modulo `p`, where `η = (1 + √d)/2`. -/
theorem isPrime_and_natCast_mem_iff_of_mod_four_eq_one
    {P : Ideal (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} :
    P.IsPrime ∧ (p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ∈ P ↔
      (P = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} ∧
          ∀ r : ℤ, ¬ (p : ℤ) ∣ r ^ 2 - r - (d - 1) / 4) ∨
        ∃ r : ℤ, (p : ℤ) ∣ r ^ 2 - r - (d - 1) / 4 ∧
          P = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
            halfGen minpoly_integralSqrt_omega hd4 - r} := by
  rw [isPrime_and_natCast_mem_iff_of_equiv (ringOfIntegersEquivHalf hsf hd4),
    ringOfIntegersEquivHalf_symm_omega]
  simp

omit [Fact p.Prime] in
/-- **Ramification for `d ≡ 1 (mod 4)`.** For a root `r` of `X² - X - (d - 1)/4` modulo `p`, the
two ideals `(p, η - r)` and `(p, η - (1 - r))` coincide exactly when `p` divides the discriminant
`d` of `ℚ(√d)`, where `η = (1 + √d)/2`. For a prime `p` these are the primes above `p`; the
statement holds for every modulus. -/
theorem span_natCast_halfGen_sub_eq_span_natCast_halfGen_sub_iff
    (hr : (p : ℤ) ∣ r ^ 2 - r - (d - 1) / 4) :
    Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        halfGen minpoly_integralSqrt_omega hd4 - r} =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        halfGen minpoly_integralSqrt_omega hd4 - (1 - r : ℤ)} ↔
      (p : ℤ) ∣ NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0) := by
  rw [← map_ringOfIntegersEquivHalf_symm_span hsf hd4,
    ← map_ringOfIntegersEquivHalf_symm_span hsf hd4,
    (map_symm_injective (ringOfIntegersEquivHalf hsf hd4)).eq_iff,
    eq_comm, span_natCast_omega_sub_eq_iff (by simpa using hr),
    discr_eq_of_mod_four_eq_one hsf hd4]
  -- The difference of the two roots squares to the discriminant `d` modulo `p`.
  have hsq : (r - (1 - r)) ^ 2 = 4 * (r ^ 2 - r - (d - 1) / 4) + d := by
    have h4 : 4 * ((d - 1) / 4) = d - 1 := by omega
    linear_combination h4
  have hiff : (p : ℤ) ∣ (r - (1 - r)) ^ 2 ↔ (p : ℤ) ∣ d := by
    rw [hsq, dvd_add_right (hr.mul_left 4)]
  exact ⟨fun h ↦ hiff.mp (dvd_pow h two_ne_zero),
    fun h ↦ (hsf.squarefree_of_dvd h).isRadical 2 _ (hiff.mpr h)⟩

/-- **Ramified primes for `d ≡ 1 (mod 4)`.** For a root `r` of `X² - X - (d - 1)/4` modulo `p`,
the factorization `p 𝓞 ℚ(√d) = (p, η - r) ^ 2` holds exactly when `p` divides the discriminant
`d` of `ℚ(√d)`, where `η = (1 + √d)/2`. Otherwise `p` splits into the two distinct primes
`(p, η - r)` and `(p, η - (1 - r))`. -/
theorem span_natCast_halfGen_sub_sq_eq_iff (hr : (p : ℤ) ∣ r ^ 2 - r - (d - 1) / 4) :
    Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        halfGen minpoly_integralSqrt_omega hd4 - r} ^ 2 =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} ↔
      (p : ℤ) ∣ NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0) := by
  rw [← span_natCast_halfGen_sub_eq_span_natCast_halfGen_sub_iff hsf hd4 hr, sq,
    ← span_natCast_halfGen_sub_mul_span_natCast_halfGen_sub hsf hd4 hr]
  exact mul_right_inj' (isMaximal_span_natCast_halfGen_sub hsf hd4 hr).ne_bot_of_isIntegral_int

end ModFourEqOne

/-! ### The ramified primes dividing `d` -/

/-- **The ramified prime above a prime divisor of `d`.** For a prime `p ∣ d` with `p ^ 2 ∤ d`
(in particular for squarefree `d`), `p 𝓞 ℚ(√d) = (p, √d) ^ 2`, whatever the residue of `d`
modulo `4`. -/
theorem span_natCast_integralSqrt_sq_eq_span_natCast [Fact p.Prime] (hp2 : ¬ (p : ℤ) ^ 2 ∣ d)
    (hp : (p : ℤ) ∣ d) :
    Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        integralSqrt (omega_sq_eq_algebraMap_int (d := d))} ^ 2 =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  obtain ⟨m, hm⟩ := hp
  -- `p ∤ m`, since `p ^ 2 ∤ d`.
  have hpm : IsCoprime (p : ℤ) m := hp'.coprime_iff_not_dvd.mpr fun ⟨k, hk⟩ =>
    hp2 ⟨k, by rw [hm, hk]; ring⟩
  refine Ideal.span_pair_sq_eq_span_singleton_of_isCoprime (m := (m : 𝓞 _)) ?_
    (by simpa using hpm.intCast (R := 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)))
  rw [integralSqrt_sq]
  exact (congrArg (algebraMap ℤ _) hm).trans (by simp)

end QuadraticAlgebra
