/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# Reduction of integer polynomials modulo `n`

An integer polynomial reduces to zero in `(ZMod n)[X]` exactly when `n` divides every one of its
coefficients, that is, when the constant `n` divides it in `ℤ[X]`. Consequently two integer
polynomials with the same reduction modulo `n` differ by `n` times an integer polynomial, and if
the reduction of `Φ` divides the reduction of `G` then `G = Φ Q + n D` for integer polynomials
`Q` and `D`. Conversely, for a prime `p`, if `Φ` reduces to an irreducible polynomial and `Φ(x)`
and `G(x)` lie in a proper ideal containing `p`, then the reduction of `Φ` divides the reduction
of `G`. Finally, the polynomial of degree `< m` assembled from the canonical lifts `(b i).val` of
residues `b i` modulo `n` reduces back to the polynomial with coefficients `b`.

Reductions also determine bounded integer polynomials: if every coefficient of `P` and of `Q` has
absolute value at most `B` and `P` and `Q` have the same reduction modulo some `n > 2 B`, then
`P = Q`. By the Chinese remainder theorem, equal reductions modulo pairwise coprime moduli are
equal reductions modulo their product, so the reductions modulo distinct primes whose product
exceeds `2 B` determine such a polynomial. This is how an integer polynomial with a known
coefficient bound, such as a Hilbert class polynomial, is reconstructed from its reductions
modulo several primes.

## Main results

* `Polynomial.map_intCastRingHom_zmod_eq_zero_iff`: `G.map (Int.castRingHom (ZMod n)) = 0`
  exactly when `(n : ℤ[X]) ∣ G`.
* `Polynomial.exists_C_mul_eq_sub_of_map_zmod_eq`: polynomials with the same reduction modulo
  `n` differ by `C n * D`.
* `Polynomial.exists_eq_mul_add_C_mul_of_map_zmod_dvd`: if `Φ mod n` divides `G mod n`, then
  `G = Φ * Q + C n * D`.
* `Polynomial.map_zmod_dvd_map_of_aeval_mem`: if `Φ mod p` is irreducible and `Φ(x)`, `G(x)` lie
  in a proper ideal containing the prime `p`, then `Φ mod p` divides `G mod p`.
* `Polynomial.map_degreeLTEquiv_symm_zmod_val`: reducing modulo `n` the integer polynomial of
  degree `< m` with coefficients the canonical lifts `(b i).val` gives the polynomial with
  coefficients `b`.
* `Polynomial.eq_of_map_zmod_eq_of_abs_coeff_le`: integer polynomials with coefficients bounded
  by `B` and the same reduction modulo `n > 2 B` are equal.
* `Polynomial.map_zmod_prod_eq_map_zmod_prod_iff`: for pairwise coprime moduli, equal reductions
  modulo the product are equal reductions modulo each factor.
* `Polynomial.eq_of_forall_map_zmod_eq_of_abs_coeff_le`,
  `Polynomial.eq_of_forall_map_zmod_prime_eq_of_abs_coeff_le`: integer polynomials with
  coefficients bounded by `B` and the same reductions modulo pairwise coprime moduli, or modulo a
  finite set of primes, whose product exceeds `2 B` are equal.

## References

* A. V. Sutherland, *Computing Hilbert class polynomials with the Chinese Remainder Theorem*,
  Math. Comp. 80 (2011), §§5–6.
-/

public section

namespace Polynomial

variable {n : ℕ}

/-- An integer polynomial reduces to zero modulo `n` exactly when `n` divides it, that is, when
`n` divides each of its coefficients. -/
@[simp]
theorem map_intCastRingHom_zmod_eq_zero_iff (G : ℤ[X]) :
    G.map (Int.castRingHom (ZMod n)) = 0 ↔ (n : ℤ[X]) ∣ G := by
  rw [← C_eq_natCast, C_dvd_iff_dvd_coeff, AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
  simp only [coeff_map, coeff_zero, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Two integer polynomials with the same reduction modulo `n` differ by `n` times an integer
polynomial. -/
theorem exists_C_mul_eq_sub_of_map_zmod_eq {G G' : ℤ[X]}
    (h : G.map (Int.castRingHom (ZMod n)) = G'.map (Int.castRingHom (ZMod n))) :
    ∃ D : ℤ[X], C (n : ℤ) * D = G - G' := by
  obtain ⟨D, hD⟩ := (map_intCastRingHom_zmod_eq_zero_iff (n := n) (G - G')).mp (by
    rw [Polynomial.map_sub, h, sub_self])
  exact ⟨D, by rw [C_eq_natCast, hD]⟩

/-- If the reduction of `Φ` modulo `n` divides the reduction of `G`, then `G = Φ Q + n D` for
integer polynomials `Q` and `D`. -/
theorem exists_eq_mul_add_C_mul_of_map_zmod_dvd {Φ G : ℤ[X]}
    (h : Φ.map (Int.castRingHom (ZMod n)) ∣ G.map (Int.castRingHom (ZMod n))) :
    ∃ Q D : ℤ[X], G = Φ * Q + C (n : ℤ) * D := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨Q, rfl⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod n)) ZMod.intCast_surjective q
  obtain ⟨D, hD⟩ := exists_C_mul_eq_sub_of_map_zmod_eq (n := n) (G := G) (G' := Φ * Q) (by
    rw [Polynomial.map_mul, hq])
  exact ⟨Q, D, eq_add_of_sub_eq' hD.symm⟩

/-- Let `p` be a prime, let `x` be an element of a ring `A`, and let `P` be a proper (left)
ideal of `A` containing `p`. If `Φ` reduces modulo `p` to an irreducible polynomial and both
`Φ(x)` and `G(x)` lie in `P`, then the reduction of `Φ` divides the reduction of `G`. -/
theorem map_zmod_dvd_map_of_aeval_mem {A : Type*} [Ring A] {p : ℕ} [Fact p.Prime] (x : A)
    {P : Ideal A} (hP : P ≠ ⊤) (hp : (p : A) ∈ P) {Φ G : ℤ[X]}
    (hirr : Irreducible (Φ.map (Int.castRingHom (ZMod p))))
    (hΦ : aeval x Φ ∈ P) (hG : aeval x G ∈ P) :
    Φ.map (Int.castRingHom (ZMod p)) ∣ G.map (Int.castRingHom (ZMod p)) := by
  by_contra hndvd
  obtain ⟨a, b, hab⟩ := hirr.coprime_iff_not_dvd.mpr hndvd
  obtain ⟨A₁, rfl⟩ := map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective a
  obtain ⟨B, rfl⟩ := map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective b
  obtain ⟨D, hD⟩ := exists_C_mul_eq_sub_of_map_zmod_eq (n := p) (G := A₁ * Φ + B * G) (G' := 1)
    (by simp [hab])
  refine hP (P.eq_top_iff_one.2 ?_)
  rw [← map_one (aeval (R := ℤ) x), ← sub_sub_cancel (A₁ * Φ + B * G) 1, ← hD]
  simp only [map_sub, map_add, map_mul, map_natCast]
  refine P.sub_mem (P.add_mem (P.mul_mem_left _ hΦ) (P.mul_mem_left _ hG)) ?_
  rw [Nat.cast_comm]
  exact P.mul_mem_left _ hp

/-- Reducing modulo `n` the integer polynomial of degree `< m` whose coefficients are the canonical
lifts `(b i).val` of residues `b i` gives the polynomial with coefficients `b`. -/
theorem map_degreeLTEquiv_symm_zmod_val [NeZero n] {m : ℕ} (b : Fin m → ZMod n) :
    ((degreeLTEquiv ℤ m).symm (fun i ↦ ((b i).val : ℤ)) : ℤ[X]).map
        (Int.castRingHom (ZMod n)) = ((degreeLTEquiv (ZMod n) m).symm b : (ZMod n)[X]) := by
  rw [map_degreeLTEquiv_symm, show Int.castRingHom (ZMod n) ∘ (fun i ↦ ((b i).val : ℤ)) = b from
    _root_.funext fun i => by simp]

/-- **Bounded integer polynomials with equal reductions.** If every coefficient of the integer
polynomials `P` and `Q` has absolute value at most `B` and `P` and `Q` have the same reduction
modulo `n` with `2 B < n`, then `P = Q`.

The bound is sharp: the constants `-B` and `B` have the same reduction modulo `2 B`. -/
theorem eq_of_map_zmod_eq_of_abs_coeff_le {P Q : ℤ[X]} {B : ℤ}
    (h : P.map (Int.castRingHom (ZMod n)) = Q.map (Int.castRingHom (ZMod n)))
    (hP : ∀ k, |P.coeff k| ≤ B) (hQ : ∀ k, |Q.coeff k| ≤ B) (hn : 2 * B < n) :
    P = Q := by
  ext k
  have hdvd : (n : ℤ) ∣ Q.coeff k - P.coeff k := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simpa using congrArg (fun p : (ZMod n)[X] ↦ p.coeff k) h
  have := Int.eq_zero_of_abs_lt_dvd hdvd ((abs_sub _ _).trans_lt (by linarith [hP k, hQ k]))
  omega

/-- **Chinese remainder theorem for reductions of integer polynomials.** For pairwise coprime
moduli `m i`, two integer polynomials have the same reduction modulo `∏ i ∈ s, m i` exactly when
they have the same reduction modulo each `m i`. -/
theorem map_zmod_prod_eq_map_zmod_prod_iff {ι : Type*} {s : Finset ι} {m : ι → ℕ}
    (hm : (s : Set ι).Pairwise (Function.onFun Nat.Coprime m)) {P Q : ℤ[X]} :
    P.map (Int.castRingHom (ZMod (∏ i ∈ s, m i))) =
        Q.map (Int.castRingHom (ZMod (∏ i ∈ s, m i))) ↔
      ∀ i ∈ s, P.map (Int.castRingHom (ZMod (m i))) = Q.map (Int.castRingHom (ZMod (m i))) := by
  have key (n : ℕ) : P.map (Int.castRingHom (ZMod n)) = Q.map (Int.castRingHom (ZMod n)) ↔
      (n : ℤ[X]) ∣ P - Q := by
    rw [← sub_eq_zero, ← Polynomial.map_sub, map_intCastRingHom_zmod_eq_zero_iff]
  simp only [key]
  refine ⟨fun h i hi ↦ (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem m hi)).trans h, fun h ↦ ?_⟩
  push_cast
  exact Finset.prod_dvd_of_coprime (fun i hi j hj hij ↦
    (Nat.isCoprime_iff_coprime.mpr (hm hi hj hij)).map (Int.castRingHom ℤ[X])) h

/-- **Bounded reconstruction from several reductions.** If every coefficient of the integer
polynomials `P` and `Q` has absolute value at most `B`, and `P` and `Q` have the same reduction
modulo each of the pairwise coprime moduli `m i`, `i ∈ s`, with `2 B < ∏ i ∈ s, m i`, then
`P = Q`. -/
theorem eq_of_forall_map_zmod_eq_of_abs_coeff_le {ι : Type*} {s : Finset ι} {m : ι → ℕ}
    (hm : (s : Set ι).Pairwise (Function.onFun Nat.Coprime m)) {P Q : ℤ[X]} {B : ℤ}
    (h : ∀ i ∈ s, P.map (Int.castRingHom (ZMod (m i))) = Q.map (Int.castRingHom (ZMod (m i))))
    (hP : ∀ k, |P.coeff k| ≤ B) (hQ : ∀ k, |Q.coeff k| ≤ B) (hB : 2 * B < ∏ i ∈ s, m i) :
    P = Q :=
  eq_of_map_zmod_eq_of_abs_coeff_le ((map_zmod_prod_eq_map_zmod_prod_iff hm).2 h) hP hQ
    (by exact_mod_cast hB)

/-- **Bounded reconstruction from reductions modulo distinct primes.** If every coefficient of the
integer polynomials `P` and `Q` has absolute value at most `B`, and `P` and `Q` have the same
reduction modulo each prime of a finite set `S` of primes with `2 B < ∏ p ∈ S, p`, then `P = Q`.

The primes form a set, so each counts once: equal reductions modulo `5` say nothing modulo
`25`. -/
theorem eq_of_forall_map_zmod_prime_eq_of_abs_coeff_le {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) {P Q : ℤ[X]} {B : ℤ}
    (h : ∀ p ∈ S, P.map (Int.castRingHom (ZMod p)) = Q.map (Int.castRingHom (ZMod p)))
    (hP : ∀ k, |P.coeff k| ≤ B) (hQ : ∀ k, |Q.coeff k| ≤ B) (hB : 2 * B < ∏ p ∈ S, p) :
    P = Q :=
  eq_of_forall_map_zmod_eq_of_abs_coeff_le (m := id)
    (fun p hp q hq hpq ↦ (Nat.coprime_primes (hS p hp) (hS q hq)).2 hpq) h hP hQ hB

end Polynomial
