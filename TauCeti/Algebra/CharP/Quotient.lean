/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Quotient
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.Group.Coprime
import TauCeti.RingTheory.Ideal.Span.Basic

/-!
# Ring homomorphisms from characteristic `p` into a quotient ring

If some ring of characteristic `p` maps to `R ⧸ I`, then `p` vanishes in `R ⧸ I`, that is,
`(p : R) ∈ I` (`Ideal.natCast_mem_of_ringHom_charP`). Mathlib's
`Ideal.natCast_mem_of_charP_quotient` is the case of the identity of `R ⧸ I`; unlike it, the
statement here does not need `R ⧸ I` to have characteristic exactly `p`, so it also covers
`I = ⊤`. If `R ⧸ I` has characteristic exactly `p`, then every generator of `I` divides `p`
(`Ideal.dvd_natCast_of_charP_quotient_span_singleton`), and `p` is not a unit of `R` unless `p = 1`
(`Ideal.not_isUnit_natCast_of_charP_quotient`).

If `R ⧸ (a)` has prime characteristic `p`, so has `S ⧸ (φ a)` for every ring homomorphism
`φ : R → S` such that `φ a` is not a unit (`RingHom.charP_quotient_span_singleton`).

We also record `Ideal.ringChar_quotient_dvd_iff` (`ringChar (R ⧸ I) ∣ m ↔ (m : R) ∈ I`) and
`Ideal.eq_zero_of_pow_smul_eq_zero_of_ringChar_smul_eq_zero` for cancelling coprime torsion
in an additive monoid.
-/

public section

/-- If a ring of characteristic `p` maps to `R ⧸ I`, then `p ∈ I`. -/
theorem Ideal.natCast_mem_of_ringHom_charP (p : ℕ) {S R : Type*} [NonAssocSemiring S] [CharP S p]
    [Ring R] {I : Ideal R} [I.IsTwoSided] (f : S →+* R ⧸ I) : (p : R) ∈ I :=
  Ideal.Quotient.eq_zero_iff_mem.mp <| by
    rw [map_natCast, ← map_natCast f, CharP.cast_eq_zero, map_zero]

/-- If `R ⧸ (a)` has characteristic `p`, then `a` divides `p`. -/
theorem Ideal.dvd_natCast_of_charP_quotient_span_singleton {R : Type*} [CommRing R] {a : R}
    (p : ℕ) [CharP (R ⧸ Ideal.span {a}) p] : a ∣ (p : R) :=
  Ideal.mem_span_singleton.1 (Ideal.natCast_mem_of_charP_quotient p _)

/-- If `R ⧸ I` has characteristic `p ≠ 1`, then `p` is not a unit of `R`. -/
theorem Ideal.not_isUnit_natCast_of_charP_quotient {R : Type*} [Ring R] (I : Ideal R)
    [I.IsTwoSided] {p : ℕ} [CharP (R ⧸ I) p] (hp : p ≠ 1) : ¬IsUnit (p : R) := fun h ↦ by
  have : Nontrivial (R ⧸ I) := CharP.nontrivial_of_char_ne_one hp
  simpa using h.map (Ideal.Quotient.mk I)

/-- If `R ⧸ (a)` has prime characteristic `p` and `φ : R → S` is a ring homomorphism such that
`φ a` is not a unit, then `S ⧸ (φ a)` has characteristic `p`. -/
theorem RingHom.charP_quotient_span_singleton {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {a : R} (p : ℕ) [Fact p.Prime] [CharP (R ⧸ Ideal.span {a}) p] (h : ¬IsUnit (φ a)) :
    CharP (S ⧸ Ideal.span {φ a}) p :=
  have : Nontrivial (S ⧸ Ideal.span {φ a}) :=
    Ideal.Quotient.nontrivial_iff.2 (Ideal.span_singleton_eq_top.not.2 h)
  TauCeti.charP_of_ringHom_of_prime (Ideal.quotientMap (Ideal.span {φ a}) φ
    (Ideal.span_singleton_le_comap_span_singleton φ a)) p

/-- The characteristic of `R ⧸ I` divides `m` if and only if `(m : R) ∈ I`. -/
theorem Ideal.ringChar_quotient_dvd_iff {R : Type*} [Ring R] {I : Ideal R} [I.IsTwoSided]
    (m : ℕ) : ringChar (R ⧸ I) ∣ m ↔ (m : R) ∈ I := by
  rw [← ringChar.spec (R ⧸ I) m, ← map_natCast (Ideal.Quotient.mk I),
    Ideal.Quotient.eq_zero_iff_mem]

/-- In an additive monoid, if `k ^ r • x = 0` for `k` outside a prime ideal `P` with finite
quotient `R ⧸ P`, and `ringChar (R ⧸ P) • x = 0`, then `x = 0`. -/
theorem Ideal.eq_zero_of_pow_smul_eq_zero_of_ringChar_smul_eq_zero {R : Type*} [CommRing R]
    {P : Ideal R} [P.IsPrime] [Finite (R ⧸ P)] {M : Type*} [AddMonoid M] {k r : ℕ}
    (hk : (k : R) ∉ P) {x : M} (hx : k ^ r • x = 0) (hpx : ringChar (R ⧸ P) • x = 0) :
    x = 0 := by
  have hp : (ringChar (R ⧸ P)).Prime := CharP.prime_ringChar (R ⧸ P)
  have hcop : Nat.Coprime (k ^ r) (ringChar (R ⧸ P)) :=
    (hp.coprime_iff_not_dvd.mpr ((Ideal.ringChar_quotient_dvd_iff k).not.mpr hk)).symm.pow_left r
  exact TauCeti.eq_of_nsmul_eq_of_nsmul_eq_zero hcop (by simpa using hx) hpx (by simp)
