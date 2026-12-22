/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Algebra.Group.Coprime

/-!
# Ring homomorphisms from characteristic `p` into a quotient ring

If some ring of characteristic `p` maps to `R ⧸ I`, then `p` vanishes in `R ⧸ I`, that is,
`(p : R) ∈ I` (`Ideal.natCast_mem_of_ringHom_charP`). Mathlib's
`Ideal.natCast_mem_of_charP_quotient` is the case of the identity of `R ⧸ I`; unlike it, the
statement here does not need `R ⧸ I` to have characteristic exactly `p`, so it also covers
`I = ⊤`.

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
