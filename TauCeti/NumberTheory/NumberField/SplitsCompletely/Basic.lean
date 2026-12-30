/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Ideal.Int
public import TauCeti.NumberTheory.RamificationInertia.Galois
public import TauCeti.NumberTheory.RamificationInertia.Splitting
import TauCeti.NumberTheory.NumberField.Ideal.DegreeOne
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Ramification.Completion
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.Ideal.PrimesOver.Transport

/-!
# Complete splitting in number fields

For a finite Galois number field `K / ℚ`, a rational prime `p` splits completely — meaning
there are exactly `[K : ℚ]` primes of `𝓞 K` above `p` — if and only if `p` is unramified with
residue degree one, i.e. both the ramification index `e` and the inertia degree `f` (which are
common to all primes above `p`, the extension being Galois) equal `1`.

One direction needs no Galois hypothesis at all: a full complement of primes already forces
`e = f = 1` at each of them, directly from the fundamental identity, and hence identifies each
residue field with the prime field.

The relative criteria apply to a finite Galois extension `L / K` and a base ring over which
`Gal(L/K)` acts as a Galois group on `𝓞 L`. They include the rings of integers `𝓞 K` and,
when `K = ℚ`, the rational integers. This is the count form of the fundamental identity
`(#primes) · e · f = [L : K]`: the number of primes is maximal exactly when `e = f = 1`.
Equivalently, the decomposition group of a prime above the base ideal is trivial. These
criteria connect complete splitting with the residue conditions used in prime-splitting laws.

Complete splitting at any ideal of `ℤ` is preserved by ℚ-algebra equivalences, including
the equivalence between a number field and its image under an embedding.

## Main results

* `AlgEquiv.ncard_primesOver_eq_finrank_iff`: complete splitting is invariant under a
  ℚ-algebra equivalence.
* `Ideal.mk_algebraMap_pow_eq_of_ncard_primesOver_eq_finrank`: if a rational prime splits
  completely, Frobenius fixes the images of base integers in every residue ring above it.
* `NumberField.ncard_primesOver_eq_finrank_iff_of_isGalois`: the relative criterion over an
  arbitrary Dedekind base.
* `NumberField.ncard_primesOver_eq_finrank_iff`: the rational-prime specialization.
* `NumberField.ncard_primesOver_under_eq_finrank`: below a prime with `e = f = 1`, the prime splits
  completely in every Galois subextension.
* `Ideal.isUnramifiedAt_of_ncard_primesOver_eq_finrank`: complete splitting implies
  unramifiedness in any extension of number fields.
* `Ideal.bijective_algebraMap_int_quotient_of_ncard_primesOver_eq_finrank`:
  complete splitting makes each residue field the prime field.
* `Ideal.zmodEquivQuotientOfNcardPrimesOverEqFinrank`: the corresponding ring equivalence
  from `ZMod p`.
* `Ideal.ramificationIdx_eq_one_of_ncard_primesOver_int_eq_finrank`: the ramification index
  in the rational-base case, stated using the absolute degree of the number field.
* `Ideal.absNorm_eq_of_ncard_primesOver_eq_finrank`: a prime above a completely split
  rational prime has that prime as its absolute norm.
* `IsDedekindDomain.HeightOneSpectrum.valued_natCast_eq_exp_neg_one_of_ncard_primesOver_eq_finrank`:
  a completely split rational prime is a uniformizer in each completion above it.
* `TauCeti.exists_isPrime_and_absNorm_eq_of_ncard_primesOver_eq_finrank`: existence of such
  a prime ideal.
* `NumberField.ncard_primesOver_eq_finrank_iff_stabilizer_eq_bot`: the relative
  orbit–stabilizer form of the splitting criterion.
* `IsArithFrobAt.eq_one_of_ncard_primesOver_eq_finrank`: above a completely split ideal of `ℤ`
  in a Galois field, the Frobenius is trivial.
* `Ideal.smul_eq_smul_iff_of_ncard_primesOver_eq_finrank`: above a completely split ideal of
  `ℤ` in a Galois field, distinct automorphisms send a prime to distinct primes.
* `TauCeti.ne_zero_of_ncard_primesOver_eq_finrank`: an ideal of `ℤ` splitting completely in a
  field other than `ℚ` is nonzero.
* `NumberField.ncard_primesOver_ringOfIntegers_rat`: every rational prime splits completely in
  `ℚ`.

## Provenance

Two of Mathlib's fundamental identities are used, according to whether a Galois hypothesis is
available. The splitting criterion itself rests on the Galois identity
(`Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn`). The consequences drawn without
a Galois hypothesis — that complete splitting forces `e = f = 1`, and hence that the residue field
at `Q` is the prime field — rest instead on the general identity for finite flat extensions of
domains (`Ideal.sum_ramification_inertia_eq_finrank`), applied through
the general theorem in `TauCeti.NumberTheory.RamificationInertia.Splitting`.
The decomposition-group criterion uses the description of the primes above an ideal as one
orbit (`Algebra.IsInvariant.orbit_eq_primesOver`) and orbit–stabilizer
(`MulAction.index_stabilizer`), through `TauCeti.NumberTheory.RamificationInertia.Galois`.
-/

public section

open NumberField Ideal Module MulAction
open scoped Pointwise

namespace NumberField

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L]

omit [NumberField K] [NumberField L] in
/-- In a Galois extension of number fields, the number of primes over a prime ideal of a
Dedekind base equals the relative degree iff the common ramification index and inertia degree
are both `1`. -/
theorem ncard_primesOver_eq_finrank_iff_of_isGalois {A : Type*} [CommRing A]
    [IsDedekindDomain A] [Algebra A (𝓞 L)] [Module.Finite A (𝓞 L)]
    [IsTorsionFree A (𝓞 L)] [IsGaloisGroup Gal(L/K) A (𝓞 L)] (P : Ideal A) [P.IsPrime] :
    (primesOver P (𝓞 L)).ncard = finrank K L ↔
      P.ramificationIdxIn (𝓞 L) = 1 ∧ P.inertiaDegIn (𝓞 L) = 1 := by
  rw [← IsGaloisGroup.card_eq_finrank Gal(L/K) K L]
  exact Ideal.ncard_primesOver_eq_natCard_iff_of_isGaloisGroup Gal(L/K) P

/-- In a Galois number field, a rational prime `p` splits completely (there are `[K : ℚ]` primes
of `𝓞 K` above `p`) iff its ramification index and inertia degree are both `1`. -/
theorem ncard_primesOver_eq_finrank_iff (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (p : ℕ) [Fact p.Prime] : (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard = finrank ℚ K ↔
      (span {(p : ℤ)}).ramificationIdxIn (𝓞 K) = 1 ∧ (span {(p : ℤ)}).inertiaDegIn (𝓞 K) = 1 :=
  ncard_primesOver_eq_finrank_iff_of_isGalois ℚ K (span {(p : ℤ)})

omit [NumberField K] in
/-- In a Galois extension of number fields, a base ideal `P` has `[L : K]` primes above it
iff the decomposition group of a prime `Q` above it is trivial. The base ring may be `𝓞 K`
or, when `K = ℚ`, the rational integers. -/
theorem ncard_primesOver_eq_finrank_iff_stabilizer_eq_bot {A : Type*} [CommRing A]
    [Algebra A (𝓞 L)] [IsGaloisGroup Gal(L/K) A (𝓞 L)] (P : Ideal A)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver P] :
    (primesOver P (𝓞 L)).ncard = finrank K L ↔ stabilizer Gal(L/K) Q = ⊥ := by
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := NumberField.of_tower ℚ L K
  rw [← IsGaloisGroup.card_eq_finrank Gal(L/K) K L,
    ncard_primesOver_eq_natCard_iff_stabilizer_eq_bot _ _ Q]

omit [NumberField K] in
/-- **A prime of degree one and unramified splits completely in every Galois subextension.** Let
`L/K` be a Galois extension of number fields and `B` a torsion-free `𝓞 L`-algebra, for instance the
integers of an extension of `L`. If a prime `Q` of `B` has ramification index and inertia degree one
over the base ring `A`, which may be `𝓞 K` or, when `K = ℚ`, the rational integers, then there are
`[L : K]` primes of `𝓞 L` above `Q.under A`. -/
theorem ncard_primesOver_under_eq_finrank {A B : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [Algebra A (𝓞 L)] [Module.Finite A (𝓞 L)] [IsTorsionFree A (𝓞 L)]
    [IsGaloisGroup Gal(L/K) A (𝓞 L)] [Algebra A B] [Algebra (𝓞 L) B] [IsTorsionFree (𝓞 L) B]
    [IsScalarTower A (𝓞 L) B] (Q : Ideal B)
    (he : Q.ramificationIdx A = 1) (hf : Q.inertiaDeg A = 1) :
    (primesOver (Q.under A) (𝓞 L)).ncard = finrank K L := by
  -- By convention `e = 0` when `Q` is not prime.
  have : Q.IsPrime := by
    by_contra h
    exact zero_ne_one ((Q.ramificationIdx_of_not_isPrime A h).symm.trans he)
  -- `e` and `f` are multiplicative, so both are one at `Q.under (𝓞 L)`.
  rw [ramificationIdx_tower (Q.under (𝓞 L)) Q] at he
  rw [inertiaDeg_tower (Q.under (𝓞 L)) Q] at hf
  rw [ncard_primesOver_eq_finrank_iff_stabilizer_eq_bot K L _ (Q.under (𝓞 L)),
    ← Subgroup.card_eq_one, card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := A),
    Nat.eq_one_of_mul_eq_one_right he, Nat.eq_one_of_mul_eq_one_right hf]

/-- Every rational prime splits completely in `ℚ`: there is exactly one prime of `𝓞 ℚ` above
it. -/
theorem ncard_primesOver_ringOfIntegers_rat (p : ℕ) [Fact p.Prime] :
    ((span {(p : ℤ)}).primesOver (𝓞 ℚ)).ncard = 1 := by
  obtain ⟨Q, hQ⟩ : ((span {(p : ℤ)}).primesOver (𝓞 ℚ)).Nonempty :=
    Set.nonempty_coe_sort.mp inferInstance
  have := hQ.1
  have := hQ.2
  rw [← finrank_self ℚ]
  exact (ncard_primesOver_eq_finrank_iff_stabilizer_eq_bot ℚ ℚ _ Q).mpr (Subsingleton.elim _ _)

end NumberField

namespace Ideal

/-- **A full complement of primes forces unramifiedness.** If `𝓞 L` has `[L : K]` primes above a
prime ideal `𝔭` of `𝓞 K`, then every prime `Q` of `𝓞 L` above `𝔭` is unramified over `𝓞 K`.
No Galois hypothesis is needed. -/
theorem isUnramifiedAt_of_ncard_primesOver_eq_finrank {K L : Type*} [Field K]
    [Field L] [NumberField L] [Algebra K L] (𝔭 : Ideal (𝓞 K))
    (hsplit : (primesOver 𝔭 (𝓞 L)).ncard = finrank K L) (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Q.LiesOver 𝔭] : Algebra.IsUnramifiedAt (𝓞 K) Q := by
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := NumberField.of_tower ℚ L K
  have := Ideal.isPrime_of_liesOver Q 𝔭
  -- The fundamental identity `∑ e f = [L : K]` leaves no room for `e > 1` once the primes above
  -- `𝔭` already number the rank; that count is taken over the rings, so the degree of the field
  -- extension has to be transported down to `𝓞 L` over `𝓞 K` first.
  rw [← Ideal.ramificationIdx_eq_one_iff]
  exact (ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank 𝔭 Q
    (by rwa [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L] at hsplit)).1

/-- **Complete splitting makes the residue field at `Q` the prime field.** If `p` splits
completely then `algebraMap (ℤ ⧸ (p)) (𝓞 K ⧸ Q)` is bijective. No Galois hypothesis is needed. -/
theorem bijective_algebraMap_int_quotient_of_ncard_primesOver_eq_finrank {K : Type*} [Field K]
    [NumberField K]
    {p : ℕ} [Fact p.Prime] (Q : Ideal (𝓞 K)) [Q.IsPrime]
    [Q.LiesOver (span {(p : ℤ)})]
    (hsplit : (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard = finrank ℚ K) :
    Function.Bijective (algebraMap (ℤ ⧸ span {(p : ℤ)}) (𝓞 K ⧸ Q)) :=
  bijective_algebraMap_quotient_of_ncard_primesOver_eq_finrank (span {(p : ℤ)}) Q
    (by rwa [NumberField.RingOfIntegers.rank])

/-- For a completely split prime, integer reduction identifies `ZMod p` with the quotient at
any prime above `(p)`. For `p = 0`, the count assumption forces degree one. -/
noncomputable def zmodEquivQuotientOfNcardPrimesOverEqFinrank {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})]
    (hsplit : (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard = finrank ℚ K) :
    ZMod p ≃+* (𝓞 K ⧸ Q) := by
  by_cases hp : p = 0
  · subst p
    have hprimes : (span {((0 : ℕ) : ℤ)}).primesOver (𝓞 K) = {⊥} := by
      simpa only [Nat.cast_zero, span_singleton_zero] using Ideal.primesOver_bot ℤ (𝓞 K)
    have hmem : Q ∈ (span {((0 : ℕ) : ℤ)}).primesOver (𝓞 K) := ⟨inferInstance, inferInstance⟩
    rw [hprimes] at hmem
    have hQ := Set.mem_singleton_iff.mp hmem
    have hK : finrank ℚ K = 1 := by simpa only [hprimes, Set.ncard_singleton] using hsplit.symm
    -- `ZMod 0` is defined to be `ℤ`, so here integer reduction is the degree-one equivalence.
    exact (RingOfIntegers.intRingEquivOfFinrankEqOne hK).trans
      ((RingEquiv.quotientBot _).symm.trans (Ideal.quotEquivOfEq hQ.symm))
  · have hP := Ideal.isPrime_of_liesOver Q (span {(p : ℤ)})
    have : Fact p.Prime := ⟨Nat.prime_iff_prime_int.mpr
      ((Ideal.span_singleton_prime (Int.ofNat_ne_zero.mpr hp)).mp hP)⟩
    exact (Int.quotientSpanNatEquivZMod p).symm.trans
      (RingEquiv.ofBijective _ (bijective_algebraMap_int_quotient_of_ncard_primesOver_eq_finrank
        Q hsplit))

/-- At a prime splitting completely in `K`, Frobenius on any residue ring upstairs fixes
the images of the integers of `K`. -/
theorem mk_algebraMap_pow_eq_of_ncard_primesOver_eq_finrank {K M : Type*} [Field K]
    [NumberField K] [Field M] [Algebra K M] {p : ℕ} [Fact p.Prime] (P : Ideal (𝓞 M))
    [P.IsPrime] [P.LiesOver (span {(p : ℤ)})]
    (hK : ((span {(p : ℤ)}).primesOver (𝓞 K)).ncard = finrank ℚ K) (t : 𝓞 K) :
    Ideal.Quotient.mk P (algebraMap (𝓞 K) (𝓞 M) t) ^ p =
      Ideal.Quotient.mk P (algebraMap (𝓞 K) (𝓞 M) t) := by
  let Q := P.under (𝓞 K)
  let e := Q.zmodEquivQuotientOfNcardPrimesOverEqFinrank hK
  obtain ⟨a, ha⟩ := e.surjective (Ideal.Quotient.mk Q t)
  have hf : Ideal.Quotient.mk Q t ^ p = Ideal.Quotient.mk Q t := by
    rw [← ha, ← map_pow, ZMod.pow_card]
  simpa only [map_pow, quotientMap_mk] using
    congrArg (quotientMap P (algebraMap (𝓞 K) (𝓞 M)) (I := Q) le_rfl) hf

/-- A full complement of primes above an ideal of `ℤ` forces ramification index one
at every prime above it. -/
theorem ramificationIdx_eq_one_of_ncard_primesOver_int_eq_finrank {K : Type*} [Field K]
    [NumberField K] (Q : Ideal (𝓞 K)) (P : Ideal ℤ) [Q.IsPrime] [Q.LiesOver P]
    (hsplit : (primesOver P (𝓞 K)).ncard = finrank ℚ K) : Q.ramificationIdx ℤ = 1 :=
  (ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank P Q
    (by rwa [NumberField.RingOfIntegers.rank])).1

/-- **The absolute norm of a prime above a completely split rational prime is that prime.** If
`p` splits completely in `K` then the inertia degree at each prime `𝔭` above `p` is `1`, so the
residue field at `𝔭` is `ℤ/p` and `N(𝔭) = p`. No Galois hypothesis is needed. -/
theorem absNorm_eq_of_ncard_primesOver_eq_finrank {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] [𝔭.LiesOver (span {(p : ℤ)})]
    (hsplit : (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard = finrank ℚ K) :
    absNorm 𝔭 = p := by
  have hinertia : 𝔭.inertiaDeg ℤ = 1 :=
    (ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
      (span {(p : ℤ)}) 𝔭 (by rwa [NumberField.RingOfIntegers.rank])).2
  rw [← Ideal.pow_inertiaDeg p 𝔭, hinertia, pow_one]

end Ideal

section Galois

variable {E : Type*} [Field E] [NumberField E] [IsGalois ℚ E]

/-- An arithmetic Frobenius at an ideal (not necessarily prime) above an ideal of `ℤ` that
splits completely in a Galois number field is the identity. -/
theorem IsArithFrobAt.eq_one_of_ncard_primesOver_eq_finrank {p : Ideal ℤ} (Q : Ideal (𝓞 E))
    [Q.LiesOver p] (hsplit : (p.primesOver (𝓞 E)).ncard = finrank ℚ E)
    {σ : Gal(E/ℚ)} (hσ : IsArithFrobAt ℤ σ Q) : σ = 1 := by
  -- `p` is prime, being the contraction of a prime above it; pass to a prime `M ⊇ Q` over `p`.
  obtain ⟨P, hP, hPp⟩ := Set.nonempty_of_ncard_ne_zero (hsplit ▸ finrank_pos.ne')
  have := hP
  have := P.isPrime_of_liesOver p
  obtain ⟨M, hQM, hM, hMp⟩ := exists_ideal_over_prime_of_isIntegral p Q (Q.over_def p).ge
  have : M.LiesOver p := ⟨hMp.symm⟩
  simpa [(ncard_primesOver_eq_finrank_iff_stabilizer_eq_bot ℚ E p M).1 hsplit] using
    IsArithFrobAt.mem_stabilizer (G := Gal(E/ℚ))
      (fun x ↦ by simpa [hMp, ← Q.over_def p] using hQM (hσ x) : IsArithFrobAt ℤ σ M)

-- Cancel the translates before simp rewrites either action.
/-- Above an ideal of `ℤ` that splits completely in a Galois number field, distinct
automorphisms move a prime to distinct primes. -/
@[simp↓]
theorem Ideal.smul_eq_smul_iff_of_ncard_primesOver_eq_finrank (p : Ideal ℤ)
    (Q : p.primesOver (𝓞 E)) (hsplit : (p.primesOver (𝓞 E)).ncard = finrank ℚ E)
    {g h : Gal(E/ℚ)} : g • Q = h • Q ↔ g = h := by
  simpa [TauCeti.smul_primesOver_galRestrict_eq] using (p.galEquivPrimesOver Q
    (hsplit.trans (IsGaloisGroup.card_eq_finrank Gal(E/ℚ) ℚ E).symm)).injective.eq_iff
      (a := g) (b := h)

end Galois

namespace IsDedekindDomain.HeightOneSpectrum

/-- A completely split rational prime is a uniformizer in each completion above it. -/
theorem valued_natCast_eq_exp_neg_one_of_ncard_primesOver_eq_finrank {K : Type*} [Field K]
    [NumberField K] {p : ℕ} (w : HeightOneSpectrum (𝓞 K))
    [w.asIdeal.LiesOver (span {(p : ℤ)})]
    (hsplit : (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard = finrank ℚ K) :
    Valued.v (p : w.adicCompletion K) = WithZero.exp (-1) := by
  have he := (ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
    (span {(p : ℤ)}) w.asIdeal (by rwa [NumberField.RingOfIntegers.rank])).1
  have := w.isMaximal
  have hp : p.Prime := w.asIdeal.prime_of_isMaximal_of_liesOver
  simpa only [he, Nat.cast_one] using
    w.valued_natCast_eq_exp_neg_ramificationIdx (K := K) (Nat.cast_ne_zero.mpr hp.ne_zero)

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti

/-- If `p` splits completely in a number field `K`, some prime ideal of `𝓞 K` above `(p)`
has absolute norm `p`. -/
theorem exists_isPrime_and_absNorm_eq_of_ncard_primesOver_eq_finrank
    {K : Type*} [Field K] [NumberField K] {p : ℕ}
    (hsplit : (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard = finrank ℚ K) :
    ∃ I : Ideal (𝓞 K), I.IsPrime ∧ I.LiesOver (span {(p : ℤ)}) ∧ absNorm I = p := by
  obtain ⟨I, hI, hover⟩ := Set.nonempty_of_ncard_ne_zero (hsplit.trans_ne finrank_pos.ne')
  have := hI
  have := hover
  exact ⟨I, hI, hover, absNorm_eq_of_ncard_primesOver_eq_finrank I hsplit⟩

/-- An ideal `(r)` of `ℤ` that splits completely in a number field other than `ℚ` is nonzero. -/
theorem ne_zero_of_ncard_primesOver_eq_finrank {K : Type*} [Field K] [NumberField K] {r : ℤ}
    (hK : 1 < finrank ℚ K) (hsplit : ((span {r}).primesOver (𝓞 K)).ncard = finrank ℚ K) :
    r ≠ 0 := by
  rintro rfl
  simp only [span_singleton_zero, Ideal.primesOver_bot ℤ (𝓞 K), Set.ncard_singleton] at hsplit
  omega

end TauCeti

/-- The complete splitting condition for an ideal of `ℤ` is invariant under a ℚ-algebra
equivalence of number fields. -/
theorem AlgEquiv.ncard_primesOver_eq_finrank_iff {L M : Type*} [Field L] [Field M]
    [CharZero L] [CharZero M] (e : L ≃ₐ[ℚ] M) (q : Ideal ℤ) :
    (q.primesOver (𝓞 M)).ncard = finrank ℚ M ↔
      (q.primesOver (𝓞 L)).ncard = finrank ℚ L := by
  rw [q.ncard_primesOver_congr (RingOfIntegers.mapRingEquiv e.toRingEquiv).toIntAlgEquiv,
    ← e.toLinearEquiv.finrank_eq]
