/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.Algebra.Squarefree
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.RamificationInertia.Bijective
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.Padics.HeightOneSpectrum

/-!
# Local invariants over `ℤ` and over `𝓞 ℚ`

The ring of integers of `ℚ` is `ℤ` (`Rat.ringOfIntegersEquiv`), but the two are different
types, and the local invariants of an ideal `P` of an `𝓞 ℚ`-algebra `S`, such as the ring of
integers of a number field, can be taken relative to either base ring: the residue degree
`P.inertiaDeg ℤ` or `P.inertiaDeg (𝓞 ℚ)`, the ramification index `P.ramificationIdx ℤ` or
`P.ramificationIdx (𝓞 ℚ)`, and the arithmetic Frobenius condition `IsArithFrobAt ℤ σ P` or
`IsArithFrobAt (𝓞 ℚ) σ P`; likewise the different of a number field. Statements about number
fields over `ℚ` as a base *field* naturally produce the `𝓞 ℚ` versions, while statements about
rational primes produce the `ℤ` versions. This file proves that they agree; the comparison lemmas
are `simp` lemmas oriented towards the `ℤ` forms. It then states the Frobenius order and
prime-count formulas of Galois number fields over `ℤ`, and records the absolute norms of the
ideals of `𝓞 ℚ`, the valuations of the rational primes, and the valuations of squarefree integers
at its primes.

## Main results

* `TauCeti.differentIdeal_ringOfIntegers_rat_eq_int`: the differents over `𝓞 ℚ`
  and over `ℤ` agree.
* `Ideal.under_ringOfIntegers_rat_eq_map`: the ideal of `𝓞 ℚ` below `P` is the image of the ideal
  of `ℤ` below `P`.
* `Ideal.inertiaDeg_ringOfIntegers_rat_eq_int`: the residue degrees over `𝓞 ℚ` and over `ℤ`
  agree.
* `Ideal.ramificationIdx_ringOfIntegers_rat_eq_int`: the ramification indices over `𝓞 ℚ` and over
  `ℤ` agree.
* `Ideal.isArithFrobAt_ringOfIntegers_rat_iff`: the Frobenius conditions over `𝓞 ℚ` and over `ℤ`
  agree.
* `Ideal.isUnramifiedAt_ringOfIntegers_rat_iff`: a prime is unramified over `𝓞 ℚ` exactly when
  it is unramified over `ℤ`.
* `Ideal.inertiaDeg_eq_orderOf` and
  `Ideal.ncard_primesOver_mul_inertiaDeg_eq_finrank_of_isUnramifiedAt`:
  the unramified Frobenius order and prime-count formulas over `ℤ`.
* `Ideal.inertiaDeg_dvd_orderOf` and `Ideal.inertiaDeg_eq_one_iff_mem_inertia`: at a possibly
  ramified prime, the residue degree over `ℤ` divides the order of a Frobenius, and is `1`
  exactly when that Frobenius lies in the inertia subgroup.
* `Ideal.primesOver_under_ringOfIntegers_rat_eq`: for an ideal `Q` lying over an ideal `p` of
  `ℤ`, the primes above `Q ∩ 𝓞 ℚ` are the primes above `p`.
* `Rat.HeightOneSpectrum.absNorm_asIdeal`: the absolute norm of a height-one prime of `𝓞 ℚ` is
  the rational prime it corresponds to, so it is prime
  (`Rat.HeightOneSpectrum.prime_absNorm_asIdeal`); `Rat.HeightOneSpectrum.exists_absNorm_eq` and
  `Rat.HeightOneSpectrum.absNorm_asIdeal_injective` show every rational prime arises uniquely.
* `Rat.HeightOneSpectrum.multiplicity_asIdeal_eq_padicValNat_absNorm`: the multiplicity of a
  height-one prime of `𝓞 ℚ` in an ideal is the `p`-adic valuation of the ideal's absolute norm.
* `Rat.HeightOneSpectrum.jacobiSym_absNorm_asIdeal_ne_zero`: the Jacobi symbol of an integer at
  the rational prime of a height-one prime of `𝓞 ℚ` not containing it is nonzero.
* `TauCeti.tsum_heightOneSpectrum_rat_eq_tsum_primes`: an unconditional series over the
  height-one primes of `𝓞 ℚ` depending only on the absolute norm equals the corresponding series
  over `Nat.Primes`.
* `Rat.HeightOneSpectrum.liesOver_span_absNorm` and
  `Rat.HeightOneSpectrum.liesOver_of_liesOver_span_absNorm`: an ideal lies over a height-one prime
  `v` of `𝓞 ℚ` exactly when it lies over the rational prime of `v` in `ℤ`.
* `Rat.HeightOneSpectrum.ramificationIdx_eq_one_of_absNorm_notMem_ramifiedPrimes`: a prime of a
  number field above a height-one prime of `𝓞 ℚ` whose rational prime is unramified has
  ramification index `1` over `𝓞 ℚ`.
* `Rat.HeightOneSpectrum.valuation_natGenerator` and
  `Rat.HeightOneSpectrum.valuation_natGenerator_of_ne`: the rational prime of a height-one prime
  `v` of `𝓞 ℚ` has valuation `exp (-1)` at `v` and `1` at every other height-one prime.
* `Rat.HeightOneSpectrum.intValuation_intCast_le_exp_neg_iff`: the valuation of an integer at a
  height-one prime of `𝓞 ℚ` is at most `exp (-k)` iff the `k`-th power of its prime divides it.
* `Rat.HeightOneSpectrum.exp_neg_one_le_valuation_intCast`: a squarefree integer has valuation at
  least `exp (-1)` at every height-one prime of `𝓞 ℚ`.
* `IsDedekindDomain.HeightOneSpectrum.intValuation_natCast_eq_exp_neg_ramificationIdx`: at a
  prime of a number field above the rational prime `p`, the valuation of `p` is `exp (-e)`, with
  `e` the ramification index over `ℤ`.
* `IsDedekindDomain.HeightOneSpectrum.intValuation_natCast_of_isUnramifiedAt`: at an unramified
  prime above `p`, the valuation of `p` is `exp (-1)`.
* `Rat.RingOfIntegers.ideal_span_absNorm_eq_self`: every ideal of `𝓞 ℚ` is generated by its
  absolute norm.
* `Rat.RingOfIntegers.absNorm_injective`: the absolute norm is injective on the ideals of `𝓞 ℚ`.
* `Rat.RingOfIntegers.isPrincipalIdealRing`: `𝓞 ℚ` is a principal ideal ring, transported from
  `ℤ` along `Rat.ringOfIntegersEquiv`.
-/

public section

open scoped NumberField

namespace TauCeti

/-- The different of a number field over `𝓞 ℚ` agrees with its different over `ℤ`. -/
@[simp]
theorem differentIdeal_ringOfIntegers_rat_eq_int {K : Type*} [Field K] [NumberField K] :
    differentIdeal (𝓞 ℚ) (𝓞 K) = differentIdeal ℤ (𝓞 K) := by
  apply IsFractionRing.coeSubmodule_injective (𝓞 K) K
  rw [coeSubmodule_differentIdeal (𝓞 ℚ) ℚ, coeSubmodule_differentIdeal ℤ ℚ]
  congr 1
  ext x
  simp only [Submodule.mem_traceDual, RingHom.mem_range]
  apply forall₂_congr
  intro a _
  exact Rat.ringOfIntegersEquiv.toEquiv.exists_congr' fun n ↦
    Iff.of_eq (congrArg (· = _) (Rat.ringOfIntegersEquiv_symm_apply_coe n))

end TauCeti

/-- The structure map `ℤ → 𝓞 ℚ` is the inverse of `Rat.ringOfIntegersEquiv`. -/
theorem Rat.algebraMap_int_ringOfIntegers_eq :
    algebraMap ℤ (𝓞 ℚ) = (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ) :=
  Subsingleton.elim _ _

/-- The structure map `ℤ → 𝓞 ℚ` is bijective. -/
theorem Rat.algebraMap_int_ringOfIntegers_bijective : Function.Bijective (algebraMap ℤ (𝓞 ℚ)) :=
  Rat.algebraMap_int_ringOfIntegers_eq ▸ Rat.ringOfIntegersEquiv.symm.bijective

/-- `𝓞 ℚ` is formally unramified over `ℤ`, since the structure map is surjective. -/
instance Rat.formallyUnramified_int_ringOfIntegers : Algebra.FormallyUnramified ℤ (𝓞 ℚ) :=
  .of_surjective (Algebra.ofId ℤ (𝓞 ℚ)) Rat.algebraMap_int_ringOfIntegers_bijective.surjective

namespace Ideal

section Ring

variable {S : Type*} [Ring S] [Algebra (𝓞 ℚ) S]

/-- The ideal of `𝓞 ℚ` below an ideal `P` is the image of the ideal of `ℤ` below `P`. -/
-- Not a `simp` lemma: it would rewrite the left-hand sides of `absNorm_under_ringOfIntegers_rat`
-- and `card_quot_under_ringOfIntegers_rat` out of simp normal form (`simpNF`).
theorem under_ringOfIntegers_rat_eq_map (P : Ideal S) :
    P.under (𝓞 ℚ) = (P.under ℤ).map (algebraMap ℤ (𝓞 ℚ)) := by
  rw [← under_under (A := ℤ) (B := 𝓞 ℚ) P]
  exact (map_comap_of_surjective _ Rat.algebraMap_int_ringOfIntegers_bijective.surjective _).symm

/-- The absolute norm of the ideal of `𝓞 ℚ` below `P` is that of the ideal of `ℤ` below `P`. -/
@[simp]
theorem absNorm_under_ringOfIntegers_rat (P : Ideal S) :
    absNorm (P.under (𝓞 ℚ)) = absNorm (P.under ℤ) := by
  rw [under_ringOfIntegers_rat_eq_map, Rat.algebraMap_int_ringOfIntegers_eq]
  exact absNorm_map_of_ringEquiv Rat.ringOfIntegersEquiv.symm _

/-- The residue rings of `𝓞 ℚ` and of `ℤ` below `P` have the same number of elements. -/
@[simp]
theorem card_quot_under_ringOfIntegers_rat (P : Ideal S) :
    Nat.card (𝓞 ℚ ⧸ P.under (𝓞 ℚ)) = Nat.card (ℤ ⧸ P.under ℤ) := by
  rw [← Submodule.cardQuot_apply, ← Submodule.cardQuot_apply, ← absNorm_apply, ← absNorm_apply,
    absNorm_under_ringOfIntegers_rat]

/-- The primes of `S` above `Q ∩ 𝓞 ℚ` are the primes above `p`, when `Q` lies over the ideal `p`
of `ℤ`. -/
-- Not a `simp` lemma: `p` occurs only in the `LiesOver` instance and on the right-hand side, so
-- the `simpNF` linter reports that `simp` could never infer it.
theorem primesOver_under_ringOfIntegers_rat_eq {T : Type*} [Ring T] [Algebra (𝓞 ℚ) T]
    {p : Ideal ℤ} (Q : Ideal T) [Q.LiesOver p] :
    (Q.under (𝓞 ℚ)).primesOver S = p.primesOver S := by
  ext 𝔮
  simp only [Ideal.primesOver, Set.mem_ofPred_eq, liesOver_iff]
  rw [← (comap_injective_of_surjective _
    Rat.algebraMap_int_ringOfIntegers_bijective.surjective).eq_iff]
  simp only [← under_def, under_under, ← Q.over_def p]

end Ring

section CommRing

variable {S : Type*} [CommRing S] [Algebra (𝓞 ℚ) S]

/-- **Frobenius elements over `𝓞 ℚ` and over `ℤ` are the same.** An element `σ` is an arithmetic
Frobenius at `Q` relative to the base ring `𝓞 ℚ` exactly when it is one relative to `ℤ`. -/
@[simp]
theorem isArithFrobAt_ringOfIntegers_rat_iff {G : Type*} [Monoid G] [MulSemiringAction G S]
    [SMulCommClass G (𝓞 ℚ) S] (σ : G) (Q : Ideal S) :
    IsArithFrobAt (𝓞 ℚ) σ Q ↔ IsArithFrobAt ℤ σ Q := by
  simp only [IsArithFrobAt, AlgHom.IsArithFrobAt, MulSemiringAction.toAlgHom_apply,
    card_quot_under_ringOfIntegers_rat]

/-- **The residue degree over `ℤ` is the residue degree over `𝓞 ℚ`.** -/
@[simp]
theorem inertiaDeg_ringOfIntegers_rat_eq_int (P : Ideal S) :
    P.inertiaDeg (𝓞 ℚ) = P.inertiaDeg ℤ :=
  inertiaDeg_eq_of_bijective Rat.algebraMap_int_ringOfIntegers_bijective P

/-- **The ramification index over `ℤ` is the ramification index over `𝓞 ℚ`.** -/
@[simp]
theorem ramificationIdx_ringOfIntegers_rat_eq_int (P : Ideal S) :
    P.ramificationIdx (𝓞 ℚ) = P.ramificationIdx ℤ :=
  ramificationIdx_eq_of_surjective Rat.algebraMap_int_ringOfIntegers_bijective.surjective P

/-- **Unramifiedness over `𝓞 ℚ` is unramifiedness over `ℤ`.** A prime `P` is unramified over
`𝓞 ℚ` exactly when it is unramified over `ℤ`, since `ℤ → 𝓞 ℚ` is surjective, hence formally
unramified. -/
@[simp]
theorem isUnramifiedAt_ringOfIntegers_rat_iff (P : Ideal S) [P.IsPrime] :
    Algebra.IsUnramifiedAt (𝓞 ℚ) P ↔ Algebra.IsUnramifiedAt ℤ P :=
  ⟨fun _ ↦ Algebra.FormallyUnramified.comp ℤ (𝓞 ℚ) _,
    fun _ ↦ Algebra.FormallyUnramified.of_restrictScalars ℤ (𝓞 ℚ) _⟩

end CommRing

end Ideal

namespace Rat.HeightOneSpectrum

open IsDedekindDomain

/-- The absolute norm of a height-one prime of `𝓞 ℚ` is the rational prime generating its image
in `ℤ`. -/
@[simp]
theorem absNorm_asIdeal (v : HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm v.asIdeal = natGenerator v := by
  rw [← Ideal.absNorm_map_of_ringEquiv (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)),
    ← span_natGenerator, Ideal.absNorm_span_singleton]
  simp

/-- The absolute norm of a height-one prime of `𝓞 ℚ` is a prime number. -/
theorem prime_absNorm_asIdeal (v : HeightOneSpectrum (𝓞 ℚ)) :
    (Ideal.absNorm v.asIdeal).Prime := by
  simpa [absNorm_asIdeal] using prime_natGenerator v

/-- A natural number belongs to a rational prime ideal exactly when its norm divides it. -/
@[simp]
theorem natCast_mem_iff_absNorm_asIdeal_dvd (v : HeightOneSpectrum (𝓞 ℚ)) {n : ℕ} :
    (n : 𝓞 ℚ) ∈ v.asIdeal ↔ Ideal.absNorm v.asIdeal ∣ n := by
  rw [absNorm_asIdeal, natGenerator_dvd_iff, ← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)),
    ← RingHom.coe_coe, ← Ideal.mem_comap, Ideal.comap_map_of_bijective
      (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ) : 𝓞 ℚ →+* ℤ)
      (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).bijective]

/-- A rational prime ideal whose norm `ℓ` does not divide `n` does not contain `n`. -/
theorem natCast_notMem_asIdeal_of_absNorm_eq (n : ℕ) {v : HeightOneSpectrum (𝓞 ℚ)} {ℓ : ℕ}
    (hv : Ideal.absNorm v.asIdeal = ℓ) (h : ¬ ℓ ∣ n) : (n : 𝓞 ℚ) ∉ v.asIdeal := fun hm ↦
  h (hv ▸ (natCast_mem_iff_absNorm_asIdeal_dvd v).mp hm)

/-- An ideal `Q` of an `𝓞 ℚ`-algebra lying over a rational prime ideal `v` whose norm does not
divide `n` does not contain `n`. -/
theorem natCast_notMem_of_under_eq {S : Type*} [CommRing S] [Algebra (𝓞 ℚ) S]
    {v : HeightOneSpectrum (𝓞 ℚ)} {Q : Ideal S} (hQv : Q.under (𝓞 ℚ) = v.asIdeal) {n : ℕ}
    (hv : ¬Ideal.absNorm v.asIdeal ∣ n) : (n : S) ∉ Q := fun hn ↦
  hv <| (natCast_mem_iff_absNorm_asIdeal_dvd v).mp <| by
    rwa [← hQv, Ideal.mem_under, map_natCast]

/-- An integer belongs to a rational prime ideal exactly when its norm divides it.

Not `@[simp]`: simp normalizes the left-hand side with the general
`IsDedekindDomain.HeightOneSpectrum.intCast_mem_asIdeal_iff`, stated with `rationalPrimeBelow`;
this is its form over `𝓞 ℚ` with the absolute norm, matching
`natCast_mem_iff_absNorm_asIdeal_dvd`. -/
theorem intCast_mem_iff_absNorm_asIdeal_dvd (v : HeightOneSpectrum (𝓞 ℚ)) {n : ℤ} :
    (n : 𝓞 ℚ) ∈ v.asIdeal ↔ (Ideal.absNorm v.asIdeal : ℤ) ∣ n := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simp [Int.natCast_dvd_natCast]

/-- At a height-one prime `v` of `𝓞 ℚ` not containing the integer `a`, the Jacobi symbol `(a/p)`
of `a` at the rational prime `p` of `v` is nonzero. -/
theorem jacobiSym_absNorm_asIdeal_ne_zero (v : HeightOneSpectrum (𝓞 ℚ)) {a : ℤ}
    (ha : (a : 𝓞 ℚ) ∉ v.asIdeal) : jacobiSym a (Ideal.absNorm v.asIdeal) ≠ 0 := by
  refine jacobiSym.ne_zero ?_
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
  refine Nat.Coprime.symm ((prime_absNorm_asIdeal v).coprime_iff_not_dvd.2 fun hdvd ↦ ha ?_)
  exact (intCast_mem_iff_absNorm_asIdeal_dvd v).2 (Int.natCast_dvd.2 hdvd)

/-- An ideal lying over a height-one prime `v` of `𝓞 ℚ` also lies over the ideal of `ℤ`
generated by the rational prime of `v`. -/
theorem liesOver_span_absNorm (v : HeightOneSpectrum (𝓞 ℚ)) {S : Type*} [CommRing S]
    [Algebra (𝓞 ℚ) S] (Q : Ideal S) [Q.LiesOver v.asIdeal] :
    Q.LiesOver (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}) := by
  have hpQ : ((Ideal.absNorm v.asIdeal : ℕ) : S) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q v.asIdeal _).mp
      ((natCast_mem_iff_absNorm_asIdeal_dvd v).mpr dvd_rfl)
  have : Fact (Ideal.absNorm v.asIdeal).Prime := ⟨prime_absNorm_asIdeal v⟩
  have hne : Ideal.under ℤ Q ≠ ⊤ := by
    rw [← Ideal.under_under (A := ℤ) (B := 𝓞 ℚ) Q, ← Q.over_def v.asIdeal]
    exact Ideal.comap_ne_top _ v.isPrime.ne_top
  rw [Ideal.liesOver_iff]
  refine Ideal.IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime _) hne ?_
  simpa [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap] using hpQ

/-- Every rational prime is the absolute norm of a height-one prime of `𝓞 ℚ`. -/
theorem exists_absNorm_eq {p : ℕ} (hp : p.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), Ideal.absNorm v.asIdeal = p :=
  let ⟨v, hv⟩ := (primesEquiv (R := 𝓞 ℚ)).surjective ⟨p, hp⟩
  ⟨v, (absNorm_asIdeal v).trans (congrArg Subtype.val hv)⟩

end Rat.HeightOneSpectrum

namespace Rat.RingOfIntegers

/-- `𝓞 ℚ` is a principal ideal ring, transported from `ℤ` along `Rat.ringOfIntegersEquiv`. -/
instance isPrincipalIdealRing : IsPrincipalIdealRing (𝓞 ℚ) :=
  IsPrincipalIdealRing.of_surjective Rat.ringOfIntegersEquiv.symm.toRingHom
    Rat.ringOfIntegersEquiv.symm.surjective

/-- Every ideal of `𝓞 ℚ` is generated by its absolute norm, the `𝓞 ℚ` form of
`Int.ideal_span_absNorm_eq_self`. -/
@[simp]
theorem ideal_span_absNorm_eq_self (J : Ideal (𝓞 ℚ)) :
    Ideal.span {(Ideal.absNorm J : 𝓞 ℚ)} = J := by
  have h := Int.ideal_span_absNorm_eq_self (J.map Rat.ringOfIntegersEquiv)
  rw [Ideal.absNorm_map_of_ringEquiv] at h
  have h' := congrArg (Ideal.comap (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)) h
  rwa [← Ideal.map_symm, Ideal.map_span, Set.image_singleton, map_natCast,
    Ideal.comap_map_of_bijective (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)
      Rat.ringOfIntegersEquiv.bijective] at h'

/-- The absolute norm is injective on the ideals of `𝓞 ℚ`: there is at most one ideal of each
absolute norm. -/
theorem absNorm_injective : Function.Injective (Ideal.absNorm : Ideal (𝓞 ℚ) → ℕ) :=
  fun I J h ↦ by
    rw [← ideal_span_absNorm_eq_self I, ← ideal_span_absNorm_eq_self J, h]

end Rat.RingOfIntegers

namespace Rat.HeightOneSpectrum

open IsDedekindDomain

/-- An ideal lying over the ideal of `ℤ` generated by the rational prime of a height-one prime
`v` of `𝓞 ℚ` lies over `v`; the converse of `liesOver_span_absNorm`. -/
theorem liesOver_of_liesOver_span_absNorm (v : HeightOneSpectrum (𝓞 ℚ)) {S : Type*} [Ring S]
    [Algebra (𝓞 ℚ) S] (Q : Ideal S)
    [Q.LiesOver (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)})] : Q.LiesOver v.asIdeal := by
  rw [Ideal.liesOver_iff, Ideal.under_ringOfIntegers_rat_eq_map,
    ← Q.over_def (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}), Ideal.map_span,
    Set.image_singleton, map_natCast, absNorm_asIdeal, asIdeal_eq_span_natGenerator]

/-- The primes over a height-one prime of `𝓞 ℚ` are precisely the primes over its
absolute norm in `ℤ`. -/
theorem primesOver_eq_primesOver_span_absNorm (v : HeightOneSpectrum (𝓞 ℚ))
    (S : Type*) [CommRing S] [Algebra (𝓞 ℚ) S] :
    v.asIdeal.primesOver S = (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}).primesOver S := by
  ext Q
  exact and_congr_right fun _ ↦
    ⟨fun _ ↦ liesOver_span_absNorm v Q, fun _ ↦ liesOver_of_liesOver_span_absNorm v Q⟩

/-- Distinct height-one primes of `𝓞 ℚ` have distinct absolute norms. -/
theorem absNorm_asIdeal_injective :
    Function.Injective fun v : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm v.asIdeal :=
  Rat.RingOfIntegers.absNorm_injective.comp HeightOneSpectrum.asIdeal_injective

/-- The multiplicity of a height-one prime `v` of `𝓞 ℚ` in an ideal `J` is the `p`-adic valuation
of the absolute norm of `J`, where `p` is the rational prime of `v`. -/
theorem multiplicity_asIdeal_eq_padicValNat_absNorm (v : HeightOneSpectrum (𝓞 ℚ))
    (J : Ideal (𝓞 ℚ)) :
    multiplicity v.asIdeal J = padicValNat (Ideal.absNorm v.asIdeal) (Ideal.absNorm J) := by
  rw [Nat.padicValNat_def]
  refine multiplicity_eq_of_emultiplicity_eq (emultiplicity_eq_emultiplicity_iff.2 fun k ↦ ?_)
  -- Both ideals are generated by their absolute norms, so divisibility of ideals is divisibility
  -- of natural numbers, read in `𝓞 ℚ ≃+* ℤ`.
  conv_lhs => rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self J,
    ← Rat.RingOfIntegers.ideal_span_absNorm_eq_self v.asIdeal]
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_dvd_span_singleton_iff_dvd, ← Nat.cast_pow,
    ← map_dvd_iff Rat.ringOfIntegersEquiv, map_natCast, map_natCast, Int.natCast_dvd_natCast]

/-- The rational prime of a height-one prime `v` of `𝓞 ℚ` is a uniformizer at `v`: its
valuation there is `exp (-1)`. -/
@[simp]
theorem valuation_natGenerator (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ (natGenerator v) = WithZero.exp (-1) := by
  rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ), v.valuation_of_algebraMap]
  refine v.intValuation_singleton ?_ (asIdeal_eq_span_natGenerator v)
  exact_mod_cast (prime_natGenerator v).ne_zero

/-- The rational prime of a height-one prime `v` of `𝓞 ℚ` has valuation `1` at every other
height-one prime of `𝓞 ℚ`. -/
theorem valuation_natGenerator_of_ne {v w : HeightOneSpectrum (𝓞 ℚ)} (hw : w ≠ v) :
    w.valuation ℚ (natGenerator v) = 1 := by
  rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ), w.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff, natCast_mem_iff_absNorm_asIdeal_dvd,
    absNorm_asIdeal, Nat.prime_dvd_prime_iff_eq (prime_natGenerator w) (prime_natGenerator v)]
  exact fun h ↦ hw (absNorm_asIdeal_injective (by simpa only [absNorm_asIdeal] using h))

/-- The valuation of an integer at a height-one prime `v` of `𝓞 ℚ` is at most `exp (-k)` exactly
when the `k`-th power of the rational prime of `v` divides it. -/
theorem intValuation_intCast_le_exp_neg_iff (v : HeightOneSpectrum (𝓞 ℚ)) {n : ℤ} {k : ℕ} :
    v.intValuation (n : 𝓞 ℚ) ≤ WithZero.exp (-(k : ℤ)) ↔ (natGenerator v : ℤ) ^ k ∣ n := by
  simp [v.intValuation_le_pow_iff_mem, asIdeal_eq_span_natGenerator v, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, ← map_dvd_iff Rat.ringOfIntegersEquiv]

/-- A squarefree integer vanishes to order at most one at every height-one prime of `𝓞 ℚ`: its
valuation there is at least `exp (-1)`. -/
theorem exp_neg_one_le_valuation_intCast (v : HeightOneSpectrum (𝓞 ℚ)) {n : ℤ}
    (hn : Squarefree n) : WithZero.exp (-1) ≤ v.valuation ℚ (n : ℚ) := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ), v.valuation_of_algebraMap]
  apply v.exp_neg_one_le_intValuation_of_squarefree
  exact (TauCeti.squarefree_map_iff Rat.ringOfIntegersEquiv).1 (by simpa using hn)

/-- A prime ideal of a number field `L` lying over a height-one prime `v` of `𝓞 ℚ` whose rational
prime does not ramify in `L` has ramification index `1` over `𝓞 ℚ`. -/
theorem ramificationIdx_eq_one_of_absNorm_notMem_ramifiedPrimes {L : Type*} [Field L]
    [NumberField L] (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : Ideal.absNorm v.asIdeal ∉ NumberField.ramifiedPrimes L) (P : Ideal (𝓞 L)) [P.IsPrime]
    [P.LiesOver v.asIdeal] : P.ramificationIdx (𝓞 ℚ) = 1 := by
  rw [NumberField.mem_ramifiedPrimes_iff, not_and, not_not] at hv
  have := hv (prime_absNorm_asIdeal v) P inferInstance (liesOver_span_absNorm v P)
  rw [Ideal.ramificationIdx_ringOfIntegers_rat_eq_int,
    Ideal.ramificationIdx_eq_one_of_isUnramifiedAt]

end Rat.HeightOneSpectrum

namespace TauCeti

/-- An unconditional series over the height-one primes of `𝓞 ℚ` depending only on the absolute norm
equals the corresponding series over `Nat.Primes`. -/
theorem tsum_heightOneSpectrum_rat_eq_tsum_primes {α : Type*} [AddCommMonoid α]
    [TopologicalSpace α] (f : ℕ → α) :
    (∑' v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ), f (Ideal.absNorm v.asIdeal)) =
      ∑' p : Nat.Primes, f p := by
  refine (tsum_congr fun v ↦ ?_).trans
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).tsum_eq (fun p : Nat.Primes ↦ f p))
  rw [Rat.HeightOneSpectrum.absNorm_asIdeal, Rat.HeightOneSpectrum.primesEquiv]
  rfl

end TauCeti

namespace IsDedekindDomain.HeightOneSpectrum

/-- **The valuation of a rational prime.** At a prime `w` of a number field above the rational
prime `p`, the valuation of `p` is `exp(-e)`, where `e` is the ramification index of `w`. -/
theorem intValuation_natCast_eq_exp_neg_ramificationIdx {L : Type*} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {p : ℕ}
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    w.intValuation (p : 𝓞 L) = WithZero.exp (-(w.asIdeal.ramificationIdx ℤ : ℤ)) := by
  have hp0 : (p : ℤ) ≠ 0 := by
    rw [Ne, ← Ideal.span_singleton_eq_bot, w.asIdeal.over_def (Ideal.span {(p : ℤ)})]
    exact Ideal.under_ne_bot ℤ w.ne_bot
  have hp : p.Prime := Nat.prime_iff_prime_int.mpr <| (Ideal.span_singleton_prime hp0).mp <| by
    rw [w.asIdeal.over_def (Ideal.span {(p : ℤ)})]
    infer_instance
  let v : HeightOneSpectrum ℤ := ⟨Ideal.span {(p : ℤ)},
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2
      (Nat.prime_iff_prime_int.mp hp), by simp [hp.ne_zero]⟩
  have h := intValuation_liesOver v w (p : ℤ)
  rw [v.intValuation_singleton (by exact_mod_cast hp.ne_zero) rfl, map_natCast] at h
  rw [← h, ← WithZero.exp_nsmul, smul_neg, nsmul_one]

/-- At an unramified prime `w` of a number field above the rational prime `p`, the valuation of
`p` is `exp (-1)`. -/
theorem intValuation_natCast_of_isUnramifiedAt {L : Type*} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {p : ℕ}
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] [Algebra.IsUnramifiedAt ℤ w.asIdeal] :
    w.intValuation (p : 𝓞 L) = WithZero.exp (-1) := by
  rw [w.intValuation_natCast_eq_exp_neg_ramificationIdx,
    Ideal.ramificationIdx_eq_one_of_isUnramifiedAt, Nat.cast_one]

end IsDedekindDomain.HeightOneSpectrum

namespace Ideal

open Module MulAction
open scoped Pointwise

variable {K : Type*} [Field K] [NumberField K]

/-- At an unramified prime of a Galois number field, the residue degree over `ℤ` is the order of
a Frobenius. -/
theorem inertiaDeg_eq_orderOf [IsGalois ℚ K] (Q : Ideal (𝓞 K)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 ℚ) Q] {σ : K ≃ₐ[ℚ] K} (hσ : IsArithFrobAt ℤ σ Q) :
    Q.inertiaDeg ℤ = orderOf σ := by
  rw [← inertiaDeg_ringOfIntegers_rat_eq_int,
    orderOf_eq_inertiaDeg_of_isArithFrobAt Q ((isArithFrobAt_ringOfIntegers_rat_iff σ Q).mpr hσ)]

/-- At any prime of a number field, ramified or not, the residue degree over `ℤ` divides the order
of a Frobenius. This is `Ideal.inertiaDeg_dvd_orderOf_of_isArithFrobAt` with base ring `ℤ`. -/
theorem inertiaDeg_dvd_orderOf (Q : Ideal (𝓞 K)) [Q.IsPrime] {σ : K ≃ₐ[ℚ] K}
    (hσ : IsArithFrobAt ℤ σ Q) : Q.inertiaDeg ℤ ∣ orderOf σ := by
  rw [← inertiaDeg_ringOfIntegers_rat_eq_int]
  exact inertiaDeg_dvd_orderOf_of_isArithFrobAt Q
    ((isArithFrobAt_ringOfIntegers_rat_iff σ Q).mpr hσ)

/-- At any prime of a number field, ramified or not, the residue degree over `ℤ` is `1` exactly
when a Frobenius lies in the inertia subgroup. This is
`Ideal.inertiaDeg_eq_one_iff_mem_inertia_of_isArithFrobAt` with base ring `ℤ`. -/
theorem inertiaDeg_eq_one_iff_mem_inertia (Q : Ideal (𝓞 K)) [Q.IsPrime] {σ : K ≃ₐ[ℚ] K}
    (hσ : IsArithFrobAt ℤ σ Q) : Q.inertiaDeg ℤ = 1 ↔ σ ∈ Q.inertia (K ≃ₐ[ℚ] K) := by
  rw [← inertiaDeg_ringOfIntegers_rat_eq_int]
  exact inertiaDeg_eq_one_iff_mem_inertia_of_isArithFrobAt Q
    ((isArithFrobAt_ringOfIntegers_rat_iff σ Q).mpr hσ)

/-- At an unramified prime of a Galois number field, the number of primes above `p` times the
residue degree is `[K : ℚ]`. -/
theorem ncard_primesOver_mul_inertiaDeg_eq_finrank_of_isUnramifiedAt [IsGalois ℚ K] {p : ℕ}
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})]
    [Algebra.IsUnramifiedAt (𝓞 ℚ) Q] :
    (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard * Q.inertiaDeg ℤ = finrank ℚ K := by
  -- Orbit–stabilizer: the primes above `p` form one orbit, and the stabilizer of the unramified
  -- prime `Q` has order its residue degree.
  rw [← inertiaDeg_ringOfIntegers_rat_eq_int,
    ← card_stabilizer_eq_inertiaDeg_of_isUnramifiedAt Q, ← Nat.card_coe_set_eq,
    ← Algebra.IsInvariant.orbit_eq_primesOver ℤ (𝓞 K) (K ≃ₐ[ℚ] K) (span {(p : ℤ)}) Q,
    ← Nat.card_prod, Nat.card_congr (orbitProdStabilizerEquivGroup (K ≃ₐ[ℚ] K) Q),
    IsGalois.card_aut_eq_finrank]

end Ideal
