/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import TauCeti.Algebra.Algebra.Epi
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Ramification.Basic
import TauCeti.RingTheory.DedekindDomain.Different.Basic
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.RamificationInertia.Bijective

/-!
# Local invariants over `ℤ` and over `𝓞 ℚ`

The ring of integers of `ℚ` is `ℤ` (`Rat.ringOfIntegersEquiv`), but the two are different
types, and the local invariants of an ideal `P` of an `𝓞 ℚ`-algebra `S`, such as the ring of
integers of a number field, can be taken relative to either base ring: the residue degree
`P.inertiaDeg ℤ` or `P.inertiaDeg (𝓞 ℚ)`, the ramification index `P.ramificationIdx ℤ` or
`P.ramificationIdx (𝓞 ℚ)`, and the arithmetic Frobenius condition `IsArithFrobAt ℤ σ P` or
`IsArithFrobAt (𝓞 ℚ) σ P`; likewise the different ideal of any torsion-free Dedekind
`𝓞 ℚ`-algebra. Statements about number fields over `ℚ` as a base *field* naturally produce
the `𝓞 ℚ` versions, while statements about rational primes produce the `ℤ` versions. This
file proves that they agree. The comparison lemmas are `simp` lemmas oriented towards the
`ℤ` forms. It also gives the Frobenius order and prime-count formulas of Galois number fields
over `ℤ` and a ramification criterion for primes over a ring of integers `R` of `ℚ`.

## Main results

* `TauCeti.differentIdeal_ringOfIntegers_rat_eq_int`: the differents over `𝓞 ℚ`
  and over `ℤ` agree for any torsion-free Dedekind `𝓞 ℚ`-algebra.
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
* `Rat.RingOfIntegers.isPrincipalIdealRing`: `𝓞 ℚ` is a principal ideal ring, transported from
  `ℤ` along `Rat.ringOfIntegersEquiv`.
* `Rat.isEpi_int_ringOfIntegers`, `Rat.isEpi_int_of_isLocalization`: `𝓞 ℚ` and its localizations
  are epi over `ℤ`.
* `Rat.HeightOneSpectrum.ramificationIdx_eq_one_of_absNorm_notMem_ramifiedPrimes`: a prime
  above an unramified rational prime in a number field has ramification index `1` over `R`.
* `IsDedekindDomain.HeightOneSpectrum.intValuation_natCast_of_isUnramifiedAt`: the valuation
  of a rational prime at an unramified prime of a number field above it is `exp (-1)`.
-/

public section

open scoped NumberField

namespace TauCeti

/-- The different ideal over `𝓞 ℚ` agrees with the different ideal over `ℤ`. -/
@[simp]
theorem differentIdeal_ringOfIntegers_rat_eq_int {B : Type*} [CommRing B] [IsDedekindDomain B]
    [Algebra (𝓞 ℚ) B] [Module.IsTorsionFree (𝓞 ℚ) B] [Module.IsTorsionFree ℤ B] :
    differentIdeal (𝓞 ℚ) B = differentIdeal ℤ B := by
  exact (Rat.ringOfIntegersEquiv.symm.differentIdeal_eq_of_equiv (B := B)
    (Subsingleton.elim _ _)).symm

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

/-- `𝓞 ℚ` is epi over `ℤ`, since the structure map is surjective. -/
instance Rat.isEpi_int_ringOfIntegers : Algebra.IsEpi ℤ (𝓞 ℚ) :=
  Algebra.isEpi_of_surjective_algebraMap _ _ Rat.algebraMap_int_ringOfIntegers_bijective.surjective

/-- Every localization of `𝓞 ℚ` is epi over `ℤ`. -/
theorem Rat.isEpi_int_of_isLocalization (M : Submonoid (𝓞 ℚ)) (R : Type*) [CommRing R]
    [Algebra (𝓞 ℚ) R] [IsLocalization M R] : Algebra.IsEpi ℤ R :=
  have : Algebra.IsEpi (𝓞 ℚ) R := IsLocalization.isEpi M R
  .trans ℤ (𝓞 ℚ) R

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

namespace Rat.RingOfIntegers

/-- `𝓞 ℚ` is a principal ideal ring, transported from `ℤ` along `Rat.ringOfIntegersEquiv`. -/
instance isPrincipalIdealRing : IsPrincipalIdealRing (𝓞 ℚ) :=
  IsPrincipalIdealRing.of_surjective Rat.ringOfIntegersEquiv.symm.toRingHom
    Rat.ringOfIntegersEquiv.symm.surjective

end Rat.RingOfIntegers

namespace Rat.HeightOneSpectrum

open IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsIntegralClosure R ℤ ℚ]

/-- Let `P` be a prime of a number field `L` over a height-one prime `v` of `R`. If the rational
prime below `v` is unramified in `L`, then `P` has ramification index `1` over `R`. -/
theorem ramificationIdx_eq_one_of_absNorm_notMem_ramifiedPrimes {L : Type*} [Field L]
    [NumberField L] [Algebra R (𝓞 L)] (v : HeightOneSpectrum R)
    (hv : Ideal.absNorm v.asIdeal ∉ NumberField.ramifiedPrimes L) (P : Ideal (𝓞 L)) [P.IsPrime]
    [P.LiesOver v.asIdeal] : P.ramificationIdx R = 1 := by
  rw [NumberField.mem_ramifiedPrimes_iff, not_and, not_not] at hv
  have := hv (prime_absNorm_asIdeal v) P inferInstance (liesOver_span_absNorm v P)
  have := IsIntegralClosure.isFractionRing_of_finite_extension ℤ ℚ ℚ R
  rw [Ideal.ramificationIdx_eq_of_surjective (Rat.int_algebraMap_surjective R),
    P.ramificationIdx_eq_one ℤ]

end Rat.HeightOneSpectrum

namespace IsDedekindDomain.HeightOneSpectrum

/-- At an unramified prime `w` of a number field above the rational prime `p`, the valuation of
`p` is `exp (-1)`. -/
theorem intValuation_natCast_of_isUnramifiedAt {L : Type*} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {p : ℕ}
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] [Algebra.IsUnramifiedAt ℤ w.asIdeal] :
    w.intValuation (p : 𝓞 L) = WithZero.exp (-1) := by
  have := w.isMaximal
  have hp : p.Prime := w.asIdeal.prime_of_isMaximal_of_liesOver
  rw [w.intValuation_natCast_eq_exp_neg_ramificationIdx (Nat.cast_ne_zero.mpr hp.ne_zero),
    w.asIdeal.ramificationIdx_eq_one ℤ, Nat.cast_one]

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
theorem ncard_primesOver_mul_inertiaDeg_eq_finrank_of_isUnramifiedAt [IsGalois ℚ K] {p : Ideal ℤ}
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver p] [Algebra.IsUnramifiedAt (𝓞 ℚ) Q] :
    (primesOver p (𝓞 K)).ncard * Q.inertiaDeg ℤ = finrank ℚ K := by
  -- Orbit–stabilizer: the primes above `p` form one orbit, and the stabilizer of the unramified
  -- prime `Q` has order its residue degree.
  rw [← inertiaDeg_ringOfIntegers_rat_eq_int,
    ← card_stabilizer_eq_inertiaDeg_of_isUnramifiedAt Q, ← Nat.card_coe_set_eq,
    ← Algebra.IsInvariant.orbit_eq_primesOver ℤ (𝓞 K) (K ≃ₐ[ℚ] K) p Q,
    ← Nat.card_prod, Nat.card_congr (orbitProdStabilizerEquivGroup (K ≃ₐ[ℚ] K) Q),
    IsGalois.card_aut_eq_finrank]

end Ideal
