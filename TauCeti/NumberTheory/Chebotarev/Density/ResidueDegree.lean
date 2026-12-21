/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
public import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.NumberField.ResidueDegree
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# Chebotarev for residue degrees in nonnormal subfields

Let `L/K` be a finite Galois extension of number fields, `H ≤ Gal(L/K)`, and `E = L ^ H`.
The field `E/K` need not be normal. At a prime of `K` unramified in `L`, there is a prime of
`E` of residue degree `n` exactly when the Frobenius class contains an element `σ` with
`H.relIndex (Subgroup.zpowers σ) = n`. This index is the least positive exponent sending
`σ` into `H`, so for `n = 1` the condition is that the class meets `H`.

The relevant classes give a disjoint union of Frobenius fibres. Chebotarev computes its
Dirichlet density as the sum of their class sizes divided by `#Gal(L/K)`. The primes ramified
in `L` form a finite exceptional set, so the same density holds without an unramifiedness
restriction. Each base prime is counted once, even if several primes above it have degree `n`.
Taking `L` to be a Galois closure gives the non-Galois residue-degree form of Chebotarev.

Since the primes of absolute residue degree greater than one have density zero, every Frobenius
class also contains infinitely many primes of absolute residue degree one.

## Main results

* `NumberField.Chebotarev.exists_inertiaDeg_eq_iff_of_mem_frobeniusPrimeSet`: the arithmetic
  characterization within one Frobenius fibre.
* `NumberField.Chebotarev.setOf_exists_inertiaDeg_eq_inter_compl_ramifiedPrimes`: the exact
  union of the selected fibres away from ramification in the Galois extension.
* `NumberField.Chebotarev.hasDirichletDensity_setOf_exists_inertiaDeg_eq`: the resulting
  density, including all base primes.
* `NumberField.Chebotarev.infinite_frobeniusPrimeSet_inter_setOf_inertiaDeg_eq_one`: every
  Frobenius class contains infinitely many primes of residue degree one over `ℚ`.
* `NumberField.Chebotarev.exists_notMem_prime_absNorm_mem_frobeniusPrimeSet`: for any conjugacy
  class `C` of `Gal(L/K)` and finite set `T`, there exists a prime `w ∉ T` of prime absolute norm
  whose Frobenius class is `C`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter I, §9 and Chapter VII, §13.
* The arithmetic input is `Ideal.inertiaDeg_under_fixedField_eq_relIndex`; the analytic inputs
  are `NumberField.Chebotarev.hasDirichletDensity_frobeniusPrimeSet` and
  `TauCeti.hasDirichletDensity_higherDegreePrimes`.
-/

public section

open IntermediateField IsDedekindDomain
open scoped NumberField symmDiff

namespace NumberField.Chebotarev

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- Within an unramified Frobenius fibre, a prime admits a prime of residue degree `n` in
`L ^ H` exactly when some representative of its Frobenius class has cyclic relative index `n`.
No normality of `H` is required. -/
theorem exists_inertiaDeg_eq_iff_of_mem_frobeniusPrimeSet
    {H : Subgroup (L ≃ₐ[K] L)} {n : ℕ} {𝔭 : HeightOneSpectrum (𝓞 K)}
    {C : ConjClasses (L ≃ₐ[K] L)} (h𝔭 : 𝔭 ∈ frobeniusPrimeSet K L C) :
    (∃ 𝔓 : HeightOneSpectrum (𝓞 ↥(fixedField H)),
      𝔓.under (𝓞 K) = 𝔭 ∧ 𝔓.asIdeal.inertiaDeg (𝓞 K) = n) ↔
      ∃ σ ∈ C.carrier, H.relIndex (Subgroup.zpowers σ) = n := by
  classical
  have : IsScalarTower K ↥(fixedField H) L := (fixedField H).isScalarTower_mid'
  constructor
  · rintro ⟨𝔓, h𝔓, hn⟩
    obtain ⟨Q, hQ⟩ := HeightOneSpectrum.under_surjective (𝓞 ↥(fixedField H)) (𝓞 L) 𝔓
    have hQp : Q.under (𝓞 K) = 𝔭 := by
      rw [← HeightOneSpectrum.under_under (𝓞 ↥(fixedField H)) (A := 𝓞 K) Q, hQ, h𝔓]
    have : Q.asIdeal.LiesOver 𝔭.asIdeal := HeightOneSpectrum.under_eq_iff_liesOver.mp hQp
    have : Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal :=
      isUnramifiedAt_of_mem_frobeniusPrimeSet h𝔭 Q.asIdeal
    obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q.asIdeal Q.ne_bot
    refine ⟨σ, ConjClasses.mem_carrier_iff_mk_eq.mpr ?_, ?_⟩
    · exact (artinSymbol_eq_mk_of_isArithFrobAt 𝔭.asIdeal
        (isUnramifiedAt_of_mem_frobeniusPrimeSet h𝔭) Q.asIdeal σ hσ).symm.trans
          ((mem_frobeniusPrimeSet_iff.mp h𝔭).choose_spec)
    · rw [← Ideal.inertiaDeg_under_fixedField_eq_relIndex Q.asIdeal H hσ,
        ← HeightOneSpectrum.under_asIdeal, hQ, hn]
  · rintro ⟨σ, hσC, hn⟩
    have hpσ : 𝔭 ∈ frobeniusPrimeSet K L (ConjClasses.mk σ) :=
      (ConjClasses.mem_carrier_iff_mk_eq.mp hσC).symm ▸ h𝔭
    obtain ⟨Q, hσ⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hpσ
    have : Algebra.IsUnramifiedAt (𝓞 K) Q.val :=
      isUnramifiedAt_of_mem_frobeniusPrimeSet h𝔭 Q.val
    let Q' : HeightOneSpectrum (𝓞 L) := HeightOneSpectrum.ofPrime
      (Ideal.prime_of_isPrime hσ.ne_bot inferInstance)
    refine ⟨Q'.under (𝓞 ↥(fixedField H)), ?_, ?_⟩
    · rw [HeightOneSpectrum.under_under]
      exact HeightOneSpectrum.under_eq_iff_liesOver.mpr Q.property.2
    · rw [HeightOneSpectrum.under_asIdeal]
      exact (Ideal.inertiaDeg_under_fixedField_eq_relIndex Q.val H hσ).trans hn

/-- A prime in a Frobenius fibre admits a prime of residue degree one in an intermediate field
exactly when some member of its Frobenius class fixes that field pointwise. -/
theorem exists_inertiaDeg_eq_one_iff_exists_mem_fixingSubgroup_of_mem_frobeniusPrimeSet
    {E : IntermediateField K L} {v : HeightOneSpectrum (𝓞 K)} {C : ConjClasses (L ≃ₐ[K] L)}
    (hv : v ∈ frobeniusPrimeSet K L C) :
    (∃ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 K) = v ∧ w.asIdeal.inertiaDeg (𝓞 K) = 1) ↔
      ∃ σ ∈ C.carrier, σ ∈ E.fixingSubgroup := by
  obtain ⟨H, rfl⟩ : ∃ H, fixedField H = E := ⟨_, IsGalois.fixedField_fixingSubgroup E⟩
  simpa only [fixingSubgroup_fixedField, Subgroup.relIndex_eq_one, Subgroup.zpowers_le] using
    exists_inertiaDeg_eq_iff_of_mem_frobeniusPrimeSet (H := H) (n := 1) hv

variable (K L) in
open scoped Classical in
/-- Away from primes ramified in `L`, the primes admitting residue degree `n` in `L ^ H`
are exactly the union of the Frobenius fibres whose class contains an element of cyclic
relative index `n`. -/
theorem setOf_exists_inertiaDeg_eq_inter_compl_ramifiedPrimes
    (H : Subgroup (L ≃ₐ[K] L)) (n : ℕ) :
    {𝔭 : HeightOneSpectrum (𝓞 K) | ∃ 𝔓 : HeightOneSpectrum (𝓞 ↥(fixedField H)),
      𝔓.under (𝓞 K) = 𝔭 ∧ 𝔓.asIdeal.inertiaDeg (𝓞 K) = n} ∩
        (↑(ramifiedPrimes K L) : Set (HeightOneSpectrum (𝓞 K)))ᶜ =
      ⋃ C ∈ Finset.univ.filter
        (fun C : ConjClasses (L ≃ₐ[K] L) ↦ ∃ σ ∈ C.carrier,
          H.relIndex (Subgroup.zpowers σ) = n), frobeniusPrimeSet K L C := by
  ext 𝔭
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_coe,
    Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hn, hur⟩
    obtain ⟨C, hC, -⟩ := existsUnique_mem_frobeniusPrimeSet hur
    exact ⟨C, (exists_inertiaDeg_eq_iff_of_mem_frobeniusPrimeSet hC).mp hn, hC⟩
  · rintro ⟨C, hn, hC⟩
    exact ⟨(exists_inertiaDeg_eq_iff_of_mem_frobeniusPrimeSet hC).mpr hn,
      frobeniusPrimeSet_subset_compl_ramifiedPrimes C hC⟩

variable (K L) in
open scoped Classical in
/-- **Non-Galois residue-degree Chebotarev.** The primes of `K` admitting a prime of residue
degree `n` in `L ^ H` have Dirichlet density the sum of `#C / #Gal(L/K)` over the classes `C`
containing an element `σ` with `[⟨σ⟩ : ⟨σ⟩ ∩ H] = n`. This includes primes ramified in `L`;
they can only change the selected union of Frobenius fibres by a finite set. -/
theorem hasDirichletDensity_setOf_exists_inertiaDeg_eq
    (H : Subgroup (L ≃ₐ[K] L)) (n : ℕ) :
    NumberField.Set.HasDirichletDensity
      {𝔭 : HeightOneSpectrum (𝓞 K) | ∃ 𝔓 : HeightOneSpectrum (𝓞 ↥(fixedField H)),
        𝔓.under (𝓞 K) = 𝔭 ∧ 𝔓.asIdeal.inertiaDeg (𝓞 K) = n}
      (∑ C ∈ Finset.univ.filter
        (fun C : ConjClasses (L ≃ₐ[K] L) ↦ ∃ σ ∈ C.carrier,
          H.relIndex (Subgroup.zpowers σ) = n),
        (Nat.card C.carrier : ℝ) / Nat.card (L ≃ₐ[K] L)) := by
  classical
  have h := NumberField.Set.hasDirichletDensity_biUnion_finset
    (s := Finset.univ.filter (fun C : ConjClasses (L ≃ₐ[K] L) ↦
      ∃ σ ∈ C.carrier, H.relIndex (Subgroup.zpowers σ) = n))
    (fun C _ ↦ hasDirichletDensity_frobeniusPrimeSet K L C)
    (fun _ _ _ _ hne ↦ disjoint_frobeniusPrimeSet hne)
  rw [← setOf_exists_inertiaDeg_eq_inter_compl_ramifiedPrimes K L H n] at h
  refine h.of_finite_symmDiff ((ramifiedPrimes K L).finite_toSet.subset ?_)
  intro 𝔭 h𝔭
  simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_compl_iff] at h𝔭
  tauto

variable (K L) in
/-- **Frobenius classes of residue degree one.** Every conjugacy class `C` of `Gal(L/K)` is the
Frobenius class of infinitely many primes of `𝓞 K` of residue degree one over `ℚ`. -/
theorem infinite_frobeniusPrimeSet_inter_setOf_inertiaDeg_eq_one (C : ConjClasses (L ≃ₐ[K] L)) :
    (frobeniusPrimeSet K L C ∩ {𝔭 | 𝔭.asIdeal.inertiaDeg ℤ = 1}).Infinite := by
  have h := (TauCeti.hasDirichletDensity_inter_compl_higherDegreePrimes_iff.mpr
    (hasDirichletDensity_frobeniusPrimeSet K L C)).infinite
      (C.card_carrier_div_card_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
  refine h.mono ?_
  rintro 𝔭 ⟨hC, hdeg⟩
  have hpos := Ideal.inertiaDeg_pos 𝔭.asIdeal ℤ
  have hle := TauCeti.mem_higherDegreePrimes.not.mp hdeg
  exact ⟨hC, by simp only [Set.mem_ofPred_eq]; omega⟩

/-- **Degree-one primes outside a finite set realize every Frobenius class.** For a finite Galois
extension `L / K` of number fields, a conjugacy class `C` of `Gal(L/K)`, and a finite set `T` of
finite places of `K`, there exists a prime `w ∉ T` of prime absolute norm whose Frobenius class in
`L` is `C`. -/
theorem exists_notMem_prime_absNorm_mem_frobeniusPrimeSet
    {T : Set (HeightOneSpectrum (𝓞 K))} (hT : T.Finite)
    (C : ConjClasses (L ≃ₐ[K] L)) :
    ∃ w : HeightOneSpectrum (𝓞 K), w ∉ T ∧ (Ideal.absNorm w.asIdeal).Prime ∧
      w ∈ frobeniusPrimeSet K L C := by
  obtain ⟨w, ⟨hw_frob, hw_deg⟩, hwT⟩ :=
    (infinite_frobeniusPrimeSet_inter_setOf_inertiaDeg_eq_one K L C).exists_notMem_finite hT
  refine ⟨w, hwT, ?_, hw_frob⟩
  rw [TauCeti.absNorm_eq_rationalPrimeBelow_pow, hw_deg, pow_one]
  exact TauCeti.prime_rationalPrimeBelow w

end NumberField.Chebotarev
