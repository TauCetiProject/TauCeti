/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SplitPrimes
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.RingTheory.RamificationInertia.ConjugateFactors

/-!
# Places of the level factor in a cyclotomic host

The places containing the integral level factor `πN` index the scalar translations used
in ramification conditions on source forms. The congruence of `N` forces residue degree one,
and `πN * conj πN = N` selects exactly half of the primes above `N`.

The level-place convention and count are those of `New.Data.piNPlaces` and
`New.Data.card_piNPlaces` in `grh/src/New/UpperBound/Objects/Columns.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public noncomputable section

open Ideal IntermediateField IsDedekindDomain Module NumberField NumberField.IsCMField
open TauCeti.NumberField
open scoped NNReal NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)

local notation "E" => P.hostField (22 * D.e)

/-- The finite places containing the integral level factor `πN`. -/
def levelPrimePlaces : Finset (HeightOneSpectrum (𝓞 E)) := by
  classical
  letI : Fact D.N.Prime := ⟨D.prime_N⟩
  exact (heightOneSpectrumPrimesOverFinset E D.N).filter (fun w ↦ D.πN ∈ w.asIdeal)

/-- An ideal of the host containing the level factor `πN` also contains the rational level
prime `N`. -/
theorem natCast_levelPrime_mem_of_πN_mem {I : Ideal (𝓞 E)}
    (h : D.πN ∈ I) : (D.N : 𝓞 E) ∈ I := by
  rw [← D.πN_mul_conj]
  exact I.mul_mem_right _ h

/-- A place belongs to the level factor exactly when its prime ideal contains `πN`. -/
@[simp] theorem mem_levelPrimePlaces_iff {w : HeightOneSpectrum (𝓞 E)} :
    w ∈ D.levelPrimePlaces ↔ D.πN ∈ w.asIdeal := by
  classical
  let : Fact D.N.Prime := ⟨D.prime_N⟩
  rw [levelPrimePlaces, Finset.mem_filter, mem_heightOneSpectrumPrimesOverFinset_iff]
  exact and_iff_right_of_imp D.natCast_levelPrime_mem_of_πN_mem

/-- Every place of the level factor lies over the rational level prime. -/
theorem liesOver_of_mem_levelPrimePlaces {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.levelPrimePlaces) : w.asIdeal.LiesOver (span {(D.N : ℤ)}) := by
  classical
  let : Fact D.N.Prime := ⟨D.prime_N⟩
  rw [levelPrimePlaces, Finset.mem_filter] at hw
  exact liesOver_of_mem_heightOneSpectrumPrimesOverFinset hw.1

/-- The level prime splits completely in the actual cyclotomic host. -/
theorem ncard_primesOver_levelPrime : ((span {(D.N : ℤ)}).primesOver (𝓞 E)).ncard =
    finrank ℚ E := by
  let s := 22 * D.e
  let n := P.q₁ s * P.d
  let ξ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hξ : IsPrimitiveRoot ξ n :=
    Complex.isPrimitiveRoot_exp n (Nat.mul_ne_zero (P.q₁_pos s).ne' P.prime_d.ne_zero)
  let : IsCyclotomicExtension {n} ℚ ℚ⟮ξ⟯ := hξ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let : Fact D.N.Prime := ⟨D.prime_N⟩
  exact P.ncard_primesOver_eq_finrank_of_level_modEq_one s
    (IntermediateField.inclusion (P.hostField_le_cyclotomic s hξ))
    (D.N_modEq.of_dvd (dvd_pow_self _ two_ne_zero))

section

local instance : IsCMField E := IsCMField.of_isAbelianGalois E

/-- The conjugate of a prime dividing the level factor does not divide that factor. -/
theorem conjPlace_notMem_levelPrimePlaces (w : D.levelPrimePlaces) :
    w.val.conjPlace ∉ D.levelPrimePlaces := by
  intro hw
  let σ := (ringOfIntegersComplexConj E).toRingEquiv
  -- Forgetting the algebra structure gives the ring equivalence used in `conjPlace`.
  have hmap : σ = RingOfIntegers.mapRingEquiv (complexConj E).toRingEquiv := rfl
  have hmem : σ D.πN ∈ w.val.asIdeal := by
    have h := D.mem_levelPrimePlaces_iff.mp hw
    have hσ : σ (σ D.πN) = D.πN := ringOfIntegersComplexConj_apply_apply E _
    rw [w.val.asIdeal_conjPlace, ← hmap, ← hσ] at h
    exact Ideal.apply_mem_of_equiv_iff (f := σ) |>.mp h
  let := D.liesOver_of_mem_levelPrimePlaces w.property
  have he : w.val.asIdeal.ramificationIdx ℤ = 1 :=
    (Ideal.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
      (Ideal.span {(D.N : ℤ)}) w.val.asIdeal
      (by rw [NumberField.RingOfIntegers.rank]; exact D.ncard_primesOver_levelPrime)).1
  have hmul := (w.val.asIdeal.mem_and_notMem_sq_algebraMap_mul (c := (1 : ℤ))
    (r := (D.N : ℤ)) (by simpa using (Nat.cast_ne_zero.mpr D.prime_N.ne_zero :
      (D.N : 𝓞 E) ≠ 0)) (fun h ↦ D.prime_N.not_dvd_one
        (Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp h))) he).2
  have hprod : D.πN * σ D.πN ∈ w.val.asIdeal ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul (D.mem_levelPrimePlaces_iff.mp w.property) hmem
  have hnorm : D.πN * σ D.πN = (D.N : 𝓞 E) := D.πN_mul_conj
  rw [hnorm] at hprod
  exact hmul (by simpa using hprod)

end

/-- Reduction of integers identifies the prime field with the residue field at each place
of the level factor. -/
def levelPrimeResidueEquiv (w : D.levelPrimePlaces) : ZMod D.N ≃+* (𝓞 E ⧸ w.val.asIdeal) := by
  letI : Fact D.N.Prime := ⟨D.prime_N⟩
  haveI := D.liesOver_of_mem_levelPrimePlaces w.property
  exact (Int.quotientSpanNatEquivZMod D.N).symm.trans
    (RingEquiv.ofBijective (algebraMap _ _)
      (Ideal.bijective_algebraMap_int_quotient_of_ncard_primesOver_eq_finrank w.val.asIdeal
        D.ncard_primesOver_levelPrime))

/-- Each place of the level factor has residue-field cardinality `N`. -/
theorem absNorm_eq_of_mem_levelPrimePlaces {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.levelPrimePlaces) : absNorm w.asIdeal = D.N := by
  let : NeZero D.N := ⟨D.prime_N.ne_zero⟩
  rw [Ideal.absNorm_eq_natCard, ← Nat.card_congr (D.levelPrimeResidueEquiv ⟨w, hw⟩).toEquiv,
    Nat.card_eq_fintype_card, ZMod.card]

/-- The rational level prime is a uniformizer in each completion above it. -/
theorem valued_levelPrime_eq_exp_neg_one (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver (span {(D.N : ℤ)})] :
    Valued.v (D.N : w.adicCompletion E) = WithZero.exp (-1) :=
  w.valued_natCast_eq_exp_neg_one_of_ncard_primesOver_eq_finrank D.ncard_primesOver_levelPrime

/-- There is one place of the level factor for every infinite place of the host, in
cardinality. In particular the number of scalar ramification tests is the number of
infinite places, not the absolute degree of the host. -/
theorem card_levelPrimePlaces : D.levelPrimePlaces.card = Fintype.card (InfinitePlace E) := by
  classical
  let : Fact D.N.Prime := ⟨D.prime_N⟩
  let p : Ideal ℤ := span {(D.N : ℤ)}
  have : Finite (p.primesOver (𝓞 E)) := (Algebra.QuasiFinite.finite_primesOver p).to_subtype
  have he (w : p.primesOver (𝓞 E)) : w.val.ramificationIdx ℤ = 1 := by
    exact (ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank p w.val
      (by rw [NumberField.RingOfIntegers.rank]; exact D.ncard_primesOver_levelPrime)).1
  let e : D.levelPrimePlaces ≃ {w : p.primesOver (𝓞 E) // D.πN ∈ w.val} :=
    { toFun := fun w ↦
        ⟨⟨w.val.asIdeal, w.val.isPrime, D.liesOver_of_mem_levelPrimePlaces w.property⟩,
          D.mem_levelPrimePlaces_iff.mp w.property⟩
      invFun := fun w ↦ ⟨heightOneSpectrumOfLiesOver D.N w.val.val,
        D.mem_levelPrimePlaces_iff.mpr (by simpa using w.property)⟩
      left_inv := fun w ↦ Subtype.ext (HeightOneSpectrum.ext (by simp))
      right_inv := fun w ↦ Subtype.ext (Subtype.ext (by simp)) }
  let : IsCMField E := IsCMField.of_isAbelianGalois E
  have h := Ideal.card_primesOver_eq_two_mul_of_mul_eq_algebraMap
    ((ringOfIntegersComplexConj E).restrictScalars ℤ) (r := (D.N : ℤ)) (c := 1)
    (by simpa using (Nat.cast_ne_zero.mpr D.prime_N.ne_zero : (D.N : 𝓞 E) ≠ 0))
    (fun h ↦ D.prime_N.not_dvd_one (Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp h))) he
    (by simpa using D.πN_mul_conj)
  rw [← ENat.card_congr e] at h
  simp only [ENat.card_eq_coe_natCard] at h
  have hcard : Nat.card (p.primesOver (𝓞 E)) = 2 * Nat.card D.levelPrimePlaces := by
    exact_mod_cast h
  have h' : (p.primesOver (𝓞 E)).ncard = 2 * D.levelPrimePlaces.card := by
    simpa only [Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := D.levelPrimePlaces),
      Fintype.card_coe] using hcard
  rw [D.ncard_primesOver_levelPrime, IsTotallyComplex.finrank] at h'
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero,
    zero_add]
  omega

end TauCeti.OneSidedBound.AdmissibleData
