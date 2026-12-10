/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SplitPrimes
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.RingOfIntegers.IntCast
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.RamificationInertia.ConjugateFactors

/-!
# Residue fields of the auxiliary level factor

The conjugate of the stored quadratic norm witness selects the places used for the auxiliary
residue characters. Its ideal in the cyclotomic host has multiplicity one at each selected
prime. Reduction modulo this factor is simultaneous reduction to the prime fields of the
selected places, with characteristics given by the two auxiliary primes.

The choice of level factor and residue fields follows `New.Data.chosenPlace` and
`New.Data.chosenGroup` in `New/UpperBound/Objects/LiftChains.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit `72fead1`.
-/

public noncomputable section

open Ideal IsDedekindDomain NumberField NumberField.IsCMField UniqueFactorizationMonoid
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)

local notation "E" => P.hostField (22 * D.e)

/-- The conjugate of the stored quadratic norm witness, viewed in the cyclotomic host. -/
def auxiliaryLevelFactor : 𝓞 E :=
  algebraMap (𝓞 P.baseField) (𝓞 E) (ringOfIntegersComplexConj P.baseField D.πM)

/-- The image of the conjugate norm witness in the host. -/
theorem auxiliaryLevelFactor_def : D.auxiliaryLevelFactor =
    algebraMap (𝓞 P.baseField) (𝓞 E) (ringOfIntegersComplexConj P.baseField D.πM) := (rfl)

/-- Conjugating the chosen level factor recovers the stored norm witness in the host. -/
theorem ringOfIntegersComplexConj_auxiliaryLevelFactor :
    ringOfIntegersComplexConj E D.auxiliaryLevelFactor =
      algebraMap (𝓞 P.baseField) (𝓞 E) D.πM := by
  apply RingOfIntegers.ext
  rw [coe_ringOfIntegersComplexConj]
  simp [D.auxiliaryLevelFactor_def, RingOfIntegers.coe_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply (𝓞 P.baseField) (𝓞 E) E,
    IsScalarTower.algebraMap_apply (𝓞 P.baseField) P.baseField E]

/-- The two auxiliary factors multiply to the rational principal level. -/
theorem auxiliaryLevelFactor_mul :
    D.auxiliaryLevelFactor * algebraMap (𝓞 P.baseField) (𝓞 E) D.πM =
      (D.p₀ : 𝓞 E) * D.p₁ := by
  rw [D.auxiliaryLevelFactor_def, ← map_mul,
    mul_comm (ringOfIntegersComplexConj P.baseField D.πM), D.πM_mul_conj, map_mul,
    map_natCast, map_natCast]

/-- The auxiliary factor is nonzero, since it divides the product of two rational primes. -/
theorem auxiliaryLevelFactor_ne_zero : D.auxiliaryLevelFactor ≠ 0 := by
  intro h
  have hmul := D.auxiliaryLevelFactor_mul
  rw [h, zero_mul] at hmul
  exact mul_ne_zero (Nat.cast_ne_zero.mpr D.prime_p₀.ne_zero)
    (Nat.cast_ne_zero.mpr D.prime_p₁.ne_zero) hmul.symm

/-- The chosen auxiliary places of the host: the primes dividing the conjugate of the stored
quadratic norm witness. -/
def auxiliaryPrimePlaces : Finset (HeightOneSpectrum (𝓞 E)) := by
  classical
  have := Ideal.finite_heightOneSpectrum_le
    (span_singleton_eq_bot.not.mpr D.auxiliaryLevelFactor_ne_zero)
  exact Set.Finite.toFinset
    {w : HeightOneSpectrum (𝓞 E) | span {D.auxiliaryLevelFactor} ≤ w.asIdeal}.toFinite

/-- Membership in the auxiliary place set is equivalent to containing the chosen generator. -/
@[simp] theorem mem_auxiliaryPrimePlaces_iff {w : HeightOneSpectrum (𝓞 E)} :
    w ∈ D.auxiliaryPrimePlaces ↔ D.auxiliaryLevelFactor ∈ w.asIdeal := by
  classical
  simp only [auxiliaryPrimePlaces, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    span_singleton_le_iff_mem]

/-- Each place containing the auxiliary factor lies over one of the two auxiliary primes. -/
theorem liesOver_of_auxiliaryLevelFactor_mem {w : HeightOneSpectrum (𝓞 E)}
    (hw : D.auxiliaryLevelFactor ∈ w.asIdeal) :
    w.asIdeal.LiesOver (span {(D.p₀ : ℤ)}) ∨ w.asIdeal.LiesOver (span {(D.p₁ : ℤ)}) := by
  have h := w.asIdeal.mul_mem_right (algebraMap (𝓞 P.baseField) (𝓞 E) D.πM) hw
  rw [D.auxiliaryLevelFactor_mul] at h
  rcases w.isPrime.mul_mem_iff_mem_or_mem.mp h with h₀ | h₁
  · let : Fact D.p₀.Prime := ⟨D.prime_p₀⟩
    exact Or.inl ((TauCeti.NumberField.liesOver_span_natCast_iff w.isPrime.ne_top).2 h₀)
  · let : Fact D.p₁.Prime := ⟨D.prime_p₁⟩
    exact Or.inr ((TauCeti.NumberField.liesOver_span_natCast_iff w.isPrime.ne_top).2 h₁)

private theorem auxiliaryModulus_notMem_sq_of_mem_auxiliaryLevelFactor
    {w : HeightOneSpectrum (𝓞 E)} (hw : D.auxiliaryLevelFactor ∈ w.asIdeal) :
    (D.p₀ : 𝓞 E) * D.p₁ ∉ w.asIdeal ^ 2 := by
  have hlocal {p q : ℕ} [Fact p.Prime]
      (hpq : p ≠ q) (hq : q.Prime) (hp : p ≡ 1 [MOD P.q₂ (22 * D.e)])
      [w.asIdeal.LiesOver (span {(p : ℤ)})] : (p : 𝓞 E) * q ∉ w.asIdeal ^ 2 := by
    have he := w.asIdeal.ramificationIdx_eq_one_of_ncard_primesOver_int_eq_finrank
      (span {(p : ℤ)}) (P.ncard_primesOver_hostField_eq_finrank _ hp)
    have hq' : (q : ℤ) ∉ span {(p : ℤ)} := by
      intro h
      have hdvd := Int.natCast_dvd_natCast.mp (mem_span_singleton.mp h)
      exact hpq ((Nat.dvd_prime hq).mp hdvd |>.resolve_left (Fact.out : p.Prime).ne_one)
    simpa only [map_mul, map_natCast] using
      (w.asIdeal.mem_and_notMem_sq_algebraMap_mul (r := (p : ℤ)) (c := (q : ℤ))
        (by simpa using (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : 𝓞 E) ≠ 0))
        hq' he).2
  rcases D.liesOver_of_auxiliaryLevelFactor_mem hw with h | h
  · let : Fact D.p₀.Prime := ⟨D.prime_p₀⟩
    exact hlocal D.p₀_ne_p₁ D.prime_p₁ D.p₀_modEq_one_q₂
  · let : Fact D.p₁.Prime := ⟨D.prime_p₁⟩
    simpa only [mul_comm (D.p₁ : 𝓞 E)] using
      hlocal D.p₀_ne_p₁.symm D.prime_p₀ D.p₁_modEq_one_q₂

private theorem auxiliaryLevelFactor_notMem_sq (w : HeightOneSpectrum (𝓞 E)) :
    D.auxiliaryLevelFactor ∉ w.asIdeal ^ 2 := by
  intro hsq
  exact D.auxiliaryModulus_notMem_sq_of_mem_auxiliaryLevelFactor
    (Ideal.pow_le_self two_ne_zero hsq)
    (D.auxiliaryLevelFactor_mul ▸ (w.asIdeal ^ 2).mul_mem_right _ hsq)

/-- A chosen auxiliary place and its conjugate cannot both contain the level factor. -/
theorem conjPlace_notMem_auxiliaryPrimePlaces {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.auxiliaryPrimePlaces) : w.conjPlace ∉ D.auxiliaryPrimePlaces := by
  intro hconj
  have hw' := D.mem_auxiliaryPrimePlaces_iff.mp hw
  have hc := (w.mem_asIdeal_conjPlace_iff _).mp (D.mem_auxiliaryPrimePlaces_iff.mp hconj)
  rw [D.ringOfIntegersComplexConj_auxiliaryLevelFactor] at hc
  apply D.auxiliaryModulus_notMem_sq_of_mem_auxiliaryLevelFactor hw'
  rw [← D.auxiliaryLevelFactor_mul, pow_two]
  exact Ideal.mul_mem_mul hw' hc

/-- The auxiliary level factor has at least one prime divisor in the host. -/
theorem auxiliaryPrimePlaces_nonempty : D.auxiliaryPrimePlaces.Nonempty := by
  have hne : (span {D.auxiliaryLevelFactor} : Ideal (𝓞 E)) ≠ ⊤ := by
    intro htop
    have hu := span_singleton_eq_top.mp htop
    have : Algebra.IsIntegral ℚ E := Algebra.IsIntegral.of_finite ℚ E
    have hcu : IsUnit (ringOfIntegersComplexConj E D.auxiliaryLevelFactor) :=
      hu.map (ringOfIntegersComplexConj E).toRingHom
    have hprod := hu.mul hcu
    rw [D.ringOfIntegersComplexConj_auxiliaryLevelFactor, D.auxiliaryLevelFactor_mul] at hprod
    exact D.prime_p₀.ne_one (Nat.isUnit_iff.mp
      (RingOfIntegers.isUnit_natCast.mp (isUnit_of_mul_isUnit_left hprod)))
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  have hM₀ : M ≠ ⊥ := by
    intro h
    exact D.auxiliaryLevelFactor_ne_zero (span_singleton_eq_bot.mp (le_bot_iff.mp (h ▸ hle)))
  exact ⟨⟨M, hM.isPrime, hM₀⟩, D.mem_auxiliaryPrimePlaces_iff.mpr (hle (mem_span_singleton_self _))⟩

/-- The auxiliary level ideal is the product of the prime ideals containing the factor,
with no repeated factors. The indexing finset can be supplied by any enumeration of those places. -/
theorem prod_asIdeal_eq_span_auxiliaryLevelFactor {W : Finset (HeightOneSpectrum (𝓞 E))}
    (hW : ∀ w, w ∈ W ↔ D.auxiliaryLevelFactor ∈ w.asIdeal) :
    ∏ w ∈ W, w.asIdeal = span {D.auxiliaryLevelFactor} := by
  classical
  have hne : (span {D.auxiliaryLevelFactor} : Ideal (𝓞 E)) ≠ ⊥ :=
    mt span_singleton_eq_bot.mp D.auxiliaryLevelFactor_ne_zero
  have hsq := (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hne).2 (fun Q hQ hd ↦ by
    have hprime := irreducible_iff_prime.mp hQ
    have hle := Ideal.dvd_iff_le.mp hd
    have hmem : D.auxiliaryLevelFactor ∈ Q ^ 2 := by
      simpa only [pow_two] using hle (mem_span_singleton_self _)
    let w : HeightOneSpectrum (𝓞 E) := ⟨Q, isPrime_of_prime hprime, hprime.ne_zero⟩
    exact D.auxiliaryLevelFactor_notMem_sq w hmem)
  exact (span {D.auxiliaryLevelFactor}).prod_asIdeal_eq_of_squarefree hsq fun w ↦ by
    rw [Ideal.dvd_span_singleton]
    exact hW w

private theorem auxiliaryPrime_spec {w : HeightOneSpectrum (𝓞 E)}
    (hw : D.auxiliaryLevelFactor ∈ w.asIdeal) :
    (w.asIdeal.absNorm = D.p₀ ∨ w.asIdeal.absNorm = D.p₁) ∧
      w.asIdeal.LiesOver (span {(w.asIdeal.absNorm : ℤ)}) ∧
      ((span {(w.asIdeal.absNorm : ℤ)}).primesOver (𝓞 E)).ncard = Module.finrank ℚ E := by
  have hlocal {p : ℕ} [Fact p.Prime] (h : w.asIdeal.LiesOver (span {(p : ℤ)}))
      (hp : p ≡ 1 [MOD P.q₂ (22 * D.e)]) :
      w.asIdeal.absNorm = p ∧ w.asIdeal.LiesOver (span {(w.asIdeal.absNorm : ℤ)}) ∧
        ((span {(w.asIdeal.absNorm : ℤ)}).primesOver (𝓞 E)).ncard = Module.finrank ℚ E := by
    have hs := P.ncard_primesOver_hostField_eq_finrank _ hp
    have hn := w.asIdeal.absNorm_eq_of_ncard_primesOver_eq_finrank hs
    exact ⟨hn, by simpa only [hn] using And.intro h hs⟩
  rcases D.liesOver_of_auxiliaryLevelFactor_mem hw with h | h
  · let : Fact D.p₀.Prime := ⟨D.prime_p₀⟩
    obtain ⟨hn, hs⟩ := hlocal h D.p₀_modEq_one_q₂
    exact ⟨Or.inl hn, hs⟩
  · let : Fact D.p₁.Prime := ⟨D.prime_p₁⟩
    obtain ⟨hn, hs⟩ := hlocal h D.p₁_modEq_one_q₂
    exact ⟨Or.inr hn, hs⟩

/-- Each selected residue field has cardinality one of the two auxiliary primes. -/
theorem absNorm_eq_p₀_or_eq_p₁_of_auxiliaryLevelFactor_mem {w : HeightOneSpectrum (𝓞 E)}
    (hw : D.auxiliaryLevelFactor ∈ w.asIdeal) :
    w.asIdeal.absNorm = D.p₀ ∨ w.asIdeal.absNorm = D.p₁ :=
  (D.auxiliaryPrime_spec hw).1

/-- Integer reduction identifies the prime field with the residue field at a selected prime. -/
def auxiliaryPrimeResidueEquiv {w : HeightOneSpectrum (𝓞 E)}
    (hw : D.auxiliaryLevelFactor ∈ w.asIdeal) : ZMod w.asIdeal.absNorm ≃+* (𝓞 E ⧸ w.asIdeal) := by
  haveI := (D.auxiliaryPrime_spec hw).2.1
  exact w.asIdeal.zmodEquivQuotientOfNcardPrimesOverEqFinrank (D.auxiliaryPrime_spec hw).2.2

/-- Reduction modulo the auxiliary factor identifies its quotient with the product of prime
fields at the selected places. -/
def auxiliaryLevelQuotientEquiv {W : Finset (HeightOneSpectrum (𝓞 E))}
    (hW : ∀ w, w ∈ W ↔ D.auxiliaryLevelFactor ∈ w.asIdeal) :
    (𝓞 E ⧸ span {D.auxiliaryLevelFactor}) ≃+* ∀ w : W, ZMod w.val.asIdeal.absNorm := by
  have hcop : Pairwise fun w v : W ↦ IsCoprime w.val.asIdeal v.val.asIdeal :=
    fun w v h ↦ w.val.isCoprime_of_ne v.val (Subtype.coe_injective.ne h)
  have hprod : (⨅ w : W, w.val.asIdeal) = span {D.auxiliaryLevelFactor} := by
    rw [← D.prod_asIdeal_eq_span_auxiliaryLevelFactor hW, ← Finset.prod_coe_sort,
      Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · simp
    · exact fun i _ j _ hij ↦ hcop hij
  exact (Ideal.quotEquivOfEq hprod.symm).trans ((Ideal.quotientInfRingEquivPiQuotient _ hcop).trans
    (RingEquiv.piCongrRight fun w : W ↦ (D.auxiliaryPrimeResidueEquiv ((hW w).mp w.prop)).symm))

/-- Each coordinate of simultaneous reduction is the ordinary residue class of the input,
read in its prime field. -/
@[simp] theorem auxiliaryLevelQuotientEquiv_mk_apply {W : Finset (HeightOneSpectrum (𝓞 E))}
    (hW : ∀ w, w ∈ W ↔ D.auxiliaryLevelFactor ∈ w.asIdeal) (z : 𝓞 E) (w : W) :
    D.auxiliaryLevelQuotientEquiv hW (Ideal.Quotient.mk _ z) w =
      (D.auxiliaryPrimeResidueEquiv ((hW w).mp w.prop)).symm (Ideal.Quotient.mk _ z) := by
  simp only [auxiliaryLevelQuotientEquiv, RingEquiv.trans_apply, RingEquiv.piCongrRight_apply,
    Ideal.quotEquivOfEq_mk]
  exact congrArg (D.auxiliaryPrimeResidueEquiv ((hW w).mp w.prop)).symm
    (Ideal.quotientInfRingEquivPiQuotient_mk_apply _ z w)

end TauCeti.OneSidedBound.AdmissibleData
