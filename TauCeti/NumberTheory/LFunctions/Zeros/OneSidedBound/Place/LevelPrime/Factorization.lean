/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime.Basic
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.Ideal.Squarefree
import TauCeti.RingTheory.RamificationInertia.ConjugateFactors

/-!
# Prime factorization of the theta-lift level factor

The selected factor `πN` of the split rational prime `N` generates the product of its selected
prime ideals, with no repetitions and no conjugate of a selected place. Row congruences
modulo `(πN)` can therefore be tested in the residue fields of the selected places. This
quotient equivalence packages those congruence tests for the Tau Ceti scaling argument.

The placewise scaling argument is motivated by
`New.Data.scalarFin_scalingGenerator_pow_mem_levelX_iff` in `New/UpperBound/Size/ShortColumns.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`).
-/

public section

open Ideal IsDedekindDomain NumberField NumberField.IsCMField WithZero
open scoped NNReal NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)

local notation "E" => P.hostField (22 * D.e)

/-- The level factor has multiplicity one at each selected place and multiplicity zero at its
conjugate. In particular, the conjugate is not selected. -/
theorem intValuation_πN_eq_and_intValuation_conjPlace_πN_eq_one_of_mem {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.levelPrimePlaces) :
    w.intValuation D.πN = exp (-1 : ℤ) ∧ w.conjPlace.intValuation D.πN = 1 := by
  let hOver := D.liesOver_of_mem_levelPrimePlaces hw
  have hN : algebraMap ℤ (𝓞 E) (D.N : ℤ) ≠ 0 := by simpa using D.prime_N.ne_zero
  let : Fact D.N.Prime := ⟨D.prime_N⟩
  have h := w.intValuation_factors_of_mul_eq_algebraMap hN
    (Ideal.one_notMem (span {(D.N : ℤ)}))
    (D.ramificationIdx_levelPrime_eq_one ⟨w.asIdeal, w.isPrime, hOver⟩)
    (by simpa using D.πN_mul_conj)
  let : FiniteDimensional ℚ E := (P.instNumberFieldHostField _).to_finiteDimensional
  let : Algebra.IsIntegral ℚ E := Algebra.IsIntegral.of_finite ℚ E
  have hmap : w.asIdeal = Ideal.map (ringOfIntegersComplexConj E) w.conjPlace.asIdeal := by
    rw [map_ringOfIntegersComplexConj_eq_smul, ← HeightOneSpectrum.asIdeal_conjPlace,
      HeightOneSpectrum.conjPlace_conjPlace]
  have hval := HeightOneSpectrum.intValuation_ringEquiv (ringOfIntegersComplexConj E).toRingEquiv
    hmap D.πN
  rw [AlgEquiv.coe_toRingEquiv] at hval
  rw [hval] at h
  exact h.resolve_right fun hn ↦ (HeightOneSpectrum.intValuation_eq_one_iff.mp hn.1)
    (D.mem_levelPrimePlaces_iff.mp hw)

/-- The conjugate of a selected place does not divide the level factor. -/
theorem conjPlace_notMem_levelPrimePlaces {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.levelPrimePlaces) : w.conjPlace ∉ D.levelPrimePlaces := fun hc ↦
  HeightOneSpectrum.intValuation_eq_one_iff.mp
    (D.intValuation_πN_eq_and_intValuation_conjPlace_πN_eq_one_of_mem hw).2
    (D.mem_levelPrimePlaces_iff.mp hc)

/-- The principal ideal of the level factor is the squarefree product over its selected
places. This is the decomposition used to index its residue-field congruences. -/
theorem prod_asIdeal_eq_span_πN :
    ∏ w ∈ D.levelPrimePlaces, w.asIdeal = span {D.πN} := by
  classical
  let : Fact D.N.Prime := ⟨D.prime_N⟩
  have hun (Q : Ideal (𝓞 E)) [Q.IsPrime] [Q.LiesOver (span {(D.N : ℤ)})] :
      Algebra.IsUnramifiedAt (𝓞 ℚ) Q := by
    rw [← Ideal.ramificationIdx_eq_one_iff, Ideal.ramificationIdx_ringOfIntegers_rat_eq_int]
    exact D.ramificationIdx_levelPrime_eq_one ⟨Q, inferInstance, inferInstance⟩
  have hN : Squarefree (span {(D.N : 𝓞 E)}) := by
    rw [TauCeti.NumberField.span_natCast_eq_prod_primesOverFinset hun,
      TauCeti.NumberField.prod_primesOverFinset_eq_prod_heightOneSpectrumPrimesOverFinset
        (fun (Q : Ideal (𝓞 E)) ↦ Q)]
    exact HeightOneSpectrum.squarefree_prod_asIdeal _
  refine Ideal.prod_asIdeal_eq_of_squarefree _ (hN.squarefree_of_dvd ?_) fun w ↦ ?_
  · rw [Ideal.span_singleton_dvd_span_singleton_iff_dvd, ← D.πN_mul_conj]
    exact dvd_mul_right _ _
  · rw [Ideal.dvd_span_singleton, D.mem_levelPrimePlaces_iff]

/-- Reduction modulo the level factor splits into one copy of `ZMod N` per selected place. -/
noncomputable def levelFactorQuotientEquiv :
    (𝓞 E ⧸ span {D.πN}) ≃+* (D.levelPrimePlaces → ZMod D.N) :=
  (HeightOneSpectrum.quotientEquivPiOfProdEq _ (fun w : D.levelPrimePlaces ↦ w.val) (fun _ ↦ 1)
    (Function.injective_iff_pairwise_ne.mp Subtype.val_injective)
    (by simpa only [pow_one, Finset.prod_coe_sort] using D.prod_asIdeal_eq_span_πN)).trans
    (RingEquiv.piCongrRight fun w ↦ (Ideal.quotEquivOfEq (pow_one _)).trans
      (D.levelPrimeResidueEquiv w).symm)

/-- The component at a selected place of reduction modulo the level factor is reduction
modulo that place, in its prime-field coordinates. -/
@[simp] theorem levelFactorQuotientEquiv_mk_apply (a : 𝓞 E) (w : D.levelPrimePlaces) :
    D.levelFactorQuotientEquiv (Ideal.Quotient.mk _ a) w =
      (D.levelPrimeResidueEquiv w).symm (Ideal.Quotient.mk _ a) := by
  simp only [levelFactorQuotientEquiv, RingEquiv.trans_apply, RingEquiv.piCongrRight_apply,
    HeightOneSpectrum.quotientEquivPiOfProdEq_mk_apply, Ideal.quotEquivOfEq_mk]

end TauCeti.OneSidedBound.AdmissibleData
