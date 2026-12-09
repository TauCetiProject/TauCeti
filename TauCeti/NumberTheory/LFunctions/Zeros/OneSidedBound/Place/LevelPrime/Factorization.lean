/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime.Basic
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.RingTheory.DedekindDomain.Factorization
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
theorem intValuation_levelFactor_pair_of_mem {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.levelPrimePlaces) :
    w.intValuation D.πN = exp (-1 : ℤ) ∧ w.conjPlace.intValuation D.πN = 1 := by
  let : w.asIdeal.LiesOver (span {(D.N : ℤ)}) := D.liesOver_of_mem_levelPrimePlaces hw
  have hN : algebraMap ℤ (𝓞 E) (D.N : ℤ) ≠ 0 := by simpa using D.prime_N.ne_zero
  have he := w.asIdeal.ramificationIdx_eq_one_of_ncard_primesOver_int_eq_finrank _
    D.ncard_primesOver_levelPrime
  have h := w.intValuation_factors_of_mul_eq_algebraMap hN D.one_notMem_span_levelPrime he
    (by simpa using D.πN_mul_conj)
  rw [w.intValuation_ringOfIntegersComplexConj] at h
  exact h.resolve_right fun hn ↦ (HeightOneSpectrum.intValuation_eq_one_iff.mp hn.1)
    (D.mem_levelPrimePlaces_iff.mp hw)

/-- The principal ideal of the level factor is the squarefree product over its selected
places. This is the decomposition used to index its residue-field congruences. -/
theorem prod_levelPrimePlaces_asIdeal :
    ∏ w ∈ D.levelPrimePlaces, w.asIdeal = span {D.πN} := by
  classical
  have hI : (span {D.πN} : Ideal (𝓞 E)) ≠ 0 := by simpa using D.levelFactor_ne_zero
  have hS (w : HeightOneSpectrum (𝓞 E)) : w ∈ D.levelPrimePlaces ↔ w.asIdeal ∣ span {D.πN} := by
    rw [D.mem_levelPrimePlaces_iff, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  obtain ⟨e, he, hprod⟩ := Ideal.exists_prod_asIdeal_pow_eq hI hS
  rw [← hprod]
  refine Finset.prod_congr rfl fun w hw ↦ ?_
  have hdvd : w.asIdeal ^ e w ∣ span {D.πN} :=
    hprod ▸ Finset.dvd_prod_of_mem (fun v ↦ v.asIdeal ^ e v) hw
  have hval := (w.intValuation_le_pow_iff_dvd D.πN (e w)).mpr hdvd
  rw [(D.intValuation_levelFactor_pair_of_mem hw).1, exp_le_exp, neg_le_neg_iff] at hval
  have h : e w = 1 := by have := he w hw; omega
  rw [h, pow_one]

/-- Reduction modulo the level factor splits into one copy of `ZMod N` per selected place. -/
noncomputable def levelFactorQuotientEquiv :
    (𝓞 E ⧸ span {D.πN}) ≃+* (D.levelPrimePlaces → ZMod D.N) :=
  (quotientEquivPiOfFinsetProdEq (s := D.levelPrimePlaces) _ (·.asIdeal) (fun _ ↦ 1)
    (fun w _ ↦ w.prime) (fun _ _ _ _ h ↦ h ∘ HeightOneSpectrum.ext)
    (by simpa only [pow_one] using D.prod_levelPrimePlaces_asIdeal)).trans
    (RingEquiv.piCongrRight fun w ↦ (Ideal.quotEquivOfEq (pow_one _)).trans
      (D.levelPrimeResidueEquiv w).symm)

/-- The component at a selected place of reduction modulo the level factor is reduction
modulo that place, in its prime-field coordinates. -/
@[simp] theorem levelFactorQuotientEquiv_mk_apply (a : 𝓞 E) (w : D.levelPrimePlaces) :
    D.levelFactorQuotientEquiv (Ideal.Quotient.mk _ a) w =
      (D.levelPrimeResidueEquiv w).symm (Ideal.Quotient.mk _ a) := by
  simp only [levelFactorQuotientEquiv, quotientEquivPiOfFinsetProdEq, quotientEquivPiOfProdEq,
    HeightOneSpectrum.quotientEquivPiOfProdEq, RingEquiv.trans_apply, RingEquiv.piCongrRight_apply,
    Ideal.quotEquivOfEq_mk]
  -- The unfolded CRT carries a `Pairwise` proof that needs default transparency for rewriting.
  erw [Ideal.quotientInfRingEquivPiQuotient_mk_apply, Ideal.quotEquivOfEq_mk]

end TauCeti.OneSidedBound.AdmissibleData
