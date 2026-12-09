/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.RamificationInertia.Splitting
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.RamificationInertia.ConjugateFactors

/-!
# Prime factorization of the theta-lift level factor

The selected factor `πN` of the split rational prime `N` generates the product of its selected
prime ideals, with no repetitions and no conjugate of a selected place. Row congruences
modulo `(πN)` can therefore be tested in the residue fields of the selected places. The
auxiliary level factor is coprime to the rational prime `N`.

The arithmetic here is used in `New.Data.scalarFin_scalingGenerator_pow_mem_levelX_iff` in
`New/UpperBound/Size/ShortColumns.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
(revision `72fead102f663d5c7a407964a13dc0cf9d977207`).
-/

public section

open Ideal IsDedekindDomain NumberField NumberField.IsCMField WithZero
open scoped NNReal NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)

local notation "E" => P.hostField (22 * D.e)

private theorem levelFactor_ne_zero : D.πN ≠ 0 := by
  intro h
  have hN : (D.N : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr D.prime_N.ne_zero
  exact hN (by simpa [h] using D.πN_mul_conj.symm)

/-- The level factor has multiplicity one at each selected place and multiplicity zero at its
conjugate. In particular, the conjugate is not selected. -/
theorem intValuation_levelFactor_pair_of_mem {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.levelPrimePlaces) :
    w.intValuation D.πN = exp (-1 : ℤ) ∧ w.conjPlace.intValuation D.πN = 1 := by
  let : w.asIdeal.LiesOver (span {(D.N : ℤ)}) := D.liesOver_of_mem_levelPrimePlaces hw
  have he : w.asIdeal.ramificationIdx ℤ = 1 :=
    (ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
      (span {(D.N : ℤ)}) w.asIdeal (by
        rw [NumberField.RingOfIntegers.rank]
        exact D.ncard_primesOver_levelPrime)).1
  have hN : algebraMap ℤ (𝓞 E) (D.N : ℤ) ≠ 0 := by simpa using D.prime_N.ne_zero
  have h1 : (1 : ℤ) ∉ span {(D.N : ℤ)} := fun h ↦ D.prime_N.not_dvd_one
    (Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp h))
  have h := w.intValuation_factors_of_mul_eq_algebraMap hN h1 he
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
      (D.levelPrimeResidueEquiv w).symm (Ideal.Quotient.mk _ a) := (rfl)

/-- The auxiliary level factor, extended to the host, is coprime to the rational level prime. -/
theorem isCoprime_levelPrime_auxiliaryFactor : IsCoprime (D.N : 𝓞 E)
    (algebraMap (𝓞 P.baseField) (𝓞 E) D.πM) := by
  have h := IsCoprime.map D.coprime_levelPrime_auxiliaryPrimes.isCoprime (Int.castRingHom (𝓞 E))
  rw [map_natCast, map_natCast, Nat.cast_mul] at h
  apply h.of_isCoprime_of_dvd_right
  refine ⟨algebraMap _ _ (ringOfIntegersComplexConj P.baseField D.πM), ?_⟩
  rw [← map_mul, D.πM_mul_conj, map_mul, map_natCast, map_natCast]

end TauCeti.OneSidedBound.AdmissibleData
