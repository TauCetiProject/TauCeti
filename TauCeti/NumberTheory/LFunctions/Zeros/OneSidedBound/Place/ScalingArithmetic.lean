/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.RamificationInertia.Splitting
import TauCeti.RingTheory.RamificationInertia.ConjugateFactors

/-!
# Prime factorization of the theta-lift level factor

The selected factor `πN` of the split rational prime `N` generates the product of its selected
prime ideals, with no repetitions. The selected places exclude their conjugates and the
auxiliary level primes. Consequently row congruences modulo `(πN)` need only residue-field
tests, and a scaling supported on one conjugate pair affects only one of those tests.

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

private theorem intValuation_levelFactor_pair {w : HeightOneSpectrum (𝓞 E)}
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
  have hconj : w.intValuation (ringOfIntegersComplexConj E D.πN) =
      w.conjPlace.intValuation D.πN := by
    rw [← w.valuation_of_algebraMap (K := E), ← w.conjPlace.valuation_of_algebraMap (K := E)]
    exact (congrArg (w.valuation E) (coe_ringOfIntegersComplexConj E D.πN)).trans
      (w.valuation_complexConj (D.πN : E))
  rw [hconj] at h
  exact h.resolve_right fun hn ↦ (HeightOneSpectrum.intValuation_eq_one_iff.mp hn.1)
    (D.mem_levelPrimePlaces_iff.mp hw)

/-- At each selected place the level factor has multiplicity one. -/
theorem intValuation_levelFactor_of_mem {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.levelPrimePlaces) : w.intValuation D.πN = exp (-1 : ℤ) :=
  (D.intValuation_levelFactor_pair hw).1

/-- The conjugate of a selected place is not selected. This also rules out self-conjugate
places among the primes of the level factor. -/
theorem conjPlace_notMem_levelPrimePlaces {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.levelPrimePlaces) : w.conjPlace ∉ D.levelPrimePlaces := fun h ↦
  (HeightOneSpectrum.intValuation_eq_one_iff.mp (D.intValuation_levelFactor_pair hw).2)
    (D.mem_levelPrimePlaces_iff.mp h)

/-- The principal ideal of the level factor is the squarefree product over its selected
places. This is the decomposition used to index its residue-field congruences. -/
theorem prod_levelPrimePlaces_asIdeal :
    ∏ w ∈ D.levelPrimePlaces, w.asIdeal = span {D.πN} := by
  classical
  let I : Ideal (𝓞 E) := span {D.πN}
  have hI : I ≠ 0 := by simpa [I] using D.levelFactor_ne_zero
  let e (w : HeightOneSpectrum (𝓞 E)) := (Associates.mk w.asIdeal).count (Associates.mk I).factors
  have he (w : HeightOneSpectrum (𝓞 E)) : e w ≠ 0 ↔ w ∈ D.levelPrimePlaces := by
    rw [Associates.count_ne_zero_iff_dvd hI w.irreducible, D.mem_levelPrimePlaces_iff,
      Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  calc
    _ = ∏ w ∈ D.levelPrimePlaces, w.asIdeal ^ e w := by
      refine Finset.prod_congr rfl fun w hw ↦ ?_
      have h := (w.intValuation_if_neg D.levelFactor_ne_zero).symm.trans
        (D.intValuation_levelFactor_of_mem hw)
      have h' : e w = 1 := by exact_mod_cast neg_injective (exp_injective h)
      rw [h', pow_one]
    _ = ∏ᶠ w, w.asIdeal ^ e w :=
      (finprod_eq_finsetProd_of_mulSupport_subset _ fun w hw ↦
        (he w).mp fun h ↦ hw (by simp [h])).symm
    _ = _ := Ideal.finprod_heightOneSpectrum_factorization hI

private theorem iInf_levelPrimePlaces_asIdeal :
    (⨅ w : D.levelPrimePlaces, w.val.asIdeal) = span {D.πN} := by
  rw [← D.prod_levelPrimePlaces_asIdeal, prod_eq_iInf_of_pairwise_isCoprime,
    iInf_subtype']
  intro v _ w _ hne
  exact HeightOneSpectrum.isCoprime_of_ne v w hne

/-- Reduction modulo the level factor splits into one copy of `ZMod N` per selected place. -/
noncomputable def levelFactorQuotientEquiv :
    (𝓞 E ⧸ span {D.πN}) ≃+* (D.levelPrimePlaces → ZMod D.N) :=
  (Ideal.quotEquivOfEq D.iInf_levelPrimePlaces_asIdeal.symm).trans
    ((Ideal.quotientInfRingEquivPiQuotient (fun w : D.levelPrimePlaces ↦ w.val.asIdeal)
      (fun v w h ↦ HeightOneSpectrum.isCoprime_of_ne v.val w.val
        (Subtype.val_injective.ne h))).trans
    (RingEquiv.piCongrRight fun w ↦ (D.levelPrimeResidueEquiv w).symm))

/-- The component at a selected place of reduction modulo the level factor is reduction
modulo that place, in its prime-field coordinates. -/
@[simp] theorem levelFactorQuotientEquiv_mk_apply (a : 𝓞 E) (w : D.levelPrimePlaces) :
    D.levelFactorQuotientEquiv (Ideal.Quotient.mk _ a) w =
      (D.levelPrimeResidueEquiv w).symm (Ideal.Quotient.mk _ a) := by
  simp only [levelFactorQuotientEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingEquiv.piCongrRight_apply]
  exact congrArg (D.levelPrimeResidueEquiv w).symm
    (Ideal.quotientInfRingEquivPiQuotient_mk_apply _ a w)

/-- The rational level prime is coprime to the product of the two auxiliary primes. The
former is larger than either auxiliary prime by the level and auxiliary size windows. -/
theorem coprime_levelPrime_auxiliaryPrimes : D.N.Coprime (D.p₀ * D.p₁) := by
  have hb : 1 < D.b := by
    by_contra! h
    have hl := Real.log_nonpos (Nat.cast_nonneg D.b) (by exact_mod_cast h)
    linarith [D.sixty_four_le_log_b]
  have h : D.b ^ 11 < D.N :=
    (pow_lt_pow_right₀ hb (by decide : 11 < 101)).trans_le D.pow_101_le_level
  rw [Nat.coprime_mul_iff_right]
  exact ⟨D.prime_N.coprime_iff_not_dvd.mpr (fun hd ↦
      (D.p₀_mem.2.trans_lt h).not_ge (Nat.le_of_dvd D.prime_p₀.pos hd)),
    D.prime_N.coprime_iff_not_dvd.mpr (fun hd ↦
      (D.p₁_mem.2.trans_lt h).not_ge (Nat.le_of_dvd D.prime_p₁.pos hd))⟩

/-- The actual auxiliary factor, extended to the host, has no common prime factor with the
rational level prime. In particular it is a unit at both places of each scaling pair. -/
theorem isCoprime_levelPrime_auxiliaryFactor : IsCoprime (D.N : 𝓞 E)
    (algebraMap (𝓞 P.baseField) (𝓞 E) D.πM) := by
  have h := IsCoprime.map D.coprime_levelPrime_auxiliaryPrimes.isCoprime (Int.castRingHom (𝓞 E))
  rw [map_natCast, map_natCast, Nat.cast_mul] at h
  apply h.of_isCoprime_of_dvd_right
  refine ⟨algebraMap _ _ (ringOfIntegersComplexConj P.baseField D.πM), ?_⟩
  rw [← map_mul, D.πM_mul_conj, map_mul, map_natCast, map_natCast]

end TauCeti.OneSidedBound.AdmissibleData
