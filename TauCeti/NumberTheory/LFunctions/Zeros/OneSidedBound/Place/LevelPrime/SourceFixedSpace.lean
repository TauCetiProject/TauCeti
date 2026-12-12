/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime.Factorization
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.FreeLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RowLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Scalar
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.FreeLevel
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RowLevel.Scalar

/-!
# Fixed-space dimension for a source-level scaling

A scalar supported on a level-prime conjugate pair returns to the source row level
exactly at multiples of `N - 1`. Adjoining it preserves the auxiliary congruences, so the
resulting level is free. The kernel of one minus scalar translation therefore has dimension
exactly the dimension at the source level divided by `N - 1`.

This is the single-place step of `New.Data.finrank_ker_one_sub_scalingGenerator_le` in
[`New/UpperBound/Size/ShortColumns.lean` of lsernau/grh-lean at `72fead1`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean
-/

public section

open Ideal IsDedekindDomain Matrix Module NumberField NumberField.IsCMField
open scoped NNReal NumberField.AdeleRing

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)

local notation "E" => P.hostField (22 * D.e)

open finiteAdelicUnitaryGroup FiniteAdeleRing

private theorem exists_integralScalar_pow_mem_sourceLevel_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ D.levelPrimePlaces) :
    ∃ z : unitary (integralAdeles (𝓞 E) E),
      integralScalar E ι z ∈ principalUnitaryLevel E ι (span {D.auxiliaryLevelFactor}) ∧
      (∀ v, v ≠ w → v ≠ w.conjPlace → ((z : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) v = 1) ∧
      ∀ n : ℕ, (integralScalar E ι z) ^ n ∈
        rowUnitaryLevel E (span {D.auxiliaryLevelFactor}) (span {D.πN}) i ↔ D.N - 1 ∣ n := by
  classical
  let : Nonempty ι := ⟨i⟩
  have hNc : (D.N : 𝓞 E) ∈ w.conjPlace.asIdeal := by
    rw [w.mem_asIdeal_conjPlace_iff, map_natCast]
    exact D.natCast_levelPrime_mem_of_πN_mem (D.mem_levelPrimePlaces_iff.mp hw)
  have haux {v : HeightOneSpectrum (𝓞 E)} (hN : (D.N : 𝓞 E) ∈ v.asIdeal) :
      v ∉ D.auxiliaryPrimePlaces := by
    intro hv
    have htop := ((isCoprime_span_singleton_iff _ _).mpr
      D.isCoprime_levelPrime_auxiliaryLevelFactor).sup_eq
    have hle : span {(D.N : 𝓞 E)} ⊔ span {D.auxiliaryLevelFactor} ≤ v.asIdeal :=
      sup_le ((span_singleton_le_iff_mem (I := v.asIdeal)).mpr hN)
        ((span_singleton_le_iff_mem (I := v.asIdeal)).mpr (D.mem_auxiliaryPrimePlaces_iff.mp hv))
    exact v.isPrime.ne_top (top_le_iff.mp (htop ▸ hle))
  have hcw : w.conjPlace ∉ D.levelPrimePlaces :=
    fun hc ↦ HeightOneSpectrum.intValuation_eq_one_iff.mp
      (D.intValuation_πN_eq_and_intValuation_conjPlace_πN_eq_one_of_mem hw).2
      (D.mem_levelPrimePlaces_iff.mp hc)
  let S := D.auxiliaryPrimePlaces ∪ D.levelPrimePlaces.erase w
  have hwS : w ∉ S := by
    simp [S, haux (D.natCast_levelPrime_mem_of_πN_mem (D.mem_levelPrimePlaces_iff.mp hw))]
  have hcS : w.conjPlace ∉ S := by
    simp [S, haux hNc, hcw]
  obtain ⟨z, hz, hsupp, hpow⟩ := w.exists_integralScalar_pow_mem_principalUnitaryLevel_iff_dvd
    (ι := ι) (fun h ↦ hcw (h.symm ▸ hw)) S hwS hcS
  have hall := (integralScalar_mem_principalUnitaryLevel_prod_iff z S).mp hz
  have hM : integralScalar E ι z ∈ principalUnitaryLevel E ι (span {D.auxiliaryLevelFactor}) := by
    rw [← D.prod_asIdeal_eq_span_auxiliaryLevelFactor (fun _ ↦ D.mem_auxiliaryPrimePlaces_iff),
      integralScalar_mem_principalUnitaryLevel_prod_iff]
    exact fun v hv ↦ hall v (Finset.mem_union_left _ hv)
  have hrest := (integralScalar_mem_principalUnitaryLevel_prod_iff (ι := ι) z
    (D.levelPrimePlaces.erase w)).mpr (fun v hv ↦ hall v (Finset.mem_union_right _ hv))
  refine ⟨z, hM, hsupp, fun n ↦ ?_⟩
  rw [← map_pow, integralScalar_mem_rowUnitaryLevel_iff]
  simp only [map_pow, and_iff_right (pow_mem hM n), ← D.prod_asIdeal_eq_span_πN]
  have hn := (hpow n).1
  rw [D.absNorm_eq_of_mem_levelPrimePlaces hw] at hn
  simpa only [Finset.cons_eq_insert, Finset.insert_erase hw] using
    (integralScalar_pow_mem_principalUnitaryLevel_cons_iff z (D.levelPrimePlaces.erase w) w
      (Finset.notMem_erase _ _) hrest n).trans hn

-- Use the number-field instance directly to avoid searching through the host's tower of fields.
local instance (n : ℕ) : Algebra.IsIntegral ℚ (P.hostField n) := by
  let : FiniteDimensional ℚ (P.hostField n) := (P.instNumberFieldHostField n).to_finiteDimensional
  exact Algebra.IsIntegral.of_finite ℚ _

/-- At each place of the level factor, there is an integral norm-one scalar supported on that
place and its conjugate, with return period `N - 1` at the source row level. The kernel of one
minus its translation has rank exactly `1 / (N - 1)` of the source-level rank, in multiplicative
form. Both ranks are `Module.finrank`, with the usual zero convention for infinite rank. -/
theorem exists_scalingGenerator_finrank_ker_one_sub_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    {k W : Type*} [CommRing k] [StrongRankCondition k] [AddCommGroup W] [Module k W]
    [Module.Free k W] (ρ : Representation k (infiniteAdelicUnitaryGroup E (1 : ι → ℤˣ)) W)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ D.levelPrimePlaces) :
    let K := rowUnitaryLevel E (span {D.auxiliaryLevelFactor}) (span {D.πN}) i
    let F := V.algebraicModularFormsOfLevel ρ K (1 : K →* k)
    let _ : AddCommGroup ↥F := Submodule.addCommGroup F
    ∃ z : unitary (integralAdeles (𝓞 E) E),
      ∃ hz : integralScalar E ι z ∈ Subgroup.centralizer (K : Set (finiteAdelicUnitaryGroup E ι)),
        (∀ v, v ≠ w → v ≠ w.conjPlace → ((z : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) v = 1) ∧
        (∀ n : ℕ, (integralScalar E ι z) ^ n ∈ K ↔ D.N - 1 ∣ n) ∧
        (D.N - 1) * finrank k (LinearMap.ker
          ((1 : Module.End k ↥F) -
            V.algebraicModularFormsOfLevelCentralizerAction ρ (1 : K →* k) ⟨_, hz⟩)) =
          finrank k F := by
  intro K F _
  obtain ⟨z, hM, hsupp, hpow⟩ := D.exists_integralScalar_pow_mem_sourceLevel_iff i hw
  have hz : integralScalar E ι z ∈ Subgroup.centralizer (K : Set (finiteAdelicUnitaryGroup E ι)) :=
    Subgroup.center_le_centralizer _ (Subgroup.mem_center_iff.mpr fun g ↦
      (commute_integralScalar z g).symm.eq)
  refine ⟨z, hz, hsupp, hpow, ?_⟩
  have hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι)) :=
    (isUnitaryLevel_rowUnitaryLevel i (span_singleton_eq_bot.not.mpr D.auxiliaryLevelFactor_ne_zero)
      (span_singleton_eq_bot.not.mpr D.πN_ne_zero)).isOpen
  obtain ⟨v, hv⟩ := D.auxiliaryPrimePlaces_nonempty
  have hJ : K ⊔ Subgroup.zpowers (integralScalar E ι z) ≤
      principalUnitaryLevel E ι (span {D.auxiliaryLevelFactor}) :=
    sup_le (rowUnitaryLevel_le_principalUnitaryLevel _ _ i) (Subgroup.zpowers_le.mpr hM)
  have hfree := D.mackeySubgroup_eq_bot_of_le_residueLevel_of_mem_auxiliaryPrimePlaces V
    (fun _ : Unit ↦ v) () hv (H := ⊥) (fun a ha ↦ by rw [Subgroup.mem_bot.mp ha, Pi.one_apply])
    (hJ.trans (principalUnitaryLevel_le_residueLevel fun _ ↦
      (span_singleton_le_iff_mem (I := v.asIdeal)).mpr (D.mem_auxiliaryPrimePlaces_iff.mp hv)))
  have hdim := V.period_mul_finrank_fixedSubmodule_algebraicModularFormsOfLevelCentralizerAction
    ρ ⟨_, hz⟩ hK rfl hfree (Nat.sub_ne_zero_of_lt D.prime_N.one_lt) hpow
  rw [← LinearMap.ker_neg, neg_sub, Module.End.one_eq_id, ← LinearMap.fixedSubmodule_eq_ker]
  exact hdim

end TauCeti.OneSidedBound.AdmissibleData
