/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.AdicCompletion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Global conjugation-power integrality for residue levels

For a CM field `E`, a finite set `Q` of finite places, a natural number `q` lying in `w.asIdeal`
for every `w ∈ Q`, and a subgroup `J ≤ K₀` whose elements reduce to `1` at every `w ∈ Q`, any
`x ∈ G_f` integral outside `Q ∪ conj Q` admits `n : ℕ` such that `(x * u * x⁻¹) ^ (q ^ n) ∈ K₀`
for every `u ∈ J`
(`TauCeti.finiteAdelicUnitaryGroup.exists_conj_pow_mem_integralAdelicUnitaryGroup`).
The proof combines the local conjugation-power integrality theorem
`IsDedekindDomain.HeightOneSpectrum.exists_conj_pow_mem_range_map_subtype` over the finitely many
places in `Q` with unitary symmetry `proj_conjPlace_mem_range_iff` on `conj Q` and integrality
away from `Q ∪ conj Q`.

This supplies the conjugation-power hypothesis of
`Subgroup.exists_finset_coverMultiplicity_dvd_pow_of_le` when building finite stage cuts for the
outer variables of theta lift chains.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.exists_conj_pow_mem_integralAdelicUnitaryGroup`: global
  conjugation power integrality for elements integral away from `Q ∪ conj Q`.

## Attribution

Adapted from `New.Data.exists_conj_pow_mem_stdLevel` in `src/New/UpperBound/Seesaw/Cut.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing Matrix NumberField
open NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- **Global conjugation power integrality.** Let `Q` be a finite set of finite places of `E`,
`q : ℕ` a natural number lying in `w.asIdeal` for every `w ∈ Q`, `J ≤ K₀` a subgroup whose elements
reduce to `1` at every `w ∈ Q`, and `x ∈ G_f` integral away from `Q ∪ conj Q`. Then there exists
`n : ℕ` such that `(x * u * x⁻¹) ^ (q ^ n) ∈ K₀` for every `u ∈ J`. -/
theorem exists_conj_pow_mem_integralAdelicUnitaryGroup
    {Q : Finset (HeightOneSpectrum (𝓞 E))} {q : ℕ}
    (hq : ∀ w ∈ Q, (q : 𝓞 E) ∈ w.asIdeal)
    {J : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hJ : J ≤ integralAdelicUnitaryGroup E ι)
    (hJ_res : ∀ u (hu : u ∈ J), ∀ w ∈ Q,
      integralAdelicUnitaryGroup.residueProj E ι w ⟨u, hJ hu⟩ = 1)
    {x : finiteAdelicUnitaryGroup E ι}
    (hx : x ∈ integralOn E ι ((Q : Set (HeightOneSpectrum (𝓞 E))) ∪
      conjPlace ⁻¹' (Q : Set (HeightOneSpectrum (𝓞 E))))ᶜ) :
    ∃ n : ℕ, ∀ u ∈ J, (x * u * x⁻¹) ^ q ^ n ∈ integralAdelicUnitaryGroup E ι := by
  have hex (w : Q) : ∃ n : ℕ, ∀ u ∈ localCongruenceSubgroup E w.val ι,
      (proj E ι w.val x * GeneralLinearGroup.map (w.val.adicCompletionIntegers E).subtype u *
        (proj E ι w.val x)⁻¹) ^ q ^ n ∈
        (GeneralLinearGroup.map (n := ι) (w.val.adicCompletionIntegers E).subtype).range := by
    have hq_loc : (q : w.val.adicCompletionIntegers E) ∈
        maximalIdeal (w.val.adicCompletionIntegers E) := by
      simpa only [Ideal.mem_under, map_natCast] using
        ((w.val.under_maximalIdeal_adicCompletionIntegers (K := E)).symm ▸ hq w.val w.property :
          (q : 𝓞 E) ∈ (maximalIdeal (w.val.adicCompletionIntegers E)).under (𝓞 E))
    exact w.val.exists_conj_pow_mem_range_map_subtype (proj E ι w.val x) hq_loc
  choose m hm using hex
  let n : ℕ := Q.attach.sup m
  refine ⟨n, fun u hu ↦ mem_integralAdelicUnitaryGroup_iff_forall_place.mpr fun w ↦ ?_⟩
  have h_onQ (v : HeightOneSpectrum (𝓞 E)) (hv : v ∈ Q) :
      proj E ι v ((x * u * x⁻¹) ^ q ^ n) ∈
        (GeneralLinearGroup.map (n := ι) (v.adicCompletionIntegers E).subtype).range := by
    have hmn : m ⟨v, hv⟩ ≤ n := Finset.le_sup (f := m) (Finset.mem_attach Q ⟨v, hv⟩)
    have hbase := hm ⟨v, hv⟩ _ (by
      rw [localCongruenceSubgroup, MonoidHom.mem_ker,
        ← integralAdelicUnitaryGroup.residueProj_apply]
      exact hJ_res u hu v hv)
    have hpow : (x * u * x⁻¹) ^ q ^ n =
        ((x * u * x⁻¹) ^ q ^ m ⟨v, hv⟩) ^ q ^ (n - m ⟨v, hv⟩) := by
      rw [← pow_mul, ← pow_add, add_tsub_cancel_of_le hmn]
    rw [hpow, map_pow]
    refine Subgroup.pow_mem _ ?_ _
    simpa only [map_pow, map_mul, map_inv, integralAdelicUnitaryGroup.map_subtype_integralProj]
      using hbase
  by_cases hw : w ∈ (Q : Set (HeightOneSpectrum (𝓞 E))) ∪
      conjPlace ⁻¹' (Q : Set (HeightOneSpectrum (𝓞 E)))
  · exact hw.elim (h_onQ w) fun h ↦ (proj_conjPlace_mem_range_iff _ w).mp (h_onQ w.conjPlace h)
  · have hxw := mem_integralOn_iff.mp hx w hw
    have huw := mem_integralAdelicUnitaryGroup_iff_forall_place.mp (hJ hu) w
    rw [map_pow, map_mul, map_mul, map_inv]
    exact Subgroup.pow_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hxw huw)
      (Subgroup.inv_mem _ hxw)) _

end TauCeti.finiteAdelicUnitaryGroup
