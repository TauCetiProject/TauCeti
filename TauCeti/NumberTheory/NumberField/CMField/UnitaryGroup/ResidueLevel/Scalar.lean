/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Scalar
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel.Scalar

/-!
# Scalar translations at split residue levels

At a selected split place there is a central scalar supported on the conjugate pair whose
powers return to a residue level exactly at multiples of the residue-field cardinality minus
one, provided the level requires identity at the selected place. The same period applies if
both places of the pair are tested. These periods are used in cyclic norm conditions on
algebraic modular forms.

The split-place scaling and period are those of `New.Data.scalingGenerator` and
`New.Data.scalarFin_scalingGenerator_pow_mem_levelX_iff` in
[grh-lean, `New/UpperBound/Size/ShortColumns.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FiniteAdeleRing
open Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.integralAdelicUnitaryGroup

open finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At a selected split place of a residue level, there is a norm-one integral scalar
supported on the conjugate pair whose powers return to the level exactly at multiples of
`Nm(w j) - 1`, provided the level requires identity at the selected place. -/
theorem exists_scalar_pow_mem_residueLevel_iff [Nonempty ι]
    {σ : Type*} (w : σ → HeightOneSpectrum (𝓞 E)) (j : σ)
    {H : Subgroup (∀ i, GL ι (IsLocalRing.ResidueField ((w i).adicCompletionIntegers E)))}
    (hH : ∀ a ∈ H, a j = 1) (hsplit : (w j).conjPlace ≠ w j) :
    ∃ z : unitary (integralAdeles (𝓞 E) E),
      integralScalar E ι z ∈ supportedOn E ι {w j, (w j).conjPlace} ∧
      ∀ k : ℕ, integralScalar E ι z ^ k ∈ residueLevel E ι w H ↔
        (Ideal.absNorm (w j).asIdeal - 1) ∣ k := by
  obtain ⟨z, _, hs, hz⟩ := (w j).exists_integralScalar_pow_mem_principalUnitaryLevel_iff_dvd
    (ι := ι) hsplit ∅ (Finset.notMem_empty _) (Finset.notMem_empty _)
  have hsupport : integralScalar E ι z ∈ supportedOn E ι {w j, (w j).conjPlace} := by
    apply mem_supportedOn_iff.mpr
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
    rw [proj_eq_map, coe_integralScalar, GeneralLinearGroup.map_scalar, ← map_one
      (GeneralLinearGroup.scalar ι)]
    congr 1
    apply Units.ext
    simpa only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.coe_coe, FiniteAdeleRing.proj_apply,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Subalgebra.val_apply,
      Unitary.val_toUnits_apply, Units.val_one] using
      hs v hv.1 hv.2
  let g : integralAdelicUnitaryGroup E ι := ⟨integralScalar E ι z,
    integralScalar_mem_integralAdelicUnitaryGroup z⟩
  have hres (k : ℕ) : (residueProj E ι (w j) g) ^ k = 1 ↔
      (Ideal.absNorm (w j).asIdeal - 1) ∣ k := by
    let W : Unit → HeightOneSpectrum (𝓞 E) := fun _ ↦ w j
    have hker := ker_residuePi (ι := ι) W (Set.finite_range W)
    have hplaces : (Set.finite_range W).toFinset = {w j} := by
      ext v
      simp [W]
    rw [hplaces, Finset.prod_singleton] at hker
    have hm : g ^ k ∈ (residuePi E ι W).ker ↔ (Ideal.absNorm (w j).asIdeal - 1) ∣ k := by
      rw [hker, Subgroup.mem_subgroupOf, Subgroup.coe_pow]
      simpa only [Finset.cons_empty, Finset.prod_singleton] using (hz k).2
    rw [← map_pow, ← hm, MonoidHom.mem_ker, funext_iff]
    simp only [Pi.one_apply, residuePi_apply, W]
    exact ⟨fun h _ ↦ h, fun h ↦ h ()⟩
  refine ⟨z, hsupport, fun k ↦ ?_⟩
  have hcriterion := pow_mem_residueLevel_iff_orderOf_residueProj_dvd g w j hH (fun i hi hc ↦ by
    have hp := mem_supportedOn_iff.mp hsupport (w i) (by simp [hi, hc])
    have hInt : integralProj E ι (w i) g = 1 := integralProj_eq_iff.mpr (by rw [map_one]; exact hp)
    rw [residueProj_apply, hInt, map_one]) k
  exact hcriterion.trans (orderOf_dvd_iff_pow_eq_one.trans (hres k))

end TauCeti.integralAdelicUnitaryGroup
