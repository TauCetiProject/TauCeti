/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
import TauCeti.NumberTheory.NumberField.CMField.SplitIdele
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal.Residue
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# Scalar translations at split places

A norm-one finite idele gives a central scalar matrix in the finite adelic unitary group.
For a scalar supported at a split pair, the residue order at one place controls exactly
which powers lie in a squarefree principal level containing that place but not its conjugate.
This gives the period used in cyclic norms of right translations of level forms.

The split-place scaling follows `New.Data.scalarFin_scalingGenerator_pow_mem_levelX_iff` in
`New/UpperBound/Size/ShortColumns.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
(revision `72fead102f663d5c7a407964a13dc0cf9d977207`).
-/

public section

open IsDedekindDomain FiniteAdeleRing Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An integral scalar matrix is in the principal level of `I` exactly when its scalar
is congruent to `1` modulo the completed ideal. -/
theorem mem_principalUnitaryLevel_iff_of_eq_integralGL_scalar [Nonempty ι]
    {g : finiteAdelicUnitaryGroup E ι} {a : (integralAdeles (𝓞 E) E)ˣ}
    (hg : (g : GL ι 𝔸ᶠ[E]) = integralGL E ι (GeneralLinearGroup.scalar ι a))
    (I : Ideal (𝓞 E)) :
    g ∈ principalUnitaryLevel E ι I ↔ (a : integralAdeles (𝓞 E) E) - 1 ∈ completedIdeal E I := by
  rw [principalUnitaryLevel_def, Subgroup.mem_subgroupOf, hg,
    Subgroup.mem_map_iff_mem (integralGL_injective E ι),
    GeneralLinearGroup.mem_ker_map_quotientMk_iff]
  simp only [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  refine ⟨fun h ↦ ?_, fun h i j ↦ ?_⟩
  · obtain ⟨i⟩ := ‹Nonempty ι›
    simpa using h i i
  · by_cases hij : i = j
    · subst j
      simpa using h
    · simp [diagonal_apply_ne _ hij, one_apply_ne hij]

end TauCeti

namespace IsDedekindDomain.HeightOneSpectrum

open TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At a split place `w`, there is a central integral scalar matrix whose powers return
to a squarefree principal level avoiding the conjugate of `w` precisely when either the
level also avoids `w` or the exponent is divisible by `Nm(w) - 1`. The same scalar works
for every such level. -/
theorem exists_split_scalar_pow_mem_principal_unitary_level_iff [Nonempty ι]
    (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w) :
    ∃ g : finiteAdelicUnitaryGroup E ι,
      (g : GL ι 𝔸ᶠ[E]) ∈ (GeneralLinearGroup.scalar ι).range ∧
      g ∈ Subgroup.center (finiteAdelicUnitaryGroup E ι) ∧
      g ∈ integralAdelicUnitaryGroup E ι ∧
      ∀ (S : Finset (HeightOneSpectrum (𝓞 E))), w.conjPlace ∉ S → ∀ n : ℕ,
        g ^ n ∈ principalUnitaryLevel E ι (∏ v ∈ S, v.asIdeal) ↔
          w ∉ S ∨ (Ideal.absNorm w.asIdeal - 1) ∣ n := by
  obtain ⟨z, hz, hs, ho⟩ := w.exists_unitary_integral_idele_residue_generator hw
  let u : unitary 𝔸ᶠ[E] := ⟨(z.val : 𝔸ᶠ[E]), mem_unitary_units_iff.mp hz⟩
  have hu : Unitary.toUnits u = z.val := Units.ext rfl
  obtain ⟨a, ha⟩ := (range_units_map_val_eq_integralUnits (𝓞 E) E).ge z.property
  let g : finiteAdelicUnitaryGroup E ι :=
    Subgroup.inclusion (unitaryGroupOf_one (n := ι) (R := 𝔸ᶠ[E])).le
      (unitaryGroupOf.scalarHom (1 : Matrix ι ι 𝔸ᶠ[E]) u)
  have hg : (g : GL ι 𝔸ᶠ[E]) = GeneralLinearGroup.scalar ι (Unitary.toUnits u) := by
    apply Units.ext
    simpa only [g, Subgroup.coe_inclusion, GeneralLinearGroup.coe_scalar, Unitary.val_toUnits_apply]
      using unitaryGroupOf.val_scalarHom (A := (1 : Matrix ι ι 𝔸ᶠ[E])) u
  have hga : (g : GL ι 𝔸ᶠ[E]) = integralGL E ι (GeneralLinearGroup.scalar ι a) := by
    rw [hg, hu, integralGL_def, GeneralLinearGroup.map_scalar, ha]
  refine ⟨g, ⟨Unitary.toUnits u, hg.symm⟩, ?_, ?_, fun S hS n ↦ ?_⟩
  · refine Subgroup.mem_center_iff.mpr fun h ↦ Subtype.ext ?_
    simpa only [Subgroup.coe_mul, hg] using
      (GeneralLinearGroup.scalar_commute (Unitary.toUnits u) (h : GL ι 𝔸ᶠ[E])).symm
  · exact mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.mpr ⟨_, hga.symm⟩
  classical
  have hgn : (↑(g ^ n) : GL ι 𝔸ᶠ[E]) = integralGL E ι (GeneralLinearGroup.scalar ι (a ^ n)) := by
    simp only [Subgroup.coe_pow, hga, map_pow]
  rw [mem_principalUnitaryLevel_iff_of_eq_integralGL_scalar hgn, completedIdeal_prod_eq_iInf E
    (fun v _ v' _ hne ↦ v.isCoprime_of_ne v' hne)]
  have hr (v : HeightOneSpectrum (𝓞 E)) :
      ((a ^ n : (integralAdeles (𝓞 E) E)ˣ) : integralAdeles (𝓞 E) E) - 1 ∈
        completedIdeal E v.asIdeal ↔ v.integralUnitsReduction z ^ n = 1 := by
    rw [v.sub_one_mem_completedIdeal_iff_integralUnitsReduction_eq_one (a ^ n) (z ^ n)
      (by simpa only [map_pow, Subgroup.coe_pow] using congrArg (· ^ n) ha), map_pow]
  simp only [Submodule.mem_iInf, hr]
  constructor
  · intro h
    by_cases hws : w ∈ S
    · exact Or.inr (ho ▸ orderOf_dvd_iff_pow_eq_one.mpr (h w hws))
    · exact Or.inl hws
  · intro h v hv
    rcases eq_or_ne v w with rfl | hvw
    · exact orderOf_dvd_iff_pow_eq_one.mp (ho.symm ▸ h.resolve_left (not_not_intro hv))
    · have hvone := v.integralUnitsReduction_eq_of_unitsProj_eq z 1
        (by simpa only [Subgroup.coe_one] using hs v hvw (ne_of_mem_of_not_mem hv hS))
      simp [hvone]

end IsDedekindDomain.HeightOneSpectrum
