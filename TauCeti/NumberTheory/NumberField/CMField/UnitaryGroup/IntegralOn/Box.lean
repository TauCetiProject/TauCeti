/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Basic

/-!
# Levels at a set of places preserve the box

Let `E` be a CM field, `G_f = U(1_n)(𝔸_f)` its finite adelic unitary group and `S` a set of finite
places. An element `g ∈ G_f` with `g_w ∈ GL_n(𝒪_w)` at every place `w ∈ S` (that is, `g` in the
level `K_S`, `TauCeti.finiteAdelicUnitaryGroup.integralOn E ι S`) preserves the box `B_S` of the
vectors integral at the places of `S`. Membership in `B_S` only sees the places of `S ∪ conj S`,
where `g` acts as an element of `K₀ ⊆ GL_n(Ô)`, and `GL_n(Ô)` preserves `B_S`
(`Matrix.GeneralLinearGroup.map_mulVec_mem_integralBox_iff`).

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.smul_mem_integralBox_iff_of_mem_integralOn`: for `g ∈ K_S`,
  `g x ∈ B_S ↔ x ∈ B_S`.

## Attribution

Adapted from `New.Gf.mulVec_mem_integralBox` in
`grh/src/Lib/Weil/Construction/VacuumProjections.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f`, Apache 2.0, Copyright 2026 Anthropic,
PBC), with the integrality of `g` required only at the places of `S`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum Matrix
  NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- An element `g ∈ G_f` with `g_w ∈ GL_n(𝒪_w)` at every place `w ∈ S` preserves the box `B_S` of
the vectors integral at the places of `S`: `g x ∈ B_S ↔ x ∈ B_S`. -/
@[simp]
theorem smul_mem_integralBox_iff_of_mem_integralOn {S : Set (HeightOneSpectrum (𝓞 E))}
    {g : finiteAdelicUnitaryGroup E ι} (hg : g ∈ integralOn E ι S) {x : ι → 𝔸ᶠ[E]} :
    g • x ∈ integralBox S ↔ x ∈ integralBox S := by
  obtain ⟨k, hk, hmove⟩ := exists_mem_smul_projectPlaces_eq_of_mem_integralOn hg
  obtain ⟨m, hm⟩ := mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.1 hk
  -- Membership in `B_S` only sees the places of `S ⊆ S ∪ conj S`, where `g` acts as `k ∈ K₀`.
  have hbox (y : ι → 𝔸ᶠ[E]) :
      y ∈ integralBox S ↔ projectPlaces (S ∪ conjPlace ⁻¹' S) y ∈ integralBox S := by
    rw [projectPlaces_mem_integralBox_iff_mem_integralBox_inter,
      Set.inter_eq_right.2 Set.subset_union_left]
  have hcomm : projectPlaces (S ∪ conjPlace ⁻¹' S) (g • x) =
      g • projectPlaces (S ∪ conjPlace ⁻¹' S) x := by
    simp only [projectPlaces_eq_smul, Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec,
      mulVec_smul]
  rw [hbox, hcomm, hmove, ← hbox, Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec, ← hm,
    FiniteAdeleRing.coe_integralGL, GeneralLinearGroup.map_mulVec_mem_integralBox_iff]

end TauCeti.finiteAdelicUnitaryGroup
