/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# Integral scalar components of adelic unitary matrices

The conjugate inverse-transpose relation preserves scalar components. Consequently, an
integral adelic unitary matrix supported on one split pair and scalar at one of its places
is central, and can be written as the split-place embedding of an integral scalar matrix
in either local coordinate.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField NumberField.IsCMField

namespace TauCeti.integralAdelicUnitaryGroup

open finiteAdelicUnitaryGroup

/-- For an integral unitary matrix, a scalar component remains scalar at the conjugate
place, where the component is the conjugate inverse transpose. -/
theorem integralProj_conjPlace_mem_center {E ι : Type*} [Field E] [NumberField E] [IsCMField E]
    [Fintype ι] [DecidableEq ι] {w : HeightOneSpectrum (𝓞 E)}
    {z : integralAdelicUnitaryGroup E ι}
    (hz : integralProj E ι w z ∈ Subgroup.center (GL ι (w.adicCompletionIntegers E))) :
    integralProj E ι w.conjPlace z ∈
      Subgroup.center (GL ι (w.conjPlace.adicCompletionIntegers E)) := by
  let c := (adicCompletionCongr w w.conjPlace (complexConj E).toRingEquiv
    (valuation_conjPlace w)).toRingHom
  let c₀ : w.adicCompletionIntegers E →+* w.conjPlace.adicCompletionIntegers E :=
    (c.comp (w.adicCompletionIntegers E).subtype).codRestrict
      (w.conjPlace.adicCompletionIntegers E).toSubring
      (fun u ↦ (adicCompletionCongr_mem_adicCompletionIntegers_iff _).2 u.property)
  have he : integralProj E ι w.conjPlace z =
      GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map c₀ (integralProj E ι w z)) := by
    apply integralProj_eq_iff.mpr
    rw [proj_conjPlace, ← map_subtype_integralProj]
    refine (congrArg GeneralLinearGroup.inverseTranspose ?_).trans
      (GeneralLinearGroup.map_inverseTranspose (w.conjPlace.adicCompletionIntegers E).subtype
        (GeneralLinearGroup.map c₀ (integralProj E ι w z))).symm
    exact (GeneralLinearGroup.map_comp_apply _ _ _).symm.trans
      (GeneralLinearGroup.map_comp_apply _ _ _)
  rw [he]
  exact Subgroup.map_center_le_center GeneralLinearGroup.inverseTranspose.surjective
    ⟨_, GeneralLinearGroup.map_center_le c₀ hz, rfl⟩

/-- An integral translation supported on one conjugate pair and scalar at one member of
that pair is central in the finite adelic unitary group. -/
theorem coe_mem_center_of_supportedOn_pair {E ι : Type*} [Field E] [NumberField E] [IsCMField E]
    [Fintype ι] [DecidableEq ι] {w : HeightOneSpectrum (𝓞 E)}
    {z : integralAdelicUnitaryGroup E ι}
    (hs : (z : finiteAdelicUnitaryGroup E ι) ∈ supportedOn E ι {w, w.conjPlace})
    (hz : integralProj E ι w z ∈ Subgroup.center (GL ι (w.adicCompletionIntegers E))) :
    (z : finiteAdelicUnitaryGroup E ι) ∈ Subgroup.center (finiteAdelicUnitaryGroup E ι) := by
  have hc (u : HeightOneSpectrum (𝓞 E)) : proj E ι u z ∈
      Subgroup.center (GL ι (u.adicCompletion E)) := by
    rcases eq_or_ne u w with rfl | hu
    · rw [← map_subtype_integralProj]
      exact GeneralLinearGroup.map_center_le _ hz
    rcases eq_or_ne u w.conjPlace with rfl | hu'
    · rw [← map_subtype_integralProj]
      exact GeneralLinearGroup.map_center_le _ (integralProj_conjPlace_mem_center hz)
    rw [mem_supportedOn_iff.mp hs u (by simp [hu, hu'])]
    exact Subgroup.one_mem _
  refine Subgroup.mem_center_iff.mpr fun g ↦ ext_proj fun u ↦ ?_
  simpa only [map_mul] using Subgroup.mem_center_iff.mp (hc u) (proj E ι u g)

/-- An integral translation supported on a split pair whose component at `w` is central
is the split-place embedding at `w` of a scalar matrix with an integral unit parameter. -/
theorem exists_ofSplitPlace_map_scalar_eq {E ι : Type*} [Field E] [NumberField E] [IsCMField E]
    [Fintype ι] [DecidableEq ι] {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    {z : integralAdelicUnitaryGroup E ι}
    (hs : (z : finiteAdelicUnitaryGroup E ι) ∈ supportedOn E ι {w, w.conjPlace})
    (hz : integralProj E ι w z ∈ Subgroup.center (GL ι (w.adicCompletionIntegers E))) :
    ∃ u : (w.adicCompletionIntegers E)ˣ,
      ofSplitPlace E ι w hw (GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype
        (GeneralLinearGroup.scalar ι u)) = (z : finiteAdelicUnitaryGroup E ι) := by
  rw [GeneralLinearGroup.center_eq_range_scalar] at hz
  obtain ⟨u, hu⟩ := hz
  obtain ⟨a, ha⟩ := (Set.ext_iff.mp (range_ofSplitPlace hw) _).2
    (fun q hq hqc ↦ mem_supportedOn_iff.mp hs q (by simp [hq, hqc]))
  refine ⟨u, ?_⟩
  rw [hu, map_subtype_integralProj, ← ha, proj_ofSplitPlace_self]

end TauCeti.integralAdelicUnitaryGroup
