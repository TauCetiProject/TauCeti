/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Length
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup

import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Translation
import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup.Dilation
import TauCeti.Topology.Algebra.Order.Archimedean

/-!
# Signed dilation periods of a subgroup of `PSL(2, ℝ)`

`Subgroup.dilationPeriods Γ p` is the additive subgroup of signed shifts whose dilations
in the frame `p` belong to `Γ`. The theorem `Subgroup.mem_dilationPeriods` characterizes
membership by the conjugated dilation. When `Γ` is discrete, its periods in every frame
are discrete (`Subgroup.discreteTopology_dilationPeriods`). A hyperbolic element of a discrete
subgroup has a frame in which its translation length is a positive period, and there is a least
positive period in that frame (`Subgroup.exists_isLeast_pos_dilationPeriods_of_two_lt_abs_trace`).
-/

public section

open Matrix.ProjectiveSpecialLinearGroup (continuous_dilationHom dilationHom dilationHom_apply)
open Matrix.SpecialLinearGroup (dilation)
open TauCeti (translationLength)
open TauCeti.UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane

namespace Subgroup

variable {Γ : Subgroup PSL(2, ℝ)}

/-- The signed shifts whose dilations in the frame `p` belong to `Γ`. -/
noncomputable def dilationPeriods (Γ : Subgroup PSL(2, ℝ)) (p : PSL(2, ℝ)) : AddSubgroup ℝ :=
  (Γ.comap (MulAut.conj p).toMonoidHom).toAddSubgroup.comap dilationHom.toAdditiveRight

/-- A shift is a period exactly when the corresponding conjugated dilation belongs to `Γ`. -/
@[simp]
theorem mem_dilationPeriods {p : PSL(2, ℝ)} {s : ℝ} :
    s ∈ dilationPeriods Γ p ↔ p * (↑(dilation s) : PSL(2, ℝ)) * p⁻¹ ∈ Γ := by
  simp [dilationPeriods, MulAut.conj_apply]

/-- The dilation periods of a discrete subgroup are discrete in every frame. -/
instance discreteTopology_dilationPeriods [DiscreteTopology Γ] (p : PSL(2, ℝ)) :
    DiscreteTopology (dilationPeriods Γ p) := by
  have hcarrier : (dilationPeriods Γ p : Set ℝ) =
      (fun s : ℝ ↦ p * ↑(dilation s) * p⁻¹) ⁻¹' (Γ : Set PSL(2, ℝ)) := by
    ext s
    simp only [Set.mem_preimage, SetLike.mem_coe, mem_dilationPeriods]
  rw [← SetLike.isDiscrete_iff_discreteTopology, hcarrier, isDiscrete_iff_discreteTopology]
  refine DiscreteTopology.preimage_of_continuous_injective (Γ : Set PSL(2, ℝ)) ?_
    (conj_dilation_injective p)
  simpa only [Function.comp_def, dilationHom_apply, toAdd_ofAdd] using
    (IsTopologicalGroup.continuous_conj p).comp continuous_dilationHom

/-- A hyperbolic element in a discrete subgroup has a frame in which its positive translation
length is a dilation period, and the frame has a least positive dilation period. -/
theorem exists_isLeast_pos_dilationPeriods_of_two_lt_abs_trace [DiscreteTopology Γ]
    {A : SL(2, ℝ)} (hA : (A : PSL(2, ℝ)) ∈ Γ) (htr : 2 < |(A : Matrix (Fin 2) (Fin 2) ℝ).trace|) :
    ∃ (p : PSL(2, ℝ)) (ℓ : ℝ),
      0 < translationLength ℍ (A : PSL(2, ℝ)) ∧
      (A : PSL(2, ℝ)) = p * ↑(dilation (translationLength ℍ (A : PSL(2, ℝ)))) * p⁻¹ ∧
      translationLength ℍ (A : PSL(2, ℝ)) ∈ dilationPeriods Γ p ∧
      IsLeast {u : ℝ | u ∈ dilationPeriods Γ p ∧ 0 < u} ℓ := by
  obtain ⟨p, hs, hconj⟩ := exists_eq_conj_dilation_translationLength_of_two_lt_abs_trace htr
  have hs_mem : translationLength ℍ (A : PSL(2, ℝ)) ∈ dilationPeriods Γ p := by
    rwa [mem_dilationPeriods, ← hconj]
  have hperiods : dilationPeriods Γ p ≠ ⊥ := fun h ↦ hs.ne'
    ((AddSubgroup.eq_bot_iff_forall _).mp h _ hs_mem)
  obtain ⟨ℓ, hℓ⟩ := AddSubgroup.exists_isLeast_pos_of_discreteTopology hperiods
  exact ⟨p, ℓ, hs, hconj, hs_mem, hℓ⟩

end Subgroup
