/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.ProperAction
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.TraceSq
public import TauCeti.Topology.MetricSpace.TranslationLength

import TauCeti.Topology.MetricSpace.TranslationLength.GeometricAction

/-!
# Bounded translation lengths in cocompact Fuchsian groups

`Subgroup.exists_finite_hyperbolic_conj_representatives_of_translationLength_le` gives a finite
set of hyperbolic elements of bounded translation length that meets every conjugacy class of
such elements. It specializes
`TauCeti.IsGeometricAction.exists_finite_conj_representatives_of_translationLength_le` by
restricting the representatives to hyperbolic elements.
-/

public section

open Matrix.ProjectiveSpecialLinearGroup (traceSq traceSq_conj)
open MulAction TauCeti UpperHalfPlane
open scoped MatrixGroups

namespace Subgroup

/-- For a discrete cocompact subgroup `Γ ≤ PSL(2, ℝ)` and a real bound `L`, there is a finite set
of hyperbolic elements of translation length at most `L` that meets every conjugacy class of
such elements in `Γ`. -/
theorem exists_finite_hyperbolic_conj_representatives_of_translationLength_le
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] [CompactSpace (orbitRel.Quotient Γ ℍ)]
    (L : ℝ) :
    ∃ S : Set Γ, S.Finite ∧
      (∀ g ∈ S, 4 < traceSq (g : PSL(2, ℝ)) ∧ translationLength ℍ (g : PSL(2, ℝ)) ≤ L) ∧
      ∀ g : Γ, 4 < traceSq (g : PSL(2, ℝ)) → translationLength ℍ (g : PSL(2, ℝ)) ≤ L →
        ∃ h : Γ, h * g * h⁻¹ ∈ S := by
  have hΓ : IsGeometricAction Γ ℍ :=
    isGeometricAction_iff_compactSpace_orbitRelQuotient.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨T, hT, hbound, hrep⟩ :=
    hΓ.exists_finite_conj_representatives_of_translationLength_le L
  have hlength (g : Γ) : translationLength ℍ g = translationLength ℍ (g : PSL(2, ℝ)) := by
    simp only [translationLength_def, Subgroup.smul_def]
  refine ⟨{g ∈ T | 4 < traceSq (g : PSL(2, ℝ))}, hT.sep _, ?_, ?_⟩
  · intro g hg
    obtain ⟨hgT, hgTrace⟩ := Set.mem_sep_iff.mp hg
    exact ⟨hgTrace, (hlength g).symm.trans_le (hbound g hgT)⟩
  · intro g hg hL
    obtain ⟨h, hh⟩ := hrep g ((hlength g).trans_le hL)
    refine ⟨h, Set.mem_sep hh ?_⟩
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, traceSq_conj] using hg

end Subgroup
