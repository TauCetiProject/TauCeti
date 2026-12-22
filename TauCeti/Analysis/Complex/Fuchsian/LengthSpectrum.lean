/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.ProperAction
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.TraceSq
public import TauCeti.Topology.MetricSpace.TranslationLength

import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Translation
import TauCeti.MeasureTheory.Group.DirichletDomain.Compact

/-!
# Bounded translation lengths in cocompact Fuchsian groups

`Subgroup.exists_finite_hyperbolic_conj_representatives` gives a finite family of hyperbolic
elements of bounded translation length that meets every conjugacy class with those properties.
A point realizing the translation length can be moved into a compact Dirichlet domain.
The resulting conjugate moves this point into a fixed compact thickening of the domain,
so proper discontinuity gives a finite set of candidates.

The argument using compact orbit representatives is adapted from `LiZhongQC.lengthSpectrum_discrete`
in `lean-low-dimensional-topology`. Original formalization: Copyright 2026 Wu Xiaobin,
released under the Apache License 2.0.
[Source](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/Ch08/S30_ModularGroupDiscontinuity.lean#L1318)
[Original source](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/blob/1c0d5473c020b66ed5106331a38a61536760b9b2/LiZhongQC/Ch08/S30_ModularGroupDiscontinuity.lean)
[License](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/LICENSE).
-/

public section

open Matrix.ProjectiveSpecialLinearGroup (four_lt_traceSq_mk_iff traceSq traceSq_conj)
open Matrix.SpecialLinearGroup (dist_conj_dilation_smul_smul_I)
open Metric MulAction TauCeti UpperHalfPlane
open scoped MatrixGroups

namespace Subgroup

/-- For a discrete cocompact subgroup `Γ ≤ PSL(2, ℝ)` and a real bound `L`, there is a finite set
of hyperbolic elements of translation length at most `L` that meets every conjugacy class of
such elements in `Γ`. -/
theorem exists_finite_hyperbolic_conj_representatives
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] [CompactSpace (orbitRel.Quotient Γ ℍ)]
    (L : ℝ) :
    ∃ S : Set Γ, S.Finite ∧
      (∀ g ∈ S, 4 < traceSq (g : PSL(2, ℝ)) ∧ translationLength ℍ (g : PSL(2, ℝ)) ≤ L) ∧
      ∀ g : Γ, 4 < traceSq (g : PSL(2, ℝ)) → translationLength ℍ (g : PSL(2, ℝ)) ≤ L →
        ∃ h : Γ, h * g * h⁻¹ ∈ S := by
  let K := dirichletDomain Γ UpperHalfPlane.I
  let B := cthickening L K
  have hK : IsCompact K := isCompact_dirichletDomain_of_compactSpace UpperHalfPlane.I
  have hB : IsCompact B := hK.cthickening
  let T : Set Γ := {g | ((g • ·) '' K ∩ B).Nonempty}
  have hT : T.Finite := ProperlyDiscontinuousSMul.finite_disjoint_inter_image hK hB
  let S : Set Γ := {g ∈ T | 4 < traceSq (g : PSL(2, ℝ)) ∧ translationLength ℍ (g : PSL(2, ℝ)) ≤ L}
  refine ⟨S, hT.subset (fun _ hg ↦ hg.1), fun _ hg ↦ hg.2, ?_⟩
  intro g hg hL
  obtain ⟨z, hz⟩ : ∃ z : ℍ, dist (g • z) z = translationLength ℍ (g : PSL(2, ℝ)) := by
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (g : PSL(2, ℝ))
    rw [← hA] at hg
    obtain ⟨p, hp, heq⟩ :=
      TauCeti.UpperHalfPlane.exists_eq_conj_dilation_translationLength_of_two_lt_abs_trace
        ((four_lt_traceSq_mk_iff A).mp hg)
    refine ⟨p • UpperHalfPlane.I, ?_⟩
    rw [Subgroup.smul_def, ← hA]
    simpa only [← heq, abs_of_pos hp] using
      dist_conj_dilation_smul_smul_I p (translationLength ℍ (A : PSL(2, ℝ)))
  obtain ⟨h, hh⟩ := exists_smul_mem_dirichletDomain (G := Γ) UpperHalfPlane.I z
  let g' := h * g * h⁻¹
  refine ⟨h, ?_⟩
  change g' ∈ T ∧ _
  refine ⟨?_, ?_⟩
  · refine ⟨g' • (h • z), ⟨h • z, hh, rfl⟩, mem_cthickening_of_dist_le _ (h • z) L K hh ?_⟩
    rwa [dist_conj_smul, inv_smul_smul, hz]
  · simpa only [g', Subgroup.coe_mul, Subgroup.coe_inv, traceSq_conj, translationLength_conj]
      using And.intro hg hL

end Subgroup
