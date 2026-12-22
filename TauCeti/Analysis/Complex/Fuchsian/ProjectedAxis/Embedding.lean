/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.ProjectedAxis

import TauCeti.Algebra.AddCircle
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Embedding a projected hyperbolic axis

If every translate that meets the framed axis comes from a power of its deck element, then an
orbit collision can only shift the real parameter by an integer multiple of the period.
`isEmbedding_projectedAxis` uses this criterion to embed the period circle in the orbit quotient.

## References

The collision argument follows Shuxue Zhuyi's
`HyperbolicSurfaceModel.exists_original_simple_closed_geodesic_of_simple_primitive_deck`
in lean-low-dimensional-topology.
[Original attribution](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/commit/87c21bb4fc1850e4008020b21dc35b8d2e913655)
[Source](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/OriginalSimplePrimitiveGeodesic.lean#L157-L185)
[Apache License 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE)
-/

public section

open Matrix.SpecialLinearGroup (dilation dilation_zpow)
open Topology UpperHalfPlane
open scoped MatrixGroups Pointwise

namespace TauCeti.UpperHalfPlane

variable {Γ : Subgroup PSL(2, ℝ)} {g : Γ} {p : PSL(2, ℝ)} {L : ℝ}

/-- The projected axis of positive period is a topological embedding if every subgroup element
whose translate of the axis meets the axis is an integer power of the deck element. -/
theorem isEmbedding_projectedAxis [DiscreteTopology Γ]
    (h : (g : PSL(2, ℝ)) = p * ↑(dilation L) * p⁻¹) (hL : 0 < L)
    (htranslate : ∀ γ : Γ, (γ • Set.range (geodesicLine p) ∩
      Set.range (geodesicLine p)).Nonempty → γ ∈ Subgroup.zpowers g) :
    IsEmbedding (projectedAxis h) := by
  let : Fact (0 < L) := ⟨hL⟩
  refine ((projectedAxis h).continuous.isClosedEmbedding ?_).isEmbedding
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro s t hst
  change projectedAxis h (s : AddCircle L) = projectedAxis h (t : AddCircle L) at hst
  simp only [projectedAxis_apply] at hst
  obtain ⟨γ, hγ⟩ := MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.mp hst.symm
  have hmeet : (γ • Set.range (geodesicLine p) ∩ Set.range (geodesicLine p)).Nonempty :=
    ⟨geodesicLine p s, Set.mem_smul_set.mpr ⟨geodesicLine p t, Set.mem_range_self t, hγ⟩,
      Set.mem_range_self s⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htranslate γ hmeet)
  have hs : s = (n : ℝ) * L + t := (geodesicLine_injective p) <| by
    rw [← hγ, Subgroup.smul_def, Subgroup.coe_zpow, h, conj_zpow, ← QuotientGroup.mk_zpow,
      dilation_zpow, smul_geodesicLine, inv_mul_cancel_right, geodesicLine_mul_dilation]
  change (s : AddCircle L) = (t : AddCircle L)
  simpa only [hs, add_comm ((n : ℝ) * L) t] using AddCircle.coe_add_int_mul_period L t n

end TauCeti.UpperHalfPlane
