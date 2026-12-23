/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.TangentFrame
import TauCeti.Analysis.Normed.Algebra.Exponential.Projection

/-!
# Transversality at the identity

A projection onto the tangent space determines a tangent frame by
`TauCeti.exists_isTangentFrame_of_projection`. Near the identity, the only element
`g` of `N` with `π (ρ g - 1) = 0` is the identity.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10, pp. 386–387.
-/

public section

open Set Filter Topology Metric NormedSpace TauCeti
open scoped NNReal

attribute [local instance] TauCeti.normedAlgebraRatOfReal

open Subgroup

namespace TauCeti

variable {G R : Type*} [Group G] [TopologicalSpace G]
  [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {ρ : G →* Rˣ} (hρ : IsClosedEmbedding ρ) {N : Subgroup G} (hN : IsClosed (N : Set G))
  (π : R →ₗ[ℝ] linearTangent ρ N)
  (hπ : π.comp (linearTangent ρ N).subtype = LinearMap.id)

include hρ hN hπ in
/-- Near the identity the transverse slice meets the subgroup only
at the identity. -/
theorem eventually_eq_one_of_mem_of_apply_sub_one_eq_zero :
    ∀ᶠ g in 𝓝 (1 : G), g ∈ N → π ((ρ g).val - 1) = 0 → g = 1 := by
  obtain ⟨k, B, P, h, hp⟩ := exists_isTangentFrame_of_projection hN π hπ
  obtain ⟨r, hr, he⟩ :=
    nhds_basis_closedBall.mem_iff.mp (eventually_eq_zero_of_apply_exp_sub_one_eq_zero h.left_inv)
  have hh : ∀ᶠ b in 𝓝 (1 : N), π ((ρ b.val).val - 1) = 0 → b.val = 1 := by
    filter_upwards [h.image_mem_nhds_one hρ hr] with b hb
    obtain ⟨z, hz, rfl⟩ := hb
    intro hz'
    have hp' := (hp _).mpr hz'
    simp only [h.map_linearExp hρ.injective, TauCeti.expUnit_coe] at hp'
    have he' := he hz hp'
    simp [he', linearExp_zero hρ.injective]
  rw [nhds_subtype] at hh
  filter_upwards [eventually_comap.mp hh] with g hg hn
  exact hg ⟨g, hn⟩ rfl

end TauCeti
