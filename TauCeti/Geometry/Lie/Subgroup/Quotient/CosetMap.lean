/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import TauCeti.GroupTheory.FixedSubgroup.Coset
import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# Smoothness of the map induced on `G ⧸ K` by an endomorphism

Let `K` be a closed subgroup of a finite-dimensional Lie group `G`, and `σ` a continuous
endomorphism of `G` that maps `K` into itself. The map `[g] ↦ [σ g]` of `G ⧸ K`
(`MonoidHom.cosetMap`) is smooth (`Subgroup.contMDiff_cosetMap`): `σ` is smooth, and smoothness
descends along the submersion `G → G ⧸ K`.
-/

public section

open Manifold TauCeti
open scoped ContDiff Manifold

namespace Subgroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G}

/-- **A continuous endomorphism `σ` of `G` that maps the closed subgroup `K` into itself induces a
smooth map `[g] ↦ [σ g]` of `G ⧸ K`.** -/
theorem contMDiff_cosetMap (hK : IsClosed (K : Set G)) {σ : G →* G} (hσ : Continuous σ)
    (hKσ : K ≤ K.comap σ) :
    letI := quotientChartedSpaceOfIsClosed I hK
    ContMDiff 𝓘(ℝ, QuotientModelSpace I K) 𝓘(ℝ, QuotientModelSpace I K) ∞ (σ.cosetMap hKσ) := by
  let _ := quotientChartedSpaceOfIsClosed I hK
  have := isManifold_quotientOfIsClosed (I := I) hK
  refine ((isSubmersion_quotientMk hK).contMDiff_comp_iff QuotientGroup.mk_surjective le_rfl).1 ?_
  exact ((contMDiff_quotientMk hK).comp
    (Lie.contMDiff_of_continuous_monoidHom (I := I) (I' := I) σ hσ)).congr
      fun g ↦ σ.cosetMap_mk hKσ g

end Subgroup
