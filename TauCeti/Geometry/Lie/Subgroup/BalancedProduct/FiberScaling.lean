/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.BalancedProduct

import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# Smoothness of fibre scaling on a balanced product `G ×_K Z`

Let `K` be a closed subgroup of a Lie group `G` acting smoothly and linearly on a
finite-dimensional real vector space `Z`. Fibre scaling `[g, z] ↦ [g, t • z]` of the balanced
product `G ×_K Z` (`TauCeti.BalancedProduct.fiberScaling`) is jointly smooth in the point and the
scale, for the manifold structure of `G ×_K Z`
(`TauCeti.BalancedProduct.rightTranslationChartedSpace`):
along the submersion `G × Z → G ×_K Z`, it lifts to `((g, z), t) ↦ (g, t • z)`
(`TauCeti.BalancedProduct.contMDiff_fiberScaling`).

Fibre scaling commutes with the action of `G`, is the identity at `t = 1` and retracts `G ×_K Z`
onto the zero orbit `{[g, 0]}` at `t = 0`, fixing that orbit at all times
(`TauCeti.BalancedProduct.range_fiberScaling_zero`). So `([g, z], t) ↦ [g, t • z]`, `t ∈ [0, 1]`,
is a smooth `G`-equivariant deformation retraction of `G ×_K Z` onto the orbit of `[1, 0]`; it
plays the part of the fibre scaling of a vector bundle, without any vector bundle structure on
`G ×_K Z`. In the Marle–Guillemin–Sternberg local model `G ×_K (𝔪* × V)` of a Hamiltonian action
near an orbit, the homotopy operator of this equivariant retraction produces `G`-invariant
primitives of invariant closed forms vanishing along the zero orbit, with no averaging over `G`,
which need not be compact.
-/

public section

noncomputable section

open Function Set Manifold
open scoped ContDiff Manifold

namespace TauCeti.BalancedProduct

section Smooth

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G} [IsClosed (K : Set G)]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MulAction K Z] [SMulCommClass K ℝ Z]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, Z) ∞ K Z]

/-- **Fibre scaling is smooth** jointly in the point of `G ×_K Z` and the scale. Along the
submersion `((g, z), t) ↦ ([g, z], t)` it lifts to `((g, z), t) ↦ (g, t • z)`, followed by the
projection `G × Z → G ×_K Z`. -/
theorem contMDiff_fiberScaling :
    letI := rightTranslationChartedSpace K Z I 𝓘(ℝ, Z) F
    ContMDiff (𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × Z)).prod 𝓘(ℝ))
      𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × Z)) ∞
      fun p : BalancedProduct K K.RightTranslation Z × ℝ ↦ fiberScaling p.2 p.1 := by
  let _ := rightTranslationChartedSpace K Z I 𝓘(ℝ, Z) F
  have := isManifold_rightTranslation (K := K) (Z := Z) (I := I) (IZ := 𝓘(ℝ, Z)) (F := F)
  have hπ := isSubmersion_quotientMk_rightTranslation (K := K) (Z := Z) (I := I)
    (IZ := 𝓘(ℝ, Z)) (F := F)
  refine ((hπ.prodMap (IsSubmersion.id (I := 𝓘(ℝ)) (M := ℝ))).contMDiff_comp_iff
    (Quotient.mk_surjective.prodMap surjective_id) le_rfl).1 ?_
  -- On representatives, fibre scaling scales the second factor.
  have hcomp : (fun p : BalancedProduct K K.RightTranslation Z × ℝ ↦ fiberScaling p.2 p.1) ∘
      Prod.map (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z))) id =
        Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z)) ∘
          fun p : (K.RightTranslation × Z) × ℝ ↦ (p.1.1, p.2 • p.1.2) :=
    funext fun p ↦ by
      change fiberScaling p.2 (Quotient.mk _ p.1) = Quotient.mk _ (p.1.1, p.2 • p.1.2)
      rw [quotientMk_eq_mk_toRightTranslation p.1, fiberScaling_mk,
        quotientMk_eq_mk_toRightTranslation (p.1.1, p.2 • p.1.2)]
  rw [hcomp]
  exact hπ.contMDiff.comp (contMDiff_fst.fst.prodMk (contMDiff_snd.smul contMDiff_fst.snd))

end Smooth

end TauCeti.BalancedProduct
