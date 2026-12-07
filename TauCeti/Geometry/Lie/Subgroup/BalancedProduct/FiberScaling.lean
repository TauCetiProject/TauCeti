/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.BalancedProduct

import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# Fibre scaling on a balanced product `G ×_K Z` over a linear representation

Let `K` be a subgroup of a group `G` acting linearly on a real vector space `Z`. Scaling the
fibre coordinate,

`[g, z] ↦ [g, t • z]`,

is well defined on the balanced product `G ×_K Z = (G × Z) / K`, `k • (g, z) = (g k⁻¹, k • z)`,
because the action of `K` commutes with scalar multiplication
(`TauCeti.BalancedProduct.fiberScaling`). It commutes with the action `k • [g, z] = [k g, z]` of
`G` (`TauCeti.BalancedProduct.fiberScaling_smul`), it is the identity at `t = 1`, scaling by `t`
and then by `s` is scaling by `s * t` (`TauCeti.BalancedProduct.fiberScaling_fiberScaling`), and
at `t = 0` it retracts `G ×_K Z` onto the zero orbit `{[g, 0]}`, which it fixes at all times. So
`([g, z], t) ↦ [g, t • z]`, `t ∈ [0, 1]`, is a `G`-equivariant deformation retraction of
`G ×_K Z` onto the orbit of `[1, 0]`; for `Z` a vector space it plays the part of the fibre scaling
of a vector bundle, without any vector bundle structure on `G ×_K Z`.

For a Lie group `G`, a closed subgroup `K` acting smoothly on a finite-dimensional `Z`, and the
manifold structure of `G ×_K Z` (`TauCeti.BalancedProduct.rightTranslationChartedSpace`), fibre
scaling is jointly smooth in the point and the scale
(`TauCeti.BalancedProduct.contMDiff_fiberScaling`): along the submersion
`G × Z → G ×_K Z`, it lifts to `((g, z), t) ↦ (g, t • z)`.

In the Marle–Guillemin–Sternberg local model `G ×_K (𝔪* × V)` of a Hamiltonian action near an
orbit, the homotopy operator of this equivariant retraction produces `G`-invariant primitives of
invariant closed forms vanishing along the zero orbit, with no averaging over `G`, which need not
be compact.
-/

public section

noncomputable section

open Function Set Manifold
open scoped ContDiff Manifold

namespace TauCeti.BalancedProduct

section Algebra

variable {G : Type*} [Group G] {K : Subgroup G} {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
  [MulAction K Z] [SMulCommClass K ℝ Z]

/-- **Fibre scaling** `[g, z] ↦ [g, t • z]` of the balanced product `G ×_K Z`, for a real number
`t` and a linear action of `K` on `Z`. It is well defined since `t • (k • z) = k • (t • z)`. -/
def fiberScaling (t : ℝ) :
    BalancedProduct K K.RightTranslation Z → BalancedProduct K K.RightTranslation Z :=
  mapRight (fun z : Z ↦ t • z) fun k z ↦ (smul_comm k t z).symm

/-- Fibre scaling by `t` sends `[g, z]` to `[g, t • z]`. -/
@[simp]
theorem fiberScaling_mk (t : ℝ) (g : G) (z : Z) :
    fiberScaling t (mk K (K.toRightTranslation g) z) = mk K (K.toRightTranslation g) (t • z) :=
  mapRight_mk _ _ _ _

/-- Fibre scaling by `1` is the identity. -/
@[simp]
theorem fiberScaling_one (y : BalancedProduct K K.RightTranslation Z) : fiberScaling 1 y = y :=
  y.induction_on_toRightTranslation fun g z ↦ by simp

/-- Fibre scaling by `t` followed by fibre scaling by `s` is fibre scaling by `s * t`. -/
@[simp]
theorem fiberScaling_fiberScaling (s t : ℝ) (y : BalancedProduct K K.RightTranslation Z) :
    fiberScaling s (fiberScaling t y) = fiberScaling (s * t) y :=
  y.induction_on_toRightTranslation fun g z ↦ by simp [mul_smul]

/-- Fibre scaling by `0` retracts `G ×_K Z` onto the orbit of `[1, 0]`: it sends `[g, z]` to
`g • [1, 0]`. -/
theorem fiberScaling_zero_mk (g : G) (z : Z) :
    fiberScaling 0 (mk K (K.toRightTranslation g) z) = g • mk K (K.toRightTranslation 1) 0 := by
  simp

/-- Fibre scaling fixes the orbit of `[1, 0]` at every scale. -/
theorem fiberScaling_smul_mk_zero (t : ℝ) (g : G) :
    fiberScaling t (g • mk K (K.toRightTranslation 1) (0 : Z)) =
      g • mk K (K.toRightTranslation 1) 0 := by
  simp

/-- Fibre scaling commutes with the action `k • [g, z] = [k g, z]` of `G`. -/
@[simp]
theorem fiberScaling_smul (t : ℝ) (k : G) (y : BalancedProduct K K.RightTranslation Z) :
    fiberScaling t (k • y) = k • fiberScaling t y :=
  y.induction_on_toRightTranslation fun g z ↦ by simp

end Algebra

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
    funext fun p ↦ mapRight_mk _ _ p.1.1 p.1.2
  rw [hcomp]
  exact hπ.contMDiff.comp (contMDiff_fst.fst.prodMk (contMDiff_snd.smul contMDiff_fst.snd))

end Smooth

end TauCeti.BalancedProduct
