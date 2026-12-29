/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.GroupAction.LocallyFree.Connection
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree

/-!
# Connection forms on regular levels of moment maps

Let a compact Lie group `G` act smoothly on a σ-compact Hausdorff manifold `M` with a two-form `σ`
and a moment map `μ : M → 𝔤*` for the fundamental vector fields. Where `σ` is nondegenerate, a
regular point of `μ` is exactly a point with trivial isotropy algebra
(`TauCeti.SmoothTwoForm.IsMomentMap.surjective_mfderiv_toContinuousLinearMap_iff`). So `G` acts
locally freely, but possibly not freely, on a level `L = μ⁻¹(c)` of regular points at which `σ` is
nondegenerate, and the connection forms of locally free actions
(`TauCeti.exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg`) apply: `L`
carries a `𝔤`-valued one-form `A` with `A(ξ_L) = -ξ` and `(g • ·)^* A = Ad(g) ∘ A`. This is a
connection form for the principal right action `z · g = g⁻¹ • z` in the convention
`A(ξ^right) = ξ`, the connection form of a `G`-invariant metric
(`Bundle.ContMDiffRiemannianMetric.locallyFreeConnectionForm`). Such forms enter the
Duistermaat–Heckman variation for locally free reduction.

## Main results

The results are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `isotropy_fundamental_eq_bot_of_forall_differential_surjective`: the action is locally free on a
  manifold mapped equivariantly to regular points of a moment map.
* `exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg`: a level of regular
  values on which `σ` is nondegenerate carries a connection form for the locally free action.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section LocallyFree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]
  [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P] [MulAction G P]
  [ContMDiffSMul I I' ∞ G P]

/-- **The action is locally free over regular points of a moment map.** Let `i : P → M` be an
equivariant differentiable map, for instance the inclusion of a level, such that the differential of
the moment map is surjective at every point `i p`. Then the isotropy algebras of `P` are trivial. -/
theorem isotropy_fundamental_eq_bot_of_forall_differential_surjective
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) {i : P → M}
    (hi : MDifferentiable I' J i) (hiG : ∀ (g : G) p, i (g • p) = g • i p)
    (hreg : ∀ p, Function.Surjective (h.differential (i p))) (p : P) :
    (InfinitesimalAction.fundamental I G I' P).isotropy p = ⊥ :=
  le_bot_iff.1 <| (isotropy_fundamental_le_of_map_smul (hi p) (hiG · p)).trans
    (h.isotropy_eq_bot_of_differential_surjective (hreg p)).le

end LocallyFree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **Regular levels carry connection forms.** Let a compact Lie group `G` act smoothly on a
σ-compact Hausdorff manifold `M` with moment map `μ` for a two-form `σ`, and let the level
`L = μ⁻¹(c)` carry a manifold structure for which its inclusion is an equivariant smooth embedding.
If every point of `L` is a regular point of `μ` at which `σ` is nondegenerate, then `G` acts on `L`
with trivial isotropy algebras, and `L` carries a `𝔤`-valued one-form `A` with
`(g • ·)^* A = Ad(g) ∘ A` for every `g ∈ G` and `A(ξ_L) = -ξ` for every `ξ ∈ 𝔤`. -/
theorem exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    {c : Module.Dual ℝ (GroupLieAlgebra I G)} [ChartedSpace H' {x : M // μ x = c}]
    [IsManifold I' ∞ {x : M // μ x = c}] [MulAction G {x : M // μ x = c}]
    [ContMDiffSMul I I' ∞ G {x : M // μ x = c}]
    (hL : Manifold.IsSmoothEmbedding I' J ∞ (Subtype.val : {x : M // μ x = c} → M))
    (hG : ∀ (g : G) (z : {x : M // μ x = c}), ((g • z : {x : M // μ x = c}) : M) = g • (z : M))
    (hreg : ∀ z : {x : M // μ x = c}, IsRegularPoint J 𝓘(ℝ, StrongDual ℝ E)
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) z)
    (hσ : ∀ z : {x : M // μ x = c}, (σ.bilinFormAt z).Nondegenerate) :
    ∃ A : SmoothForm I' {x : M // μ x = c} E 1,
      (∀ g : G, SmoothForm.mpullback (fun z : {x : M // μ x = c} ↦ g • z)
          (ContMDiffSMul.contMDiff_const_smul (I := I) g) A =
        SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A) ∧
      ∀ (z : {x : M // μ x = c}) (ξ : GroupLieAlgebra I G),
        A.val z ![fundamentalVectorField I' ξ z] = -ξ := by
  -- The level is closed, hence σ-compact.
  have : SigmaCompactSpace {x : M // μ x = c} := (h.isClosed_preimage_singleton c).sigmaCompactSpace
  -- The isotropy algebras of the level lie in those of `M`, which vanish at regular points.
  exact TauCeti.exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg <|
    h.isotropy_fundamental_eq_bot_of_forall_differential_surjective
      (hL.contMDiff.mdifferentiable (by simp)) hG fun z ↦
        (h.differential_surjective_iff (hσ z)).2 <|
          (h.surjective_mfderiv_toContinuousLinearMap_iff (hσ z)).1 (isRegularPoint_iff.1 (hreg z))

end IsMomentMap

end SmoothTwoForm

end TauCeti
