/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.Action
import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.Complete
import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.SmoothOrbit
import TauCeti.RepresentationTheory.Continuous.OneParameter.Restriction

/-!
# Difference quotients in the space of smooth vectors

Let `π` be a strongly continuous representation of a Lie group on a Banach space and `X` a finite
family spanning the Lie algebra. For a smooth vector `v` and an element `Y` of the Lie algebra, the
difference quotients `t⁻¹ (π(exp (t Y)) v - v)` converge to `dπ(Y) v` in the topology of
`LieSmoothSpace I π X`, which is given by the norms of all derivatives of `v` along words in `X`.

Each of these derivatives of the difference quotients converges in the Banach space, so the
difference quotients are Cauchy in `LieSmoothSpace I π X`, which is complete.

## Main results

* `ContRepresentation.LieSmoothSpace.tendsto_slope_contRepresentation`: the convergence.
-/

open Filter Topology
open scoped ContDiff Manifold

namespace ContRepresentation.LieSmoothSpace

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V]
  {π : ContRepresentation 𝕜 G V} {ι : Type*} [Fintype ι]
  {X : ι → LeftInvariantDerivation I G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- **Smooth vectors are differentiable for the topology of the smooth vectors.** Let `π` be a
strongly continuous representation on a Banach space and `X` a family spanning the Lie algebra. For
every smooth vector `v` and every `Y` in the Lie algebra, the difference quotients
`t⁻¹ (π(exp (t Y)) v - v)` converge to `dπ(Y) v` for the word seminorms of `X`, not only in the norm
of `V`. -/
public theorem tendsto_slope_contRepresentation (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hX : Submodule.span ℝ (Set.range X) = ⊤) (Y : LeftInvariantDerivation I G)
    (v : LieSmoothSpace I π X) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (contRepresentation I π X hX (lieExp (t • Y)) v - v)) (𝓝[≠] 0)
      (𝓝 (derivative I π X Y (hX ▸ Submodule.mem_top) v)) := by
  have := completeSpace hπ hX
  let s (t : ℝ) : LieSmoothSpace I π X :=
    t⁻¹ • (contRepresentation I π X hX (lieExp (t • Y)) v - v)
  -- Every word derivative of the difference quotients converges in `V`.
  have hs (w : List ι) : ∃ z, Tendsto (fun t ↦ (wordAction I π X w (s t).toSmooth : V)) (𝓝[≠] 0)
      (𝓝 z) := by
    have hd : DifferentiableAt ℝ (fun t : ℝ ↦ (wordAction I π X w
        (contRepresentation I π X hX (lieExp (t • Y)) v).toSmooth : V)) 0 :=
      ((contMDiff_wordAction_contRepresentation_apply hX v w).comp
        (LeftInvariantDerivation.contMDiff_lieExp_smul Y)).contDiff.differentiable (by simp) 0
    refine ⟨_, (hasDerivAt_iff_tendsto_slope_zero.1 hd.hasDerivAt).congr fun t ↦ ?_⟩
    simp [s, LinearMap.map_smul_of_tower]
  -- So they are Cauchy for the topology of the smooth vectors, which is complete.
  have hc : Cauchy (map s (𝓝[≠] 0)) := by
    refine (IsUniformAddGroup.cauchy_map_iff_tendsto _ _).2 ⟨inferInstance,
      tendsto_nhds_of_forall_tendsto_wordAction fun w ↦ ?_⟩
    obtain ⟨z, hz⟩ := hs w
    simpa using (hz.comp tendsto_fst).sub (hz.comp tendsto_snd)
  obtain ⟨z, hz⟩ := CompleteSpace.complete hc
  convert show Tendsto s (𝓝[≠] 0) (𝓝 z) from hz
  refine inclusion_injective (tendsto_nhds_unique ?_
    (((inclusion I π X).continuous.tendsto z).comp hz))
  have h := ((mem_lieSmoothVectors I π).1 v.toSmooth.property).hasDerivAt_lieExp_smul_orbit Y 0
  simpa [Function.comp_def, s] using hasDerivAt_iff_tendsto_slope_zero.1 h

end ContRepresentation.LieSmoothSpace
