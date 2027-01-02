/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Orbit.SmoothWord
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.Action
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.Dual
import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.Complete
import TauCeti.RepresentationTheory.Continuous.OneParameter.Restriction

/-!
# Scalarwise smoothness of lifted orbit maps

Every derived-word coordinate is smooth into the ambient normed space, and
composing a lifted orbit with any continuous real-linear functional gives a
smooth real-valued map. The finite jet factorization uses
`Seminorm.bound_of_continuous` and `exists_extension_norm_eq` through
`exists_comp_wordJet_eq`. Ambient coordinates use
`wordAction_mul_lieSmoothVectorsAction`.

If `V` is complete, the model with corners is boundaryless and `X` spans the Lie algebra, the
difference quotients `t⁻¹ (π(exp (t Y)) v - v)` of a smooth vector `v` converge to `dπ(Y) v` in the
topology of `LieSmoothSpace I π X`
(`ContRepresentation.LieSmoothSpace.tendsto_slope_contRepresentation`).

The other results are weak (scalarwise) smoothness statements only: this file does not prove that
the orbit map itself is smooth into `LieSmoothSpace I π X`. Upgrading them to smoothness of the
orbit would need further input not assumed here: the word-seminorm space is Fréchet by
`ContRepresentation.LieSmoothSpace.completeSpace` when the model is boundaryless
(`[I.Boundaryless]`), `V` is complete, `π` is strongly continuous and `X` spans the Lie algebra,
and then the scalarwise criterion of Kriegl and Michor,
*The Convenient Setting of Global Analysis*,
[§§2.14 and 3.11](https://www.mat.univie.ac.at/~kriegl/Skripten/apbook.pdf), applies.
-/

open Filter Topology
open scoped ContDiff Manifold

namespace ContRepresentation.LieSmoothSpace

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V]
  {π : ContRepresentation 𝕜 G V} {ι : Type*} [Fintype ι]
  {X : ι → LeftInvariantDerivation I G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- A continuous real functional on the word-seminorm space sees a smooth orbit for any
finite family of derivations. -/
public theorem contMDiff_realStrongDual_lieSmoothVectorsAction_apply
    (v : LieSmoothSpace I π X) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    ∀ ℓ : StrongDual ℝ (LieSmoothSpace I π X),
      ContMDiff I 𝓘(ℝ, ℝ) ∞ fun g ↦ ℓ (ofSmooth (lieSmoothVectorsAction I π g v.toSmooth)) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  intro _ ℓ
  obtain ⟨k, L, hL⟩ := exists_comp_wordJet_eq ℓ
  have hj : ContMDiff I 𝓘(ℝ, BoundedWord ι k → V) ∞ fun g ↦
      wordJet (X := X) k (ofSmooth (lieSmoothVectorsAction I π g v.toSmooth)) := by
    refine contMDiff_pi_module_iff.2 fun w ↦ ?_
    simpa only [wordJet_apply] using
      contMDiff_wordAction_lieSmoothVectorsAction_apply X v.toSmooth (List.ofFn w.2)
  refine (L.contDiff.contMDiff.comp hj).congr fun g ↦ ?_
  simpa only [Function.comp_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    LinearMap.restrictScalars_apply] using (LinearMap.congr_fun hL
      (ofSmooth (lieSmoothVectorsAction I π g v.toSmooth))).symm

/-- Every derived-word coordinate of the bundled lifted action is smooth in the ambient space. -/
public theorem contMDiff_wordAction_contRepresentation_apply
    (hX : Submodule.span ℝ (Set.range X) = ⊤) (v : LieSmoothSpace I π X) (w : List ι) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    ContMDiff I 𝓘(ℝ, V) ∞ fun g ↦
      (wordAction I π X w (contRepresentation I π X hX g v).toSmooth : V) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  simpa only [toSmooth_contRepresentation_apply] using
    contMDiff_wordAction_lieSmoothVectorsAction_apply X v.toSmooth w

/-- The orbit of the bundled lifted action is smooth after applying any continuous real
linear functional. -/
public theorem contMDiff_realStrongDual_contRepresentation_apply
    (hX : Submodule.span ℝ (Set.range X) = ⊤) (v : LieSmoothSpace I π X) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    ∀ ℓ : StrongDual ℝ (LieSmoothSpace I π X),
      ContMDiff I 𝓘(ℝ, ℝ) ∞ fun g ↦ ℓ (contRepresentation I π X hX g v) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  intro _ ℓ
  refine (contMDiff_realStrongDual_lieSmoothVectorsAction_apply v ℓ).congr fun g ↦ ?_
  congr 1
  exact LieSmoothSpace.ext (toSmooth_contRepresentation_apply X hX g v)

section Slope

variable [I.Boundaryless] [T2Space G] [CompleteSpace V]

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

end Slope

end ContRepresentation.LieSmoothSpace
