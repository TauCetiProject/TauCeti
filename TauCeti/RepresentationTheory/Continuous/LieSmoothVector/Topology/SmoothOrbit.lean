/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Orbit.SmoothWord
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.Action
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.Dual

/-!
# Scalarwise smoothness of lifted orbit maps

Every derived-word coordinate is smooth into the ambient normed space, and
composing a lifted orbit with any continuous real-linear functional gives a
smooth real-valued map. The finite jet factorization uses
`Seminorm.bound_of_continuous` and `exists_extension_norm_eq` through
`exists_comp_wordJet_eq`. Ambient coordinates use
`wordAction_mul_lieSmoothVectorsAction`.

These are weak (scalarwise) smoothness statements only: this file does not prove that the
orbit map itself is smooth into `LieSmoothSpace I π X`. Upgrading them to smoothness of the
orbit would need further input not assumed here: the word-seminorm space is Fréchet by
`ContRepresentation.LieSmoothSpace.completeSpace` when the model is boundaryless
(`[I.Boundaryless]`), `V` is complete, `π` is strongly continuous and `X` spans the Lie algebra,
and then the scalarwise criterion of Kriegl and Michor,
*The Convenient Setting of Global Analysis*,
[§§2.14 and 3.11](https://www.mat.univie.ac.at/~kriegl/Skripten/apbook.pdf), applies.
-/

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

end ContRepresentation.LieSmoothSpace
