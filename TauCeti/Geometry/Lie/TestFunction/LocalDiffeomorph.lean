/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Geometry.Lie.TestFunction.Basic
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Lie.Haar.SmoothDensity
import TauCeti.Geometry.Lie.Interior
import TauCeti.Geometry.Lie.TestFunction.Chart
import TauCeti.Geometry.Lie.TransContinuousLinearEquiv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.Measure.SmoothDensity.LocalDiffeomorph
import TauCeti.Geometry.Manifold.ModelTransport.Interior

/-!
# Test functions on a Lie group from test functions in coordinates

Let `G` be a σ-compact real Lie group with a left Haar measure `μ`, and `Θ : F → G` a smooth map
from a finite-dimensional vector space that is a local diffeomorphism at `x₀`, for instance the
exponential map or a product of one-parameter subgroups at `0`. For a smooth function `φ` on `F`
with compact support near `x₀` there is a test function `a` on `G` with

`∫ a(g) f(g) dμ(g) = ∫ φ(t) f(Θ t) dt` for every continuous `f : G → ℂ`

(`TauCeti.LieTestFunction.exists_forall_integral_mul_eq_of_isLocalDiffeomorphAt`), since Haar
measure has a smooth positive density in the chart `Θ⁻¹`.
-/

public section

open MeasureTheory Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [SigmaCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]

attribute [local instance] ContMDiffMul.boundarylessManifold BoundarylessModel.interiorChartedSpace

/-- **Test functions from coordinates.** Let `Θ : F → G` be a local diffeomorphism at `x₀` from a
finite-dimensional vector space to a σ-compact Lie group with left Haar measure `μ`. There is a
neighbourhood `W` of `x₀` such that for every smooth `φ` with compact support in `W` the image of
`φ(t) dt` under `Θ` is `a μ` for a test function `a` on `G` supported in the image of the support of
`φ`. -/
theorem LieTestFunction.exists_forall_integral_mul_eq_of_isLocalDiffeomorphAt
    (μ : Measure G) [μ.IsHaarMeasure] {Θ : F → G} {x₀ : F}
    (hΘ : IsLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ Θ x₀) :
    ∃ W ∈ 𝓝 x₀, ∀ φ : F → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∃ a : LieTestFunction I G, tsupport a ⊆ Θ '' tsupport φ ∧
        ∀ f : G → ℂ, Continuous f → ∫ g, a g * f g ∂μ = ∫ t, φ t * f (Θ t) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- Transport `G` to a Lie group `N` modelled on `F`.
  let e : E ≃L[ℝ] F := (hΘ.mfderivToContinuousLinearEquiv (by simp)).symm
  have : FiniteDimensional ℝ E := e.symm.toLinearEquiv.finiteDimensional
  let N := BoundarylessModel (I.transContinuousLinearEquiv e) G
  let Φ : G ≃ₘ⟮I, 𝓘(ℝ, F)⟯ N := BoundarylessModel.interiorDiffeomorphOfContinuousLinearEquiv I e ∞
  let ψ : G ≃* N := { Φ.toEquiv with
    map_mul' x y := by
      have hΦ : ⇑Φ = BoundarylessModel.homeomorph (I.transContinuousLinearEquiv e) G :=
        BoundarylessModel.coe_interiorDiffeomorphOfContinuousLinearEquiv I e ∞
      simp only [Equiv.toFun_as_coe, Diffeomorph.coe_toEquiv, hΦ,
        BoundarylessModel.homeomorph_mul] }
  let _ : MeasurableSpace N := borel N
  have : BorelSpace N := ⟨rfl⟩
  have : T2Space N := Φ.toHomeomorph.t2Space
  have : SigmaCompactSpace N := Φ.toHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  have : IsTopologicalGroup N := topologicalGroup_of_lieGroup 𝓘(ℝ, F) ∞
  have : (μ.map Φ).IsHaarMeasure := ψ.isHaarMeasure_map μ Φ.continuous Φ.symm.continuous
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact F N
  obtain ⟨W, hW, h⟩ := (hasSmoothPositiveDensity_of_isHaarMeasure
    (E := F) (μ.map Φ)).exists_forall_integral_mul_eq_of_isLocalDiffeomorphAt
      (hΘ.comp _ _ (Φ.isLocalDiffeomorph _))
  refine ⟨W, hW, fun φ hφ hφc hφs ↦ ?_⟩
  obtain ⟨a, ha, hac, has, hint⟩ := h φ hφ hφc hφs
  refine ⟨LieTestFunction.compDiffeomorph Φ ⟨a, ha, hac⟩, ?_, fun f hf ↦ ?_⟩
  · rw [LieTestFunction.tsupport_compDiffeomorph]
    intro g hg
    obtain ⟨t, ht, htg⟩ := has hg
    exact ⟨t, ht, Φ.injective htg⟩
  · have hm : MeasurableEmbedding Φ := Φ.toHomeomorph.measurableEmbedding
    have := hint (f ∘ Φ.symm) (hf.comp Φ.symm.continuous)
    rw [hm.integral_map] at this
    simpa using this

end TauCeti
