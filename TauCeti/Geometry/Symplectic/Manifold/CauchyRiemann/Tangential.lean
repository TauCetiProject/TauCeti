/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.TangentialLinearization
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
public import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The tangential Cauchy–Riemann identity in manifold charts

On a complex curve, read a vector field in the holomorphic source chart and a
pseudoholomorphic map in the corresponding source and target charts. The
linearization on the induced variation is the differential of the map
applied to the conjugate Wirtinger derivative of the vector field.
-/

public section

open ContinuousLinearMap Filter Set
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

variable {M E H X : Type*}
  [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ∞ M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace X]
  [ChartedSpace H X] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ X]

/-- In a holomorphic chart on a complex curve, the half-normalized
linearization at a pseudoholomorphic map in the direction `du · Y` is the
differential applied to the conjugate Wirtinger derivative of the chart
representative of `Y`. This holds at every point, including critical ones. -/
theorem normalizedCauchyRiemannLinearization_writtenInExtChartAt_tangential
    {J : SmoothAlmostComplexStructure I X} {u : M → X} {x : M}
    {Y : (y : M) → TangentSpace 𝓘(ℝ, ℂ) y}
    (hu : ContMDiffAt 𝓘(ℝ, ℂ) I 2 u x)
    (hY : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent
      (fun y ↦ (Y y : TangentBundle 𝓘(ℝ, ℂ) M)) x)
    (hhol : ∀ᶠ y in 𝓝 x,
      IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ M) J u y)
    (v : ℂ) :
    let c := extChartAt 𝓘(ℝ, ℂ) x x
    let u' := writtenInExtChartAt 𝓘(ℝ, ℂ) I x u
    let a := VectorField.mpullbackWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm Y
      (range 𝓘(ℝ, ℂ))
    normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I) (J.inChart (u x)) u'
        (fun z ↦ fderiv ℝ u' z (a z)) c v =
      mfderiv 𝓘(ℝ, ℂ) I u x (conjWirtingerDeriv a c v) := by
  dsimp only
  have hhol_chart := eventually_cauchyRiemannOperator_writtenInExtChartAt_eq_zero hhol
  have h_chart : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℝ, ℂ) x x),
      cauchyRiemannOperator (lsmul ℝ ℂ Complex.I) (J.inChart (u x))
        (writtenInExtChartAt 𝓘(ℝ, ℂ) I x u) z = 0 := by
    filter_upwards [hhol_chart, extChartAt_target_mem_nhds (I := 𝓘(ℝ, ℂ)) x] with z hz h_mem
    rwa [SmoothAlmostComplexStructure.inChart_ofComplexManifold h_mem] at hz
  have hJ : DifferentiableAt ℝ (J.inChart (u x))
      (writtenInExtChartAt 𝓘(ℝ, ℂ) I x u (extChartAt 𝓘(ℝ, ℂ) x x)) := by
    rw [writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)]
    exact ((J.contDiffOn_inChart (u x)).contDiffAt
      (extChartAt_target_mem_nhds (u x))).differentiableAt (by simp)
  rw [normalizedCauchyRiemannLinearization_fderiv_apply hu.contDiffAt_writtenInExtChartAt
    hY.differentiableAt_mpullbackWithin_extChartAt_symm hJ h_chart,
    (hu.mdifferentiableAt (by norm_num)).fderiv_writtenInExtChartAt]
  -- The chart model is the underlying real normed space of the tangent fibre.
  rfl

end TauCeti
