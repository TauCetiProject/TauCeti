/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UnitDisc.Manifold
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure

/-!
# Pseudoholomorphic discs as maps of the Riemann surface `𝔻`

A disc in a manifold `X` is given in two ways: as a map `u : ℂ → X` considered on the open unit ball
of `ℂ`, or as a map `σ : 𝔻 → X` of the Riemann surface `𝔻`
(`Complex.UnitDisc.instChartedSpace`). The first form is convenient for differential equations in
the plane, and it is the one in which positive cohomology assignments
(`TauCeti.PositiveCohomologyAssignment`) speak of pseudoholomorphic discs; the second is the one to
which statements about maps of Riemann surfaces apply. This file passes from the first to the
second: if `u` is `Cⁿ`, or pseudoholomorphic, on the unit ball, so is its restriction to `𝔻`.

## Main results

* `ContMDiffOn.contMDiff_unitDisc`: the restriction to `𝔻` of a map `Cⁿ` on the unit ball is `Cⁿ`.
* `TauCeti.IsPseudoholomorphicOn.isPseudoholomorphic_unitDisc`: the restriction to `𝔻` of a map
  pseudoholomorphic on the unit ball is pseudoholomorphic.
-/

public section

open Metric Set
open scoped Complex.UnitDisc ContDiff Manifold TauCeti.ComplexManifold

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] {u : ℂ → X} {σ : 𝔻 → X}

/-- **A `Cⁿ` disc as a map of `𝔻`.** A map which is `Cⁿ` on the open unit ball of `ℂ` restricts to a
`Cⁿ` map of the real smooth surface underlying `𝔻`. -/
theorem ContMDiffOn.contMDiff_unitDisc {n : ℕ∞ω}
    (h : ContMDiffOn 𝓘(ℝ, ℂ) I n u (ball 0 1)) (hu : ∀ z : 𝔻, u z = σ z) :
    ContMDiff 𝓘(ℝ, ℂ) I n σ := by
  obtain rfl : u ∘ ((↑) : 𝔻 → ℂ) = σ := funext hu
  exact h.comp_contMDiff (contMDiff_isOpenEmbedding Complex.UnitDisc.isOpenEmbedding_coe)
    fun z ↦ mem_ball_zero_iff.2 z.norm_lt_one

namespace TauCeti

open SmoothAlmostComplexStructure

variable [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}

/-- **A pseudoholomorphic disc as a map of the Riemann surface `𝔻`.** A map which is
pseudoholomorphic on the open unit ball of `ℂ`, for multiplication by `i`, restricts to a
pseudoholomorphic map of the Riemann surface `𝔻`. -/
theorem IsPseudoholomorphicOn.isPseudoholomorphic_unitDisc
    (h : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 1)) (hu : ∀ z : 𝔻, u z = σ z) :
    IsPseudoholomorphic (ofComplexManifold ℂ 𝔻) J σ := by
  obtain rfl : u ∘ ((↑) : 𝔻 → ℂ) = σ := funext hu
  refine isPseudoholomorphic_iff.2 fun z ↦ ?_
  have hz : (z : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 z.norm_lt_one
  -- The inclusion of `𝔻` into `ℂ` is the chart at `z`.
  have hcoe := isPseudoholomorphicAt_chartAt (E := ℂ) (mem_chart_source ℂ z)
  rw [Complex.UnitDisc.isOpenEmbedding_coe.singletonChartedSpace_chartAt_eq] at hcoe
  exact ((isPseudoholomorphicOn_iff.1 h z hz).isPseudoholomorphicAt_of_mem_nhds
    (isOpen_ball.mem_nhds hz)).comp hcoe

end TauCeti
