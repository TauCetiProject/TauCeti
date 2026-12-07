/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.AEZeroOff
import TauCeti.Analysis.Sobolev.Local.LogLogExample
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density

/-!
# Unbounded sections in the critical Sobolev space `W^{1,n}(V)`

Let `M` be a manifold without boundary modelled on a real inner product space `E` of finite
dimension `n ≥ 2`, let `V → M` be a real vector bundle with nonzero finite-dimensional model fibre
`F`, and let `A` be a finite bundle atlas, so that `M` is compact. In the critical case `p = n` of
the Sobolev embedding, `W^{1,n}(V)` embeds compactly into `L^q(V)` for every finite `q`, by the
Rellich–Kondrachov theorem (`TauCeti.SobolevSection.exists_isCompactOperator_of_inv_lt_inv_add`,
since `1 / n < 1 / q + 1 / n`). This file shows that this fails for `q = ∞`: for every
`1 ≤ p ≤ n` some element of `W^{1,p}(V)` is not essentially bounded, already in an arbitrarily
small open set read in one chart
(`TauCeti.SobolevSection.exists_not_memLp_top_chartValueL_of_hasExtensionByZero`). So no element of
`W^{0,∞}(V) = L^∞(V)` has the same chart data
(`TauCeti.SobolevSection.not_forall_exists_chartValueL_top_ae_eq_of_hasExtensionByZero`): unlike
the case `p = 1`, `k = n` of `TauCeti.SobolevSection.exists_continuousLinearMap_top_of_finrank_le`,
the critical Sobolev space `W^{1,n}(V)` does not embed into `L^∞(V)`.

The example is the Euclidean function `log log (4 / ‖x‖)`, dilated and translated into a small
ball inside a chart image and cut off there
(`TauCeti.exists_w1p_value_eq_zero_not_memLp_top`). Read in chart `i` and multiplied by a unit
vector of the model fibre, it is the chart reading of an element of `W^{1,p}(V)`
(`TauCeti.SobolevSection.exists_forall_norm_le_and_chartValueL_ae_eq_value`).

Both statements assume that extension by zero from one chart is available at order `1`
(`TauCeti.SobolevSection.HasExtensionByZero`). For smooth bundles over compact Hausdorff smooth
manifolds it is (`TauCeti.SobolevSection.hasExtensionByZero`), which gives the unconditional
statements `TauCeti.SobolevSection.exists_not_memLp_top_chartValueL` and
`TauCeti.SobolevSection.not_forall_exists_chartValueL_top_ae_eq`.

## Main results

* `TauCeti.SobolevSection.exists_not_memLp_top_chartValueL_of_hasExtensionByZero`,
  `TauCeti.SobolevSection.exists_not_memLp_top_chartValueL`: for `p ≤ n`, an element of
  `W^{1,p}(V)` whose reading in a chart is not essentially bounded on a given open set.
* `TauCeti.SobolevSection.not_forall_exists_chartValueL_top_ae_eq_of_hasExtensionByZero`,
  `TauCeti.SobolevSection.not_forall_exists_chartValueL_top_ae_eq`: for `p ≤ n`, `W^{1,p}(V)` is
  not contained in `L^∞(V)`.

## References

* L. C. Evans, *Partial Differential Equations*, §5.6.3 (the example `log log (1 / |x|)` of an
  unbounded `W^{1,n}` function).
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press (2003),
  Theorem 4.12, Part I (in the critical case `mp = n`, the embedding into `L^q` for every finite
  `q`).
-/

public section

noncomputable section

open MeasureTheory Set Metric Module Bundle
open scoped Manifold ContDiff ENNReal Topology

namespace TauCeti

namespace SobolevSection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {A : FiniteBundleAtlas E M F V} {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]

section ExtensionByZero

variable [IsManifold 𝓘(ℝ, E) 1 M]

/-- **An element of `W^{1,p}(V)` unbounded in a chart, for `p ≤ n`.** Let `M` have dimension
`n ≥ 2` and `V` a nonzero model fibre, let `1 ≤ p ≤ n`, and assume extension by zero from one chart
at order `1`. For every nonempty open set `U` inside the image of a chart `i`, some element of
`W^{1,p}(V)` has a chart-`i` reading that is not essentially bounded on `U`. -/
theorem exists_not_memLp_top_chartValueL_of_hasExtensionByZero (hd : 2 ≤ finrank ℝ E)
    (hp : p ≤ finrank ℝ E) (h : HasExtensionByZero A μ p 1) {i : Fin A.n} {U : Set E}
    (hU : IsOpen U) (hUi : U ⊆ A.image i) (hUne : U.Nonempty) :
    ∃ w : SobolevSection A μ p 1,
      ¬ MemLp (A.sectionChartData.chartValueL μ p 1 i w) ∞ (μ.restrict U) := by
  -- A closed ball `K` about a point `y` of `U`, and an unbounded `u ∈ W^{1,p}(E)` vanishing off it.
  obtain ⟨y, hy⟩ := hUne
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU y hy
  have hKU : closedBall y (ε / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hε)).trans hεU
  obtain ⟨u, hu0, hunb⟩ := exists_w1p_value_eq_zero_not_memLp_top (μ := μ) hd hp y (half_pos hε)
  -- Restricted to the chart image and multiplied by a unit vector `b`, it extends by zero.
  let g : Wkp μ (A.image i) p 1 := W1p.restrictL le_top u
  have hgu : Wkp.value 1 g =ᵐ[μ.restrict (A.image i)] W1p.value u := by
    rw [Wkp.value_one]
    exact W1p.value_restrictL_ae le_top u
  obtain ⟨b, hb⟩ := exists_norm_eq F zero_le_one
  obtain ⟨C, -, hC⟩ :=
    exists_forall_norm_le_and_chartValueL_ae_eq_value h isClosed_closedBall (hKU.trans hUi) b
  obtain ⟨w, -, hw⟩ := hC g <| by
    filter_upwards [hgu, ae_restrict_of_ae hu0] with z h₁ h₂ hz
    rw [h₁, h₂ hz]
  refine ⟨w, fun hmem ↦ hunb U (hU.mem_nhds hy) ?_⟩
  -- On `U` the chart reading of `w` is `u • b`, whose norm is that of `u`.
  have hle : ∀ᵐ z ∂μ.restrict U,
      ‖W1p.value u z‖ ≤ ‖A.sectionChartData.chartValueL μ p 1 i w z‖ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hUi hw,
      ae_restrict_of_ae_restrict_of_subset hUi hgu] with z h₁ h₂
    rw [h₁, h₂, norm_smul, hb, mul_one]
  have hmeas : AEStronglyMeasurable (W1p.value u) (μ.restrict U) :=
    (Lp.aestronglyMeasurable (W1p.value u)).mono_measure (Measure.restrict_mono (by simp) le_rfl)
  exact hmem.of_le hmeas hle

/-- **`W^{1,p}(V)` is not contained in `L^∞(V)` for `p ≤ n`.** Let `M` be nonempty of dimension
`n ≥ 2` and `V` a nonzero model fibre, let `1 ≤ p ≤ n`, and assume extension by zero from one chart
at order `1`. Then some element of `W^{1,p}(V)` has the chart data of no element of
`W^{0,∞}(V) = L^∞(V)`. -/
theorem not_forall_exists_chartValueL_top_ae_eq_of_hasExtensionByZero [Nonempty M]
    (hd : 2 ≤ finrank ℝ E) (hp : p ≤ finrank ℝ E) (h : HasExtensionByZero A μ p 1) :
    ¬ ∀ w : SobolevSection A μ p 1, ∃ v : SobolevSection A μ ∞ 0, ∀ i,
      A.sectionChartData.chartValueL μ ∞ 0 i v =ᵐ[μ.restrict (A.image i)]
        A.sectionChartData.chartValueL μ p 1 i w := by
  intro hv
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨i, hi⟩ := A.exists_mem_dom x
  obtain ⟨w, hw⟩ := exists_not_memLp_top_chartValueL_of_hasExtensionByZero hd hp h
    (A.image i).isOpen subset_rfl ⟨_, A.mem_image.2 ⟨x, hi, rfl⟩⟩
  obtain ⟨v, hvw⟩ := hv w
  exact hw ((Lp.memLp _).ae_eq (hvw i))

end ExtensionByZero

section Smooth

variable [IsManifold 𝓘(ℝ, E) ∞ M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] [T2Space M]

/-- **An element of `W^{1,p}(V)` unbounded in a chart, for `p ≤ n`.** On a compact manifold
without boundary of dimension `n ≥ 2`, given by a finite bundle atlas of a Hausdorff smooth
manifold, for a smooth bundle with nonzero model fibre and `1 ≤ p ≤ n`: for every nonempty open set
`U` inside the image of a chart `i`, some element of `W^{1,p}(V)` has a chart-`i` reading that is
not essentially bounded on `U`. -/
theorem exists_not_memLp_top_chartValueL (hd : 2 ≤ finrank ℝ E) (hp : p ≤ finrank ℝ E)
    {i : Fin A.n} {U : Set E} (hU : IsOpen U) (hUi : U ⊆ A.image i) (hUne : U.Nonempty) :
    ∃ w : SobolevSection A μ p 1,
      ¬ MemLp (A.sectionChartData.chartValueL μ p 1 i w) ∞ (μ.restrict U) :=
  exists_not_memLp_top_chartValueL_of_hasExtensionByZero hd hp hasExtensionByZero hU hUi hUne

/-- **`W^{1,p}(V)` is not contained in `L^∞(V)` for `p ≤ n`.** On a nonempty compact manifold
without boundary of dimension `n ≥ 2`, given by a finite bundle atlas of a Hausdorff smooth
manifold, for a smooth bundle with nonzero model fibre and `1 ≤ p ≤ n`, some element of
`W^{1,p}(V)` has the chart data of no element of `W^{0,∞}(V) = L^∞(V)`. -/
theorem not_forall_exists_chartValueL_top_ae_eq [Nonempty M] (hd : 2 ≤ finrank ℝ E)
    (hp : p ≤ finrank ℝ E) :
    ¬ ∀ w : SobolevSection A μ p 1, ∃ v : SobolevSection A μ ∞ 0, ∀ i,
      A.sectionChartData.chartValueL μ ∞ 0 i v =ᵐ[μ.restrict (A.image i)]
        A.sectionChartData.chartValueL μ p 1 i w :=
  not_forall_exists_chartValueL_top_ae_eq_of_hasExtensionByZero hd hp hasExtensionByZero

end Smooth

end SobolevSection

end TauCeti
