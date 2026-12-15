/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.AEZeroOff
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Sobolev.Local.LogLogExample
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.Wkp.Unbounded
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContMDiffSection
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.SectionChartData.Inclusion

/-!
# Unbounded sections in the critical Sobolev spaces of a vector bundle

Let `M` be a manifold without boundary modelled on a real inner product space `E` of finite
dimension `n ≥ 1`, let `V → M` be a real vector bundle with nonzero finite-dimensional model fibre
`F`, and let `A` be a finite bundle atlas, so that `M` is compact. In the critical case `p = n` of
the Sobolev embedding, `W^{1,n}(V)` embeds compactly into `L^q(V)` for every finite `q`, by the
Rellich–Kondrachov theorem (`TauCeti.SobolevSection.exists_isCompactOperator_of_inv_lt_inv_add`,
since `1 / n < 1 / q + 1 / n`). This file shows that this fails for `q = ∞`: if `n ≥ 2`, for every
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

These statements assume that extension by zero from one chart is available at order `1`
(`TauCeti.SobolevSection.HasExtensionByZero`). For smooth bundles over compact Hausdorff smooth
manifolds it is (`TauCeti.SobolevSection.hasExtensionByZero`), which gives the unconditional
statements `TauCeti.SobolevSection.exists_not_memLp_top_chartValueL` and
`TauCeti.SobolevSection.not_forall_exists_chartValueL_top_ae_eq`.

More generally, let `k > l ≥ 0` be integers and `1 < p < ∞` with `(k - l) p = n`. In this
critical case `W^{k,p}(V)` does not embed into `W^{l,∞}(V)`: no bounded operator
`W^{k,p}(V) → W^{l,∞}(V)` keeps the chart data
(`TauCeti.SobolevSection.not_exists_continuousLinearMap_top_of_hasExtensionByZero`). Since an
inclusion of Sobolev sections is automatically bounded, by the closed graph theorem
(`TauCeti.SectionChartData.exists_continuousLinearMap_chartValueL_ae_eq_of_forall_exists`), some
element of `W^{k,p}(V)` has the chart data of no element of `W^{l,∞}(V)`
(`TauCeti.SobolevSection.not_forall_exists_chartValueL_top_ae_eq_of_one_lt_of_hasExtensionByZero`).
The example is the Euclidean one of
`TauCeti.Wkp.exists_seq_norm_ofTestFunctionₗ_le_and_tendsto_norm_iteratedFDeriv`: test functions
supported in a small closed ball inside a chart image, bounded in `W^{k,p}`, whose `l`-th
derivatives at the centre tend to infinity. Extended by zero from the chart and multiplied by a
unit vector of the model fibre, they stay bounded in `W^{k,p}(V)`, while the `W^{l,∞}(V)` norm
bounds the `l`-th derivative of a smooth chart reading at every point of the chart image
(`TauCeti.SectionChartData.norm_iteratedFDeriv_le_of_chartValueL_ae_eq`). Extension by zero at
order `k` again gives the unconditional statements for smooth bundles over compact Hausdorff smooth
manifolds.

## Main results

* `TauCeti.SobolevSection.exists_not_memLp_top_chartValueL_of_hasExtensionByZero`,
  `TauCeti.SobolevSection.exists_not_memLp_top_chartValueL`: for `p ≤ n`, an element of
  `W^{1,p}(V)` whose reading in a chart is not essentially bounded on a given open set.
* `TauCeti.SobolevSection.not_forall_exists_chartValueL_top_ae_eq_of_hasExtensionByZero`,
  `TauCeti.SobolevSection.not_forall_exists_chartValueL_top_ae_eq`: for `p ≤ n`, `W^{1,p}(V)` is
  not contained in `L^∞(V)`.
* `TauCeti.SobolevSection.not_exists_continuousLinearMap_top_of_hasExtensionByZero`,
  `TauCeti.SobolevSection.not_exists_continuousLinearMap_top`: for `1 < p` and `(k - l) p = n`, no
  bounded operator `W^{k,p}(V) → W^{l,∞}(V)` keeps the chart data.
* `TauCeti.SobolevSection.not_forall_exists_chartValueL_top_ae_eq_of_one_lt_of_hasExtensionByZero`,
  `TauCeti.SobolevSection.not_forall_exists_chartValueL_top_ae_eq_of_one_lt`: for `1 < p` and
  `(k - l) p = n`, `W^{k,p}(V)` is not contained in `W^{l,∞}(V)`.

## References

* L. C. Evans, *Partial Differential Equations*, §5.6.3 (the example `log log (1 / |x|)` of an
  unbounded `W^{1,n}` function).
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press (2003),
  Theorem 4.12, Part I (in the critical case `mp = n`, the embedding into `L^q` for every finite
  `q`, and the failure of the embedding into `L^∞` for `p > 1`).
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

/-- **No `W^{l,∞}` bound in the critical case.** Let `M` be nonempty of dimension `n ≥ 1` and `V`
a nonzero model fibre, let `1 < p` and `k, l` with `(k - l) p = n`, and assume extension by zero
from one chart at order `k`. Then no bounded operator `W^{k,p}(V) → W^{l,∞}(V)` keeps the chart
data. -/
theorem not_exists_continuousLinearMap_top_of_hasExtensionByZero [Nonempty M] [Nontrivial E]
    (hp : 1 < p) {k l : ℕ} (hkl : ((k : ℝ) - l) * p.toReal = finrank ℝ E)
    (h : HasExtensionByZero A μ p k) :
    ¬ ∃ T : SobolevSection A μ p k →L[ℝ] SobolevSection A μ ∞ l, ∀ w i,
      A.sectionChartData.chartValueL μ ∞ l i (T w) =ᵐ[μ.restrict (A.image i)]
        A.sectionChartData.chartValueL μ p k i w := by
  rintro ⟨T, hT⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨i, hi⟩ := A.exists_mem_dom x
  obtain ⟨y, hy⟩ : (A.image i : Set E).Nonempty := ⟨_, A.mem_image.2 ⟨x, hi, rfl⟩⟩
  -- Test functions supported in a closed ball `K ⊆ A.image i` about `y`, bounded in `W^{k,p}`,
  -- with `l`-th derivatives at `y` tending to infinity.
  obtain ⟨ε, hε, hεi⟩ := Metric.isOpen_iff.1 (A.image i).isOpen y hy
  have hKi : closedBall y (ε / 2) ⊆ A.image i :=
    (closedBall_subset_ball (half_lt_self hε)).trans hεi
  obtain ⟨u, B, hu, huB, htend⟩ :=
    Wkp.exists_seq_norm_ofTestFunctionₗ_le_and_tendsto_norm_iteratedFDeriv (mu := μ) (l := l) hy
      (closedBall_mem_nhds y (half_pos hε)) hp hkl
  -- Times a unit vector `b`, they extend by zero to elements of `W^{k,p}(V)` bounded by `C B`.
  obtain ⟨b, hb⟩ := exists_norm_eq F zero_le_one
  obtain ⟨C, hC0, hC⟩ := exists_forall_norm_le_and_chartValueL_ae_eq h isClosed_closedBall hKi b
  set D := ∑ j, ‖finBasis ℝ F j‖
  obtain ⟨N, hN⟩ := (htend.eventually_gt_atTop (D * (‖T‖ * (C * B)))).exists
  obtain ⟨w, hw, hwu⟩ := hC (u N) (hu N)
  -- The `W^{l,∞}` norm of `T w` bounds the `l`-th derivative at `y` of its chart reading `u N • b`.
  have hcd : ContDiff ℝ l (u N) := (u N).contDiff.of_le (by exact_mod_cast le_top)
  have hle := SectionChartData.norm_iteratedFDeriv_le_of_chartValueL_ae_eq μ
    (h := fun z ↦ u N z • b) (hcd.smul contDiff_const).contDiffOn ((hT w i).trans hwu) le_rfl hy
  rw [hcd.contDiffAt.norm_iteratedFDeriv_smul_const, hb, mul_one] at hle
  have hTw : ‖T w‖ ≤ ‖T‖ * (C * B) :=
    (T.le_opNorm w).trans <| mul_le_mul_of_nonneg_left
      (hw.trans (mul_le_mul_of_nonneg_left (huB N) hC0)) (norm_nonneg T)
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  linarith [mul_le_mul_of_nonneg_left hTw hD]

/-- **`W^{k,p}(V)` is not contained in `W^{l,∞}(V)` in the critical case.** Let `M` be nonempty of
dimension `n ≥ 1` and `V` a nonzero model fibre, let `1 < p` and `k, l` with `(k - l) p = n`, and
assume extension by zero from one chart at order `k`. Then some element of `W^{k,p}(V)` has the
chart data of no element of `W^{l,∞}(V)`. -/
theorem not_forall_exists_chartValueL_top_ae_eq_of_one_lt_of_hasExtensionByZero [Nonempty M]
    [Nontrivial E] (hp : 1 < p) {k l : ℕ} (hkl : ((k : ℝ) - l) * p.toReal = finrank ℝ E)
    (h : HasExtensionByZero A μ p k) :
    ¬ ∀ w : SobolevSection A μ p k, ∃ v : SobolevSection A μ ∞ l, ∀ i,
      A.sectionChartData.chartValueL μ ∞ l i v =ᵐ[μ.restrict (A.image i)]
        A.sectionChartData.chartValueL μ p k i w := fun hv ↦
  not_exists_continuousLinearMap_top_of_hasExtensionByZero hp hkl h <|
    SectionChartData.exists_continuousLinearMap_chartValueL_ae_eq_of_forall_exists hv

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

/-- **No `W^{l,∞}` bound in the critical case.** On a nonempty compact manifold without boundary of
dimension `n ≥ 1`, given by a finite bundle atlas of a Hausdorff smooth manifold, for a smooth
bundle with nonzero model fibre, `1 < p` and `(k - l) p = n`, no bounded operator
`W^{k,p}(V) → W^{l,∞}(V)` keeps the chart data. -/
theorem not_exists_continuousLinearMap_top [Nonempty M] [Nontrivial E] (hp : 1 < p) {k l : ℕ}
    (hkl : ((k : ℝ) - l) * p.toReal = finrank ℝ E) :
    ¬ ∃ T : SobolevSection A μ p k →L[ℝ] SobolevSection A μ ∞ l, ∀ w i,
      A.sectionChartData.chartValueL μ ∞ l i (T w) =ᵐ[μ.restrict (A.image i)]
        A.sectionChartData.chartValueL μ p k i w :=
  not_exists_continuousLinearMap_top_of_hasExtensionByZero hp hkl hasExtensionByZero

/-- **`W^{k,p}(V)` is not contained in `W^{l,∞}(V)` in the critical case.** On a nonempty compact
manifold without boundary of dimension `n ≥ 1`, given by a finite bundle atlas of a Hausdorff smooth
manifold, for a smooth bundle with nonzero model fibre, `1 < p` and `(k - l) p = n`, some element
of `W^{k,p}(V)` has the chart data of no element of `W^{l,∞}(V)`. -/
theorem not_forall_exists_chartValueL_top_ae_eq_of_one_lt [Nonempty M] [Nontrivial E] (hp : 1 < p)
    {k l : ℕ} (hkl : ((k : ℝ) - l) * p.toReal = finrank ℝ E) :
    ¬ ∀ w : SobolevSection A μ p k, ∃ v : SobolevSection A μ ∞ l, ∀ i,
      A.sectionChartData.chartValueL μ ∞ l i v =ᵐ[μ.restrict (A.image i)]
        A.sectionChartData.chartValueL μ p k i w :=
  not_forall_exists_chartValueL_top_ae_eq_of_one_lt_of_hasExtensionByZero hp hkl
    hasExtensionByZero

end Smooth

end SobolevSection

end TauCeti
