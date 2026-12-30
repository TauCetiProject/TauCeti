/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TauCeti.Geometry.Manifold.Morse.Stable.Unstable.Param
public import TauCeti.Topology.OpenPartialHomeomorph.Ball
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Topology.Frontier

/-!
# The local model of a pseudo-gradient near a critical point

Let `X` be an adapted pseudo-gradient of a Morse function `f` on a compact manifold `M`, and `φ` a
Morse chart at a critical point `x` in which `X` is linear. Near `x` the chart identifies `W^u(x)`
and `W^s(x)` with the subspaces of coordinates of negative and positive weight. This file packages
this local picture with the smooth functions on `M` needed to transport functions and forms from the
chart to `M`.

* **The coordinates of a Morse chart.** The local model is read through the projection onto the
  coordinates of positive weight (`TauCeti.MorseChart.positivePart`), whose kernel is the unstable
  disc, and the map `z ↦ (Q z, z₋)` to the height and the coordinates of negative weight
  (`TauCeti.MorseChart.heightNegativeCoord`).
* **The local model** (`TauCeti.IsAdaptedPseudoGradient.LocalModel`) is a radius `R` such that the
  above holds on the ball of radius `4 R` of the chart, a smooth map `M → E` which is the chart on
  this ball, and a smooth cutoff on `M` supported in it and equal to `1` on the ball of radius
  `2 R`. Local models exist in every neighbourhood of `x`.
* **Levels just above `x`.** The points of `W^s(x)` on the levels slightly above `f x` lie in the
  ball of radius `2 R`, although `W^s(x)` may return to the chart on higher levels.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.LocalModel`: the local model at a critical point.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.nonempty_localModel`: local models exist in every neighbourhood.
* `TauCeti.IsAdaptedPseudoGradient.LocalModel.mem_chartBall_of_mem_stableSet`: the points of the
  stable manifold slightly above the critical level lie in the chart.
-/

public section

noncomputable section

open Filter Function Manifold Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ} {x : M}

/-! ### The coordinates of a Morse chart -/

namespace MorseChart

section Basic

variable (φ : MorseChart E f x)

/-- The chart ball of radius `r` about `x` consists of the points of the chart whose coordinates
have norm less than `r`, since `x` has coordinates `0`. -/
theorem mem_chartBall {y : M} {r : ℝ} :
    y ∈ φ.toChart.chartBall x r ↔ y ∈ φ.toChart.source ∧ ‖φ.toChart y‖ < r := by
  rw [OpenPartialHomeomorph.mem_chartBall, φ.apply_self, mem_ball_zero_iff]

variable [FiniteDimensional ℝ E]

/-- **The height on a shell.** On the points of a shell `R₁ ≤ ‖z‖ ≤ R₂` whose coordinates of
negative weight are small, the quadratic normal form is bounded below by a value larger than
`f x`. -/
theorem exists_forall_lt_norm_negativeCoord_or_lt_quadratic {R₁ R₂ : ℝ} (hR : 0 < R₁) :
    ∃ μ > 0, ∀ z, R₁ ≤ ‖z‖ → ‖z‖ ≤ R₂ → μ < ‖φ.negativeCoord z‖ ∨ f x + μ < φ.quadratic z := by
  have hpos (z : E) (hz : z ≠ 0) (hN : φ.negativeCoord z = 0) : f x < φ.quadratic z := by
    have h := φ.sum_weight_mul_coord_sq_pos
      (φ.mem_stableSubspace_iff_negativeCoord_eq_zero.2 hN) hz
    rw [φ.quadratic_apply]
    linarith
  let K : Set E := Metric.closedBall 0 R₂ ∩ {z | R₁ ≤ ‖z‖}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  let F : E → ℝ := fun z ↦ max ‖φ.negativeCoord z‖ (φ.quadratic z - f x)
  have hF : Continuous F := (φ.negativeCoord.continuous_of_finiteDimensional.norm).max
    (φ.contDiff_quadratic.continuous.sub continuous_const)
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · exact ⟨1, one_pos, fun z h₁ h₂ ↦
      (eq_empty_iff_forall_notMem.1 hKe z ⟨by simpa using h₂, h₁⟩).elim⟩
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKn hF.continuousOn
  have hFz₀ : 0 < F z₀ := by
    by_cases hN : φ.negativeCoord z₀ = 0
    · exact lt_max_of_lt_right (sub_pos.2 (hpos z₀ (norm_pos_iff.1 (hR.trans_le hz₀.2)) hN))
    · exact lt_max_of_lt_left (norm_pos_iff.2 hN)
  refine ⟨F z₀ / 2, half_pos hFz₀, fun z h₁ h₂ ↦ ?_⟩
  have h : F z₀ / 2 < F z :=
    (half_lt_self hFz₀).trans_le (hmin (show z ∈ K from ⟨by simpa using h₂, h₁⟩))
  exact (lt_max_iff.1 h).imp_right fun h ↦ by linarith

/-- A cutoff which is `1` on the ball of radius `2 R` of a chart and is supported in the ball of
radius `3 R`, when the chart contains the ball of radius `4 R`. -/
theorem exists_cutoff [IsManifold 𝓘(ℝ, E) ∞ M] [SigmaCompactSpace M] [T2Space M] {R : ℝ}
    (hR : 0 < R)
    (hin : ∀ z : E, ‖z‖ < 4 * R → z ∈ φ.toChart.target) :
    ∃ a : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, (∀ y, a y ∈ Icc 0 1) ∧
      (∀ y ∈ φ.toChart.source, ‖φ.toChart y‖ < 2 * R → a y = 1) ∧
      tsupport a ⊆ φ.toChart.chartBall x (3 * R) := by
  have hclosed (c : ℝ) (hc : c < 4) :
      IsClosed (φ.toChart.symm '' Metric.closedBall 0 (c * R)) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (φ.toChart.continuousOn_symm.mono fun z hz ↦ hin z (by
        have : ‖z‖ ≤ c * R := by simpa using hz
        nlinarith))).isClosed
  obtain ⟨a, ha0, ha1, haI⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, E)
    (φ.toChart.isOpen_chartBall x (5 / 2 * R)).isClosed_compl (hclosed 2 (by norm_num)) (by
      rw [Set.disjoint_compl_left_iff_subset]
      rintro _ ⟨z, hz, rfl⟩
      have hz' : ‖z‖ ≤ 2 * R := by simpa using hz
      have hzt := hin z (by linarith)
      exact φ.mem_chartBall.2
        ⟨φ.toChart.map_target hzt, by rw [φ.toChart.right_inv hzt]; linarith⟩)
  refine ⟨a, haI, fun y hy hyR ↦
    ha1 ⟨φ.toChart y, by simpa using hyR.le, φ.toChart.left_inv hy⟩, fun y hy ↦ ?_⟩
  have hsub : support a ⊆ φ.toChart.symm '' Metric.closedBall 0 (5 / 2 * R) := fun w hw ↦ by
    have hw' := φ.mem_chartBall.1 (not_not.1 fun h ↦ hw (ha0 h))
    exact ⟨φ.toChart w, by simpa using hw'.2.le, φ.toChart.left_inv hw'.1⟩
  obtain ⟨z, hz, rfl⟩ := closure_minimal hsub (hclosed (5 / 2) (by norm_num)) hy
  have hz' : ‖z‖ ≤ 5 / 2 * R := by simpa using hz
  have hzt := hin z (by linarith)
  exact φ.mem_chartBall.2 ⟨φ.toChart.map_target hzt, by rw [φ.toChart.right_inv hzt]; linarith⟩

end Basic

end MorseChart

/-! ### The local model -/

namespace IsAdaptedPseudoGradient

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- **The local model at a critical point `x`.** A radius `R`, a smooth map `M → E` and a cutoff
such that on the ball of radius `4 R` of the Morse chart `φ` the map is the chart, the unstable and
stable manifolds of `x` are the coordinate subspaces, and the parametrization of `W^u(x)` is linear.
The cutoff is `1` on the ball of radius `2 R` and is supported in the ball of radius `3 R`. The
whole ball of radius `4 R` lies in the prescribed neighbourhood `O`. -/
structure LocalModel (hX : IsAdaptedPseudoGradient f X) (φ : MorseChart E f x)
    (O : Set M) where
  /-- The radius of the model. -/
  R : ℝ
  R_pos : 0 < R
  /-- A smooth map on `M` which is the chart on the ball of radius `4 R`. -/
  coordMap : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), E⟯
  /-- A smooth cutoff, equal to `1` on the ball of radius `2 R` and supported in the ball of radius
  `3 R`. -/
  cutoff : C^∞⟮𝓘(ℝ, E), M; ℝ⟯
  abs_cutoff_le (y : M) : |cutoff y| ≤ 1
  mem_target (z : E) : ‖z‖ < 4 * R → z ∈ φ.toChart.target
  coordMap_eq (y : M) : y ∈ φ.toChart.source → ‖φ.toChart y‖ < 4 * R → coordMap y = φ.toChart y
  cutoff_eq_one (y : M) : y ∈ φ.toChart.source → ‖φ.toChart y‖ < 2 * R → cutoff y = 1
  tsupport_cutoff_subset : tsupport cutoff ⊆ φ.toChart.chartBall x (3 * R)
  chartBall_subset : φ.toChart.chartBall x (4 * R) ⊆ O
  mem_unstableSet_iff (y : M) : y ∈ φ.toChart.source → ‖φ.toChart y‖ < 4 * R →
    (y ∈ hX.flow.unstableSet x ↔ φ.positivePart (φ.toChart y) = 0)
  mem_stableSet_iff (y : M) : y ∈ φ.toChart.source → ‖φ.toChart y‖ < 4 * R →
    (y ∈ hX.flow.stableSet x ↔ φ.negativeCoord (φ.toChart y) = 0)
  zero_mem_linearForwardTimes (y : M) : y ∈ φ.toChart.source → ‖φ.toChart y‖ < 4 * R →
    y ∈ hX.flow.stableSet x → 0 ∈ hX.linearForwardTimes φ y
  unstableParam_eq (c : {i // φ.weight i < 0} → ℝ) : ‖φ.negativeExtend c‖ < 4 * R →
    hX.unstableParam φ c = φ.toChart.symm (φ.negativeExtend c)

/-- Every critical point has a local model inside every neighbourhood. -/
theorem nonempty_localModel (hX : IsAdaptedPseudoGradient f X) (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    (hf : IsMorse 𝓘(ℝ, E) f) {O : Set M} (hO : O ∈ 𝓝 x) : Nonempty (hX.LocalModel φ O) := by
  obtain ⟨r, hr, hrT⟩ := φ.exists_pos_forall_norm_lt_mem_target
  have hε : (0 : ℝ) < r / (4 * (Module.finrank ℝ E + 1)) := by positivity
  have hsrc := φ.toChart.open_source.mem_nhds φ.mem_source
  have ht0 : (0 : E) ∈ φ.toChart.target := φ.apply_self ▸ φ.toChart.map_source φ.mem_source
  obtain ⟨g, hg⟩ := (contMDiffOn_of_mem_maximalAtlas
    φ.mem_maximalAtlas).exists_contMDiffMap_eventuallyEq hsrc
  -- the conditions on points near `x`, read in the chart
  have hsymm : Tendsto φ.toChart.symm (𝓝 0) (𝓝 x) := by
    simpa [ContinuousAt, φ.toChart_symm_zero] using φ.toChart.continuousAt_symm ht0
  have hcoord : ∀ᶠ z in 𝓝 (0 : E), ‖φ.coord z‖ < r / (4 * (Module.finrank ℝ E + 1)) :=
    (φ.continuous_coord.norm.tendsto' 0 0 (by simp)).eventually (gt_mem_nhds hε)
  have hparam : ∀ᶠ z in 𝓝 (0 : E),
      hX.unstableParam φ (φ.negativeCoord z) =
        φ.toChart.symm (φ.negativeExtend (φ.negativeCoord z)) :=
    ((φ.negativeCoord.continuous_of_finiteDimensional.tendsto' 0 0 (map_zero _)).eventually
      (hX.eventually_unstableParam_eq hφ)).mono fun z hz ↦ hz.2
  obtain ⟨R', hR', hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((φ.toChart.open_target.eventually_mem ht0).and ((hsymm.eventually hg).and
      ((hsymm.eventually hO).and (hcoord.and hparam))))
  have hR (y : M) (hy : y ∈ φ.toChart.source) (hyR : ‖φ.toChart y‖ < 4 * (R' / 4)) :
      g y = φ.toChart y ∧ y ∈ O ∧
        ‖φ.coord (φ.toChart y)‖ < r / (4 * (Module.finrank ℝ E + 1)) := by
    obtain ⟨-, h2, h3, h4, -⟩ := hball (φ.toChart y) (by simpa using by linarith)
    rw [φ.toChart.left_inv hy] at h2 h3
    exact ⟨h2, h3, h4⟩
  have hin (z : E) (hz : ‖z‖ < 4 * (R' / 4)) : z ∈ φ.toChart.target :=
    (hball z (by simpa using by linarith)).1
  obtain ⟨a, haI, ha1, hat⟩ := φ.exists_cutoff (R := R' / 4) (by positivity) hin
  refine ⟨⟨R' / 4, by positivity, g, a, fun y ↦ ?_, hin, fun y hy hyR ↦ (hR y hy hyR).1,
    ha1, hat, fun y hy ↦ (hR y (φ.mem_chartBall.1 hy).1 (φ.mem_chartBall.1 hy).2).2.1,
    fun y hy hyR ↦ ?_, fun y hy hyR ↦ ?_,
    fun y hy hyR hys ↦
      IsAdaptedPseudoGradient.zero_mem_linearForwardTimes_of_norm_coord_lt hφ hrT hy
        (hR y hy hyR).2.2 hys, fun c hc ↦ ?_⟩⟩
  · obtain ⟨h0, h1⟩ := haI y
    rwa [abs_of_nonneg h0]
  · rw [hX.mem_unstableSet_iff_of_norm_coord_lt φ hφ hrT hf hy (hR y hy hyR).2.2,
      φ.positivePart_eq_zero_iff]
  · rw [hX.mem_stableSet_iff_of_norm_coord_lt φ hφ hrT hy (hR y hy hyR).2.2,
      ← φ.mem_stableSubspace_iff_negativeCoord_eq_zero, φ.mem_stableSubspace]
  · have h := (hball (φ.negativeExtend c) (by simpa using by linarith)).2.2.2.2
    rwa [φ.negativeCoord_negativeExtend] at h

variable {hX : IsAdaptedPseudoGradient f X} {φ : MorseChart E f x} {O : Set M}
  (m : hX.LocalModel φ O)

/-- The points of the chart whose coordinates have norm at most `ρ < 4 R` form a compact set. -/
theorem LocalModel.isCompact_setOf_mem_source_and_norm_le {ρ : ℝ} (hρ : ρ < 4 * m.R) :
    IsCompact {y | y ∈ φ.toChart.source ∧ ‖φ.toChart y‖ ≤ ρ} := by
  have hin (z : E) (hz : z ∈ Metric.closedBall 0 ρ) : z ∈ φ.toChart.target :=
    m.mem_target z (lt_of_le_of_lt (by simpa using hz) hρ)
  convert (isCompact_closedBall (0 : E) ρ).image_of_continuousOn
    (φ.toChart.continuousOn_symm.mono hin) using 1
  ext y
  constructor
  · rintro ⟨hy, hyρ⟩
    exact ⟨φ.toChart y, by simpa using hyρ, φ.toChart.left_inv hy⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨φ.toChart.map_target (hin z hz), by
      rw [φ.toChart.right_inv (hin z hz)]; simpa using hz⟩

/-- **The points of `W^s(x)` at levels slightly above `f x` lie in the chart.** Let `μ > 0` be such
that at every point `z` of the shell `2 R ≤ ‖z‖ ≤ 3 R` of the chart, either `‖z₋‖ > μ` or the
quadratic normal form exceeds `f x + μ` (such a `μ` is given by
`TauCeti.MorseChart.exists_forall_lt_norm_negativeCoord_or_lt_quadratic`). Then every point `y` of
`W^s(x)` with `f y ≤ f x + μ` lies in the ball of radius `2 R` of the chart. -/
theorem LocalModel.mem_chartBall_of_mem_stableSet {μ : ℝ} (hμ0 : 0 < μ)
    (hμ : ∀ z, 2 * m.R ≤ ‖z‖ → ‖z‖ ≤ 3 * m.R →
      μ < ‖φ.negativeCoord z‖ ∨ f x + μ < φ.quadratic z)
    {y : M} (hy : y ∈ hX.flow.stableSet x) (hfy : f y ≤ f x + μ) :
    y ∈ φ.toChart.chartBall x (2 * m.R) := by
  have hR := m.R_pos
  -- Otherwise the forward orbit of `y`, which tends to `x`, enters the ball of radius `2 R` through
  -- a point of the shell. There `‖z₋‖ = 0` on `W^s(x)`, so `f` exceeds `f x + μ ≥ f y`, although
  -- `f` decreases along the orbit.
  by_contra hyB
  set B := φ.toChart.chartBall x (2 * m.R)
  have hBo : IsOpen B := φ.toChart.isOpen_chartBall _ _
  have hrB : x ∈ B := φ.toChart.mem_chartBall_self φ.mem_source (by linarith)
  have hcont : Continuous fun t : ℝ ↦ hX.flow t y := by fun_prop
  obtain ⟨T, hT, hT0⟩ := (((Flow.mem_stableSet.1 hy).eventually (hBo.mem_nhds hrB)).and
    (eventually_ge_atTop 0)).exists
  have hpre : IsPreconnected ((fun t : ℝ ↦ hX.flow t y) '' Ici 0) :=
    isPreconnected_Ici.image _ hcont.continuousOn
  have h0 : hX.flow 0 y ∉ B := by rwa [Flow.map_zero_apply]
  obtain ⟨w, ⟨t, ht, rfl⟩, hw⟩ := hpre.inter_frontier_nonempty
    ⟨_, mem_image_of_mem _ hT0, hT⟩ ⟨_, mem_image_of_mem _ (mem_Ici.2 le_rfl), h0⟩
  have hBK : B ⊆ {y | y ∈ φ.toChart.source ∧ ‖φ.toChart y‖ ≤ 2 * m.R} :=
    fun y hy ↦ ⟨(φ.mem_chartBall.1 hy).1, (φ.mem_chartBall.1 hy).2.le⟩
  have hwK := (m.isCompact_setOf_mem_source_and_norm_le
    (by linarith)).isClosed.closure_subset_iff.2 hBK
    (frontier_subset_closure hw)
  have hwR : 2 * m.R ≤ ‖φ.toChart (hX.flow t y)‖ := by
    by_contra hlt
    exact (hBo.frontier_eq ▸ hw).2 (φ.mem_chartBall.2 ⟨hwK.1, not_le.1 hlt⟩)
  have hws := (Flow.apply_mem_stableSet_iff hX.flow t).2 hy
  have hN := (m.mem_stableSet_iff _ hwK.1 (by linarith [hwK.2])).1 hws
  rcases hμ _ hwR (by linarith [hwK.2]) with h | h
  · rw [hN, norm_zero] at h
    exact absurd h hμ0.not_gt
  · have h1 : f (hX.flow t y) = φ.quadratic (φ.toChart (hX.flow t y)) := φ.eqOn_quadratic hwK.1
    have h2 : f (hX.flow t y) ≤ f (hX.flow 0 y) := hX.antitone_flow y ht
    rw [Flow.map_zero_apply] at h2
    linarith

/-- Read on `M`, the height is `f`. -/
theorem LocalModel.heightNegativeCoord_coordMap {y : M} (hy : y ∈ φ.toChart.source)
    (hyR : ‖φ.toChart y‖ < 4 * m.R) :
    φ.heightNegativeCoord (m.coordMap y) = (f y, φ.negativeCoord (φ.toChart y)) := by
  rw [m.coordMap_eq y hy hyR, φ.heightNegativeCoord_apply]
  exact Prod.ext (φ.eqOn_quadratic hy).symm rfl

end IsAdaptedPseudoGradient

end TauCeti
