/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Holder
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.ContMDiff.Holder.MaximalAtlas
import TauCeti.Geometry.Manifold.ExtChartAt.WrittenInModelSpace
import TauCeti.Topology.MetricSpace.Holder

/-!
# The Hölder condition with derivatives within the range of the model

`TauCeti.ContMDiffHolderAt` takes the derivatives of a chart representative within a relative ball
`range I ∩ ball z r`, which depends on the radius. For a map that is already `C^k` at the point,
the same condition can be stated with derivatives within the whole range of the model with corners,
which do not depend on the neighbourhood: the `k`-th derivative within `range I` is `α`-Hölder on
`K ∩ range I` for some neighbourhood `K` of the chart point
(`TauCeti.contMDiffHolderAt_iff_exists_mem_nhds`). For maps into a normed space and `α ≤ 1`, the
condition may be tested in any chart of the maximal `C^{k+1}` atlas around the point
(`TauCeti.contMDiffHolderAt_iff_exists_mem_nhds_of_mem_maximalAtlas`).
-/

public section

open Filter Set
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti

variable {E E' H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {k : ℕ} {α : ℝ≥0} {x : M}

/-- A map that is `C^k` at `x` is `C^{k,α}` at `x` exactly when the `k`-th derivative within
`range I` of its representative in the preferred charts is `α`-Hölder on `K ∩ range I`, for some
neighbourhood `K` of the chart point. -/
theorem contMDiffHolderAt_iff_exists_mem_nhds {f : M → N} (hf : ContMDiffAt I J k f x) :
    ContMDiffHolderAt I J k α f x ↔ ∃ K ∈ 𝓝 (extChartAt I x x), ∃ C : ℝ≥0,
      HolderOnWith C α (iteratedFDerivWithin ℝ k (writtenInExtChartAt I J x f) (range I))
        (K ∩ range I) := by
  constructor
  · intro h
    obtain ⟨-, r, hr, C, -, -, hH⟩ := contMDiffHolderAt_iff.1 h
    refine ⟨Metric.ball (extChartAt I x x) r, Metric.ball_mem_nhds _ hr, C, ?_⟩
    rw [inter_comm]
    exact hH.congr fun _ hy ↦ iteratedFDerivWithin_inter_open Metric.isOpen_ball hy.2
  · rintro ⟨K, hK, C, hH⟩
    obtain ⟨R, hR, hdom, hd⟩ := hf.exists_contDiffOn_chartBall (by simp)
    obtain ⟨ρ, hρ, hρK⟩ := Metric.mem_nhds_iff.1 hK
    exact contMDiffHolderAt_of_holderOnWith_inter_ball hf.continuousAt hR hρ hdom hd <|
      (hH.mono (inter_comm K _ ▸ inter_subset_inter (inter_subset_left) hρK)).congr
        fun _ hy ↦ (iteratedFDerivWithin_inter_open Metric.isOpen_ball hy.1.2).symm

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For `α ≤ 1`, a map into a normed space that is `C^k` at `x` is `C^{k,α}` at `x` exactly when,
in any chart `e` of the maximal `C^{k+1}` atlas around `x`, the `k`-th derivative within `range I`
of its representative is `α`-Hölder on `K ∩ range I`, for some neighbourhood `K` of the chart
point. -/
theorem contMDiffHolderAt_iff_exists_mem_nhds_of_mem_maximalAtlas {u : M → F} (hα : α ≤ 1)
    (hu : ContMDiffAt I 𝓘(ℝ, F) k u x) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I (k + 1 : ℕ) M) (hx : x ∈ e.source) :
    ContMDiffHolderAt I 𝓘(ℝ, F) k α u x ↔ ∃ K ∈ 𝓝 (e.extend I x), ∃ C : ℝ≥0,
      HolderOnWith C α (iteratedFDerivWithin ℝ k (u ∘ (e.extend I).symm) (range I))
        (K ∩ range I) := by
  have hinv : ContMDiffAt I I k e.symm (e x) :=
    (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hx)).of_le (by simp)
  have hu' : ContMDiffAt I 𝓘(ℝ, F) k (u ∘ e.symm) (e x) :=
    ContMDiffAt.comp (e x) (by simpa only [e.left_inv hx] using hu) hinv
  -- The chart test of `MaximalAtlas.lean`, with the identity chart of `F` in the target.
  have hchart : ContMDiffHolderAt I 𝓘(ℝ, F) k α u x ↔
      ContinuousAt u x ∧ ContMDiffHolderAt I 𝓘(ℝ, F) k α (u ∘ e.symm) (e x) := by
    simpa only [OpenPartialHomeomorph.refl_apply, Function.id_comp] using
      contMDiffHolderAt_iff_of_mem_maximalAtlas (J := 𝓘(ℝ, F)) (f := u)
        (e' := OpenPartialHomeomorph.refl F) hα he
        (by simpa using IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, F)) (n := (k + 1 : ℕ)) (0 : F))
        hx (mem_univ _)
  have hpt : extChartAt I (e x) (e x) = e.extend I x := by
    rw [extChartAt_self_apply, OpenPartialHomeomorph.extend_coe, Function.comp_apply]
  have hrep : writtenInExtChartAt I 𝓘(ℝ, F) (e x) (u ∘ e.symm) = u ∘ (e.extend I).symm := by
    simp only [mfld_simps, Function.comp_assoc]
  rw [hchart, and_iff_right hu.continuousAt, contMDiffHolderAt_iff_exists_mem_nhds hu', hrep, hpt]

end NormedSpace

end TauCeti
