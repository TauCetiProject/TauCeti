/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Local right inverses of maps with a split strict derivative

Let `f : E → F` have strict derivative `f'` at `a`, and suppose that `f'` has a continuous linear
right inverse, for instance because `f'` is onto a finite-dimensional space. Then `f` has a local
right inverse near `f a` which tends to `a`
(`HasStrictFDerivAt.exists_tendsto_eventually_apply_eq`). Indeed `f` is open at `a`
(`HasStrictFDerivAt.map_nhds_eq_of_hasRightInverse`), so the distance from `a` to the fibre of `f`
over `y` tends to `0` as `y` tends to `f a`, and the right inverse chooses a point of each fibre
which almost attains this distance. Only `F` needs to be complete, unlike in the implicit function
theorem `HasStrictFDerivAt.implicitFunction`, which also needs `E` to be complete.
-/

public section

open Filter
open scoped Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **A map with a split strict derivative has a convergent local right inverse.** If `f` has
strict derivative `f'` at `a`, `f'` has a continuous linear right inverse and `F` is complete, then
there is a map `g` with `f (g y) = y` for all `y` near `f a` which tends to `a` as `y` tends to
`f a`. The source `E` need not be complete. -/
theorem HasStrictFDerivAt.exists_tendsto_eventually_apply_eq [CompleteSpace F] {f : E → F}
    {f' : E →L[𝕜] F} {a : E} (hf : HasStrictFDerivAt f f' a) (h : f'.HasRightInverse) :
    ∃ g : F → E, Tendsto g (𝓝 (f a)) (𝓝 a) ∧ ∀ᶠ y in 𝓝 (f a), f (g y) = y := by
  have hmap := hf.map_nhds_eq_of_hasRightInverse h
  -- Since `f` is open at `a`, the fibres of `f` over points near `f a` come close to `a`.
  have hd : Tendsto (fun y ↦ Metric.infDist a (f ⁻¹' {y})) (𝓝 (f a)) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have h1 : f '' Metric.ball a ε ∈ 𝓝 (f a) := hmap ▸ image_mem_map (Metric.ball_mem_nhds a hε)
    filter_upwards [h1] with y ⟨x, hx, hxy⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg Metric.infDist_nonneg]
    exact (Metric.infDist_le_dist_of_mem (show x ∈ f ⁻¹' {y} from hxy)).trans_lt
      (Metric.mem_ball'.1 hx)
  -- Choose in each fibre a point which almost attains the distance to `a`.
  have hex : ∀ᶠ y in 𝓝 (f a), ∃ x, f x = y ∧
      dist x a ≤ Metric.infDist a (f ⁻¹' {y}) + dist y (f a) := by
    have h1 : Set.range f ∈ 𝓝 (f a) := hmap ▸ range_mem_map
    filter_upwards [h1] with y ⟨x, hx⟩
    rcases eq_or_ne y (f a) with rfl | hy
    · exact ⟨a, rfl, by simpa using Metric.infDist_nonneg⟩
    · obtain ⟨x', hx', hlt⟩ := (Metric.infDist_lt_iff (s := f ⁻¹' {y}) ⟨x, hx⟩).1
        (lt_add_of_pos_right (Metric.infDist a (f ⁻¹' {y})) (dist_pos.2 hy))
      exact ⟨x', hx', (dist_comm x' a).trans_le hlt.le⟩
  obtain ⟨g, hg⟩ := hex.choice
  refine ⟨g, tendsto_iff_dist_tendsto_zero.2 ?_, hg.mono fun _ hy ↦ hy.1⟩
  refine squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) (hg.mono fun _ hy ↦ hy.2) ?_
  simpa using hd.add (tendsto_iff_dist_tendsto_zero.1 (tendsto_id (x := 𝓝 (f a))))
