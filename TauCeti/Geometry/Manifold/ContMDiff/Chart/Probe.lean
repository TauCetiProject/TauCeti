/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Manifold.ContMDiff.Chart.Cutoff

/-!
# Compactly supported functions that read a chart near a compact set

Let `K` be a compact subset of the source of the extended chart `ψ` at a point of a
finite-dimensional real `C^n` manifold `M` without boundary, `n ≤ ∞`. Functions on `M` and functions
on the model space correspond near `K`, with compactly supported representatives:

* if `M` is Hausdorff, every `C^n` map `g` on the model space is, near `K`, the coordinate
  expression of a compactly supported `C^n` map `Φ` on `M`: `Φ = g ∘ ψ` near every point of `K`
  (`TauCeti.Manifold.exists_contMDiff_eventuallyEq_comp_extChartAt`). For `g = 1` this is a cutoff
  function, and for `g = id` a globally defined `C^n` map that agrees with the chart near `K`
  (`TauCeti.Manifold.exists_contMDiff_eventuallyEq_extChartAt`);
* every `C^n` map `φ` on `M` is, near `K`, a compactly supported `C^n` map of the chart:
  `φ = g ∘ ψ` near every point of `K`
  (`TauCeti.Manifold.exists_contDiff_eventuallyEq_comp_extChartAt`).
-/

public section

open Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] {n : WithTop ℕ∞} [IsManifold I n M] {x₀ : M} {K : Set M}

omit [IsManifold I n M] in
/-- A compactly supported `C^n` function on the model space, supported in the target of the extended
chart at `x₀`, that reads as `1` in the chart near every point of a compact subset `K` of the chart
source. -/
private theorem exists_contDiff_comp_extChartAt_eventually_eq_one (hn : n ≤ ∞) (hK : IsCompact K)
    (hKs : K ⊆ (extChartAt I x₀).source) :
    ∃ ψ : E → ℝ, ContDiff ℝ n ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ (extChartAt I x₀).target ∧
      ∀ x ∈ K, ∀ᶠ z in 𝓝 x, z ∈ (extChartAt I x₀).source ∧ ψ (extChartAt I x₀ z) = 1 := by
  obtain ⟨ψ, hψ, -, h1, hψc, hψs⟩ :=
    (hK.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hKs)
      ).exists_contDiff_cutoff_eventuallyEq_one (isOpen_extChartAt_target (I := I) x₀)
      (image_subset_iff.2 fun x hx ↦ (extChartAt I x₀).map_source (hKs hx))
  exact ⟨ψ, hψ.of_le hn, hψc, hψs, fun x hx ↦
    (Filter.eventually_mem_set.2 (extChartAt_source_mem_nhds' (hKs hx))).and
      ((continuousAt_extChartAt' (hKs hx)).eventually (h1 _ (mem_image_of_mem _ hx)))⟩

/-- On a Hausdorff manifold, a `C^n` map `g` on the model space, read in the extended chart at `x₀`,
agrees near every point of a compact subset `K` of the chart source with a compactly supported `C^n`
map on the manifold, supported in the chart source. -/
theorem exists_contMDiff_eventuallyEq_comp_extChartAt [T2Space M] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hn : n ≤ ∞) (hK : IsCompact K)
    (hKs : K ⊆ (extChartAt I x₀).source) {g : E → F} (hg : ContDiff ℝ n g) :
    ∃ Φ : M → F, ContMDiff I 𝓘(ℝ, F) n Φ ∧ HasCompactSupport Φ ∧
      tsupport Φ ⊆ (extChartAt I x₀).source ∧ ∀ x ∈ K, Φ =ᶠ[𝓝 x] g ∘ extChartAt I x₀ := by
  obtain ⟨ψ, hψ, hψc, hψs, h1⟩ := exists_contDiff_comp_extChartAt_eventually_eq_one hn hK hKs
  have hs : tsupport (fun y ↦ ψ y • g y) ⊆ (extChartAt I x₀).target :=
    (tsupport_smul_subset_left ψ g).trans hψs
  obtain ⟨Φ, hΦ, hΦc, hΦs, hΦe⟩ := exists_contMDiff_comp_extChartAt_symm_eq (I := I) (c := x₀)
    (hψ.smul hg) hψc.smul_right hs
  refine ⟨Φ, hΦ, hΦc, hΦs.trans ?_, fun x hx ↦ ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (extChartAt I x₀).map_target (hs hy)
  · filter_upwards [h1 x hx] with z ⟨hz, hz1⟩
    have h := hΦe _ ((extChartAt I x₀).map_source hz)
    rwa [(extChartAt I x₀).left_inv hz, Pi.smul_apply', hz1, one_smul] at h

/-- On a Hausdorff manifold, the extended chart at `x₀` agrees near every point of a compact subset
`K` of its source with a compactly supported `C^n` map on the manifold, supported in the chart
source. -/
theorem exists_contMDiff_eventuallyEq_extChartAt [T2Space M] (hn : n ≤ ∞) (hK : IsCompact K)
    (hKs : K ⊆ (extChartAt I x₀).source) :
    ∃ Φ : M → E, ContMDiff I 𝓘(ℝ, E) n Φ ∧ HasCompactSupport Φ ∧
      tsupport Φ ⊆ (extChartAt I x₀).source ∧ ∀ x ∈ K, Φ =ᶠ[𝓝 x] extChartAt I x₀ := by
  simpa only [Function.id_comp] using
    exists_contMDiff_eventuallyEq_comp_extChartAt (g := id) hn hK hKs contDiff_id

/-- A `C^n` map from the manifold to a normed space agrees, near every point of a compact subset `K`
of the source of the extended chart at `x₀`, with a compactly supported `C^n` map on the model space
read in that chart. -/
theorem exists_contDiff_eventuallyEq_comp_extChartAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hn : n ≤ ∞) (hK : IsCompact K) (hKs : K ⊆ (extChartAt I x₀).source)
    {φ : M → F} (hφ : ContMDiff I 𝓘(ℝ, F) n φ) :
    ∃ g : E → F, ContDiff ℝ n g ∧ HasCompactSupport g ∧
      ∀ x ∈ K, φ =ᶠ[𝓝 x] g ∘ extChartAt I x₀ := by
  obtain ⟨ψ, hψ, hψc, hψs, h1⟩ := exists_contDiff_comp_extChartAt_eventually_eq_one hn hK hKs
  refine ⟨_, hψ.smul_comp_extChartAt_symm hψs hφ, hψc.smul_right, fun x hx ↦ ?_⟩
  filter_upwards [h1 x hx] with z ⟨hz, hz1⟩
  simp only [comp_apply, hz1, one_smul, (extChartAt I x₀).left_inv hz]

end TauCeti.Manifold
