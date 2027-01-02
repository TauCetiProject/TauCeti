/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothApprox
import TauCeti.Topology.MetricSpace.ContinuousRadius

/-!
# Smooth approximation of maps into a smooth retract of a normed space

Let `K` be a subset of a real normed space `F` that is a `C^n` retract of an open set `W ⊇ K`, by
`π : F → F`. A continuous map `f` from a manifold `M` to `F` with values in `K`, which is `C^n` near
a closed set `S`, is approximated by `C^n` maps on `M` with values in `K` that agree with `f` on
`S` (`Continuous.exists_contMDiff_mem_eqOn_of_retraction`). For `M` a finite-dimensional normed
space this is `Continuous.exists_contDiff_mem_eqOn_of_retraction`.

The approximations are `π ∘ G`, with `G` a smooth approximation of `f` in `F`, given by Mathlib's
`Continuous.exists_contMDiff_approx_and_eqOn`, so close to `f` that it takes values in `W`. No
manifold structure on `K` is needed. If the target is a manifold with a smooth embedding, use
`TauCeti.SmoothEmbedding.exists_contMDiff_homotopyRel` instead, which also gives a homotopy.
-/

public section

open Set Topology
open scoped ContDiff Manifold

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {K W : Set F} {π : F → F}

/-- **Relative smooth approximation into a smooth retract.** Let `π` be `C^n` on the open set `W`,
with values in `K ⊆ W` there, and the identity on `K`. Let `f : M → F` be continuous with values in
`K`, and `C^n` on a neighbourhood `U` of a closed set `S`. For every neighbourhood `D` of the
diagonal of `F` there is a `C^n` map `g : M → F` with values in `K` that is equal to `f` on `S`,
with `(g x, f x) ∈ D` for all `x`. -/
theorem Continuous.exists_contMDiff_mem_eqOn_of_retraction (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
    {n : ℕ∞} {f : M → F} (hf : Continuous f) (hfK : ∀ x, f x ∈ K) (hW : IsOpen W) (hKW : K ⊆ W)
    (hπ : ContDiffOn ℝ n π W) (hπK : MapsTo π W K) (hπid : EqOn π id K) {S U : Set M}
    (hS : IsClosed S) (hU : U ∈ 𝓝ˢ S) (hfU : ContMDiffOn I 𝓘(ℝ, F) n f U) {D : Set (F × F)}
    (hD : D ∈ 𝓝ˢ (diagonal F)) :
    ∃ g : M → F, ContMDiff I 𝓘(ℝ, F) n g ∧ (∀ x, g x ∈ K) ∧ EqOn g f S ∧
      ∀ x, (g x, f x) ∈ D := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨ε, hε, hεD⟩ := hW.exists_continuous_pos_forall_dist_lt_retraction hπ.continuousOn hf
    (fun x ↦ hKW (hfK x)) (fun x ↦ hπid (hfK x)) hD
  obtain ⟨G, hGf, hGS, -⟩ := hf.exists_contMDiff_approx_and_eqOn I n ε.continuous hε hS hU hfU
  have hGW (x : M) : G x ∈ W := (hεD x _ (hGf x)).1
  exact ⟨π ∘ G, hπ.contMDiffOn.comp_contMDiff G.contMDiff hGW, fun x ↦ hπK (hGW x),
    fun x hx ↦ by rw [Function.comp_apply, hGS hx, hπid (hfK x), id],
    fun x ↦ (hεD x _ (hGf x)).2⟩

/-- **Relative smooth approximation into a smooth retract**, for maps on a finite-dimensional normed
space: see `Continuous.exists_contMDiff_mem_eqOn_of_retraction`. -/
theorem Continuous.exists_contDiff_mem_eqOn_of_retraction {n : ℕ∞} {f : E → F} (hf : Continuous f)
    (hfK : ∀ x, f x ∈ K) (hW : IsOpen W) (hKW : K ⊆ W) (hπ : ContDiffOn ℝ n π W)
    (hπK : MapsTo π W K) (hπid : EqOn π id K) {S U : Set E} (hS : IsClosed S) (hU : U ∈ 𝓝ˢ S)
    (hfU : ContDiffOn ℝ n f U) {D : Set (F × F)} (hD : D ∈ 𝓝ˢ (diagonal F)) :
    ∃ g : E → F, ContDiff ℝ n g ∧ (∀ x, g x ∈ K) ∧ EqOn g f S ∧ ∀ x, (g x, f x) ∈ D := by
  obtain ⟨g, hg, h⟩ := hf.exists_contMDiff_mem_eqOn_of_retraction 𝓘(ℝ, E) hfK hW hKW hπ hπK hπid
    hS hU hfU.contMDiffOn hD
  exact ⟨g, hg.contDiff, h⟩
