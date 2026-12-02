/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.VectorBundle.Section.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Smooth

/-!
# Smooth recognition of a nonconstant section

The chart Sobolev element of a smooth bump in the trivial complex line has lifts at every
higher order. Smooth recognition recovers a section separating the bump centre from a second
point.
-/

noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Distributions Manifold Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {ι κ : Type*} [Fintype ι] [Fintype κ]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization ℂ (π ℂ (Bundle.Trivial M ℂ))) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ ℂ)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)

example (s : ℝ) (x y : M) (hxy : x ≠ y) :
    ∃ z : sectionChartSobolevSpace he ψ t ρ hρ b s,
      (∀ a (h : s ≤ a), z ∈ range (sectionChartSobolevInclusion he ψ t ρ hρ b h)) ∧
      ∃ u, toSectionChartSobolevSpace he ψ t ρ hρ b s u = z ∧ u x = 1 ∧ u y = 0 := by
  obtain ⟨f, _, hf⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, CoordinateSpace n)) x).mem_iff.1
      (isOpen_compl_singleton.mem_nhds (show x ∈ ({y} : Set M)ᶜ from hxy))
  let g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    ⟨fun p ↦ (f p : ℂ), Complex.ofRealCLM.contMDiff.comp f.contMDiff⟩
  let u₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); ℂ, Bundle.Trivial M ℂ⟯ :=
    ContMDiffSection.trivialEquiv.symm g
  have heval (p : M) : u₀ p = (f p : ℂ) := ContMDiffSection.trivialEquiv_symm_apply g p
  let z := toSectionChartSobolevSpace he ψ t ρ hρ b s u₀
  have hlift : ∀ a (h : s ≤ a), z ∈ range (sectionChartSobolevInclusion he ψ t ρ hρ b h) :=
    fun a h ↦ ⟨toSectionChartSobolevSpace he ψ t ρ hρ b a u₀,
      LinearMap.rangeClosureMap_toRangeClosure ..⟩
  obtain ⟨u, hu⟩ := (mem_range_toSectionChartSobolevSpace_iff hψ hρψ z).2 hlift
  have hu₀ := toSectionChartSobolevSpace_injective he ψ t ρ hρ b hψ hρψ s hu
  have hfy : f y = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ (hf h) rfl)
  refine ⟨z, hlift, u, hu, ?_, ?_⟩
  · -- The fibre of the trivial line is definitionally `ℂ`.
    change u x = (1 : ℂ)
    rw [hu₀, heval]
    simp
  · -- Read the zero in the same complex fibre.
    change u y = (0 : ℂ)
    rw [hu₀, heval]
    simp [hfy]
