/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.ComponentKernel.Matched
import Mathlib.Topology.Sequences
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Recovering symmetries from limits of matched endpoints

A sequence of matched pairs can approximate a prescribed value in a
space of coset coordinates. First pass to a limit at fixed precision.
Then let the precision tend to zero. The compact set of extra translates
can depend on the precision.
-/

public section

open MeasureTheory Set Filter TauCeti
open scoped Topology

namespace TauCeti.ComponentDomain

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [FirstCountableTopology G] [MulAction G X] [TopologicalSpace X]
  [MeasurableSpace X] [StandardBorelSpace X] [BorelSpace X] [ContinuousSMul G X]
  [HasOuterApproxClosed X] [MetricSpace Y]
  {U : Subgroup G} {μ : Measure X} [IsFiniteMeasure μ]
  {C : Set X} {K : Set G} {x : X} {b : G} {q : G → Y}
  (h : ComponentDomain U μ C)

include h

/-- The target coset has a representative in the stabilizer. The sets
`D n` specify allowed displacements. Each of their limits must normalize
the acting subgroup. -/
theorem exists_symmetry_of_approximation (hU : IsClosed (U : Set G))
    (hK : IsCompact K) (hq : Continuous q) {y : Y}
    {a a' : ℕ → X} (ha : Tendsto a atTop (𝓝 x)) (ha' : Tendsto a' atTop (𝓝 x))
    {D : ℕ → Set G}
    (hn : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (f : ℕ → G) (g : G),
      (∀ᶠ i in atTop, f i ∈ D (φ i)) → Tendsto f atTop (𝓝 g) →
      g ∈ Subgroup.normalizer (U : Set G))
    (hp : ∀ ε : ℝ, 0 < ε → ∃ V : Set U, IsCompact V ∧ ∀ᶠ i in atTop,
      ∃ g ∈ K, g ∈ D i ∧ Matched U μ C V (a i) (a' i) g ∧ dist y (q g) ≤ ε) :
    ∃ g ∈ K, g ∈ Subgroup.normalizer (U : Set G) ∧
      g ∈ (actionComponentKernel U μ x).smulStabilizer G ∧ q g = y := by
  let S : Set G := K ∩ (Subgroup.normalizer (U : Set G) : Set G) ∩
    ((actionComponentKernel U μ x).smulStabilizer G : Set G)
  have hc : IsCompact S := (hK.inter_right (Subgroup.isClosed_normalizer hU)).inter_right
    (Measure.isClosed_smulStabilizer _ _)
  suffices hy : y ∈ q '' S by
    obtain ⟨g, ⟨⟨hg, hn⟩, hs⟩, hqg⟩ := hy
    exact ⟨g, hg, hn, hs, hqg⟩
  rw [← (hc.image hq).isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨V, hv, hmatch⟩ := hp (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hmatch
  choose! f hf hd hm hdist using hN
  obtain ⟨g, hg, φ, hφ, ht⟩ := hK.tendsto_subseq'
    (x := f) ((eventually_ge_atTop N).mono hf).frequently
  have he := hφ.tendsto_atTop.eventually (eventually_ge_atTop N)
  have hgn := hn φ hφ _ g (he.mono fun i hi ↦ hd _ hi) ht
  have hgm : Matched U μ C V x x g := (h.isClosed_matched hv).mem_of_tendsto
    ((ha.comp hφ.tendsto_atTop).prodMk_nhds ((ha'.comp hφ.tendsto_atTop).prodMk_nhds ht))
      (he.mono fun i hi ↦ hm _ hi)
  refine ⟨q g, ⟨g, ⟨⟨hg, hgn⟩, h.symmetry hgm hgn⟩, rfl⟩, ?_⟩
  exact lt_of_le_of_lt (le_of_tendsto (tendsto_const_nhds.dist (hq.continuousAt.tendsto.comp ht))
    (he.mono fun i hi ↦ hdist _ hi)) (half_lt_self hε)

end TauCeti.ComponentDomain
