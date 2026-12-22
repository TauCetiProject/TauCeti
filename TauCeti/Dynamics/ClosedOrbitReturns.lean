/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Topology.Algebra.Group.OpenMapping
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Topology.Algebra.MulAction.Basic

/-!
# Returns in a locally closed orbit

If a trajectory stays in a locally closed orbit and its `omegaLimit` contains
that orbit, each neighborhood in the acting subgroup contains lifts
of arbitrarily late returns.

This gives the recurrence step for the density proof in
`TauCeti.Dynamics.PolynomialDensity`. See the references there.
-/

public section

open Set Filter Topology MulAction

namespace TauCeti

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  {H : Subgroup G} {x : X} {u : ℝ → G}

variable [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X]
  [SigmaCompactSpace G]
  [LocallyCompactSpace X] [T2Space X]

/-- For each neighborhood `V` of `a` and each time `T`, some `b ∈ V` satisfies
`b • x = u t • x` at a time `t ≥ T`. -/
theorem exists_smul_eq_of_orbit_subset_omegaLimit
    (hd : orbit H x ⊆ omegaLimit atTop (fun t y ↦ u t • y) {x})
    (hH : IsClosed (H : Set G)) (ho : IsLocallyClosed (orbit H x)) (hu : ∀ t, u t ∈ H)
    (a : H) {V : Set H} (hv : V ∈ 𝓝 a) (T : ℝ) :
    ∃ t : ℝ, T ≤ t ∧ ∃ b ∈ V, b • x = u t • x := by
  have : SigmaCompactSpace H := hH.sigmaCompactSpace
  have : LocallyCompactSpace (orbit H x) := ho.locallyCompactSpace
  let x₀ : orbit H x := ⟨x, mem_orbit_self x⟩
  let q (t : ℝ) : orbit H x := ⟨u t • x, mem_orbit x (⟨u t, hu t⟩ : H)⟩
  have hv' := (isOpenMap_smul_of_sigmaCompact x₀ (G := H)).image_mem_nhds hv
  obtain ⟨W, hw, hsub⟩ := (mem_nhds_subtype _ _ _).mp hv'
  rw [orbit.coe_smul] at hw
  have hc := (mem_omegaLimit_singleton_iff_mapClusterPt _ _ _ _).mp (hd (mem_orbit x a))
  obtain ⟨t, htw, ht⟩ := ((mapClusterPt_iff_frequently.mp hc W hw).and_eventually
    (eventually_ge_atTop T)).exists
  have hq : q t ∈ Subtype.val ⁻¹' W := htw
  obtain ⟨b, hb, he⟩ := hsub hq
  exact ⟨t, ht, b, hb, congrArg Subtype.val he⟩

/-- The pairs of a lift and its return time accumulate at each subgroup
element as time tends to infinity. -/
theorem frequently_smul_eq_of_orbit_subset_omegaLimit
    (hd : orbit H x ⊆ omegaLimit atTop (fun t y ↦ u t • y) {x})
    (hH : IsClosed (H : Set G)) (ho : IsLocallyClosed (orbit H x)) (hu : ∀ t, u t ∈ H)
    (a : H) :
    ∃ᶠ z in 𝓝 a ×ˢ (atTop : Filter ℝ), z.1 • x = u z.2 • x := by
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨V, hV, W, hW, hs⟩ := mem_prod_iff.mp hU
  obtain ⟨T, hT⟩ := mem_atTop_sets.mp hW
  obtain ⟨t, ht, b, hb, he⟩ :=
    exists_smul_eq_of_orbit_subset_omegaLimit hd hH ho hu a hV T
  exact ⟨(b, t), hs ⟨hb, hT t ht⟩, he⟩

end TauCeti
