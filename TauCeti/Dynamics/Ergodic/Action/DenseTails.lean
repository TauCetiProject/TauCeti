/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.OpenMapping
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Returns in a closed orbit

Suppose a trajectory stays in a closed orbit and the closure of each
forward tail contains the orbit. Then each neighborhood in the acting
subgroup contains lifts of arbitrarily late returns.

This gives the recurrence step for the density proof in
`TauCeti.Dynamics.Ergodic.Action.PolynomialDensity`. See the references there.
-/

public section

open Set Filter Topology MulAction

namespace TauCeti

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  {H : Subgroup G} {x : X} {u : ℝ → G}

/-- The closure of each forward tail contains the subgroup orbit. -/
def HasDenseTails (u : ℝ → G) (H : Subgroup G) (x : X) : Prop :=
  ∀ T : ℝ, orbit H x ⊆ _root_.closure ((fun t ↦ u t • x) '' Ici T)

/-- Test the closure condition at each starting time. -/
theorem hasDenseTails_iff :
    HasDenseTails u H x ↔
      ∀ T : ℝ, orbit H x ⊆ _root_.closure ((fun t ↦ u t • x) '' Ici T) :=
  Iff.rfl

/-- The action of a subgroup on one of its orbits is continuous. -/
theorem continuousSMul_orbit [TopologicalSpace G] [ContinuousSMul G X]
    (H : Subgroup G) (x : X) : ContinuousSMul H (orbit H x) :=
  Topology.IsInducing.subtypeVal.continuousSMul (M := H) continuous_id
    fun {_ _} ↦ orbit.coe_smul

variable [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X]
  [SigmaCompactSpace G]
  [LocallyCompactSpace X] [T2Space X]

/-- A return to the orbit can be lifted to any open set of subgroup
elements above the target point. -/
theorem HasDenseTails.exists_smul_eq (hd : HasDenseTails u H x)
    (hH : IsClosed (H : Set G)) (ho : IsClosed (orbit H x)) (hu : ∀ t, u t ∈ H)
    (a : H) {V : Set H} (hv : V ∈ 𝓝 a) (T : ℝ) :
    ∃ t : ℝ, T ≤ t ∧ ∃ b ∈ V, b • x = u t • x := by
  have : SigmaCompactSpace H := hH.sigmaCompactSpace
  have : LocallyCompactSpace (orbit H x) := ho.locallyCompactSpace
  have : ContinuousSMul H (orbit H x) := continuousSMul_orbit H x
  let x₀ : orbit H x := ⟨x, mem_orbit_self x⟩
  let q (t : ℝ) : orbit H x := ⟨u t • x, mem_orbit x (⟨u t, hu t⟩ : H)⟩
  have hv' := (isOpenMap_smul_of_sigmaCompact x₀ (G := H)).image_mem_nhds hv
  have hc : a • x₀ ∈ _root_.closure (q '' Ici T) := by
    rw [closure_subtype, image_image, orbit.coe_smul]
    exact hasDenseTails_iff.mp hd T (mem_orbit x a)
  obtain ⟨_, ⟨b, hb, he⟩, t, ht, rfl⟩ := mem_closure_iff_nhds.mp hc _ hv'
  exact ⟨t, ht, b, hb, congrArg Subtype.val he⟩

/-- The pairs of a lift and its return time accumulate at each subgroup
element as time tends to infinity. -/
theorem HasDenseTails.frequently_smul_eq (hd : HasDenseTails u H x)
    (hH : IsClosed (H : Set G)) (ho : IsClosed (orbit H x)) (hu : ∀ t, u t ∈ H)
    (a : H) :
    ∃ᶠ z in 𝓝 a ×ˢ (atTop : Filter ℝ), z.1 • x = u z.2 • x := by
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨V, hV, W, hW, hs⟩ := mem_prod_iff.mp hU
  obtain ⟨T, hT⟩ := mem_atTop_sets.mp hW
  obtain ⟨t, ht, b, hb, he⟩ := hd.exists_smul_eq hH ho hu a hV T
  exact ⟨(b, t), hs ⟨hb, hT t ht⟩, he⟩

end TauCeti
