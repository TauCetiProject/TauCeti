/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Stabilizer
public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.InductiveLimit
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Path

/-!
# Paths and compact families in the compactly supported isotopy stabilizer

Let `σ` be a smooth differential form on a manifold `M`, which need not be compact. The group
`TauCeti.SmoothForm.compactIsotopyStabilizer σ` of final diffeomorphisms of compactly supported
`σ`-preserving isotopies (for a symplectic form, `Symp_(c,0)(M, σ)`) carries the inductive limit
topology of `Diffeomorph.compactSupportTopology`: the finest group topology for which the subgroups
of the elements equal to the identity outside a compact set `K`, with their weak Whitney (`C^∞`)
topologies, are continuously included. This file records two facts about it, which use nothing about
`σ` beyond the definition of the subgroup.

* A compactly supported `σ`-preserving isotopy is a continuous path of this group, so the group is
  path connected.
* On a σ-compact manifold a family of elements parametrized by a compact space is continuous
  exactly when it is continuous for the weak Whitney topology and has common compact support.

## Main results

* `TauCeti.Diffeotopy.continuous_timeSlice_compactSupportTopology`: a compactly supported diffeotopy
  through a group of diffeomorphisms is a continuous path of this group for the inductive limit
  topology.
* `TauCeti.SmoothForm.pathConnectedSpace_compactIsotopyStabilizer`: the compactly supported
  isotopy stabilizer is path connected.
* `TauCeti.SmoothForm.continuous_compactIsotopyStabilizer_iff_exists_isCompact`: compact families
  in the compactly supported isotopy stabilizer.

## References

* Augustin Banyaga, *The Structure of Classical Diffeomorphism Groups*, Kluwer, 1997,
  Chapter 4.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold Topology TauCeti.DiffeomorphCompactSupport
  TauCeti.FixingSubgroupWeakWhitney TauCeti.ManifoldWeakWhitney

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- A diffeotopy which is the identity outside a compact set at every time, and whose time slices
lie in a group `G` of diffeomorphisms, moves continuously in `G` for the inductive limit
topology. -/
theorem Diffeotopy.continuous_timeSlice_compactSupportTopology {n : ℕ∞ω} [IsManifold J n M]
    (Φ : Diffeotopy J n M) {K : Set M} (hK : IsCompact K)
    (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ) {G : Subgroup (M ≃ₘ^n⟮J, J⟯ M)}
    (hG : ∀ t, Φ.timeSlice t ∈ G) :
    Continuous fun t ↦ (⟨Φ.timeSlice t, hG t⟩ : G) :=
  Diffeomorph.continuous_compactSupportTopology_of_forall_mem_fixingSubgroup hK
    (fun t ↦ Diffeomorph.mem_fixingSubgroup_of_forall fun x hx ↦ by
      simpa only [Diffeotopy.timeSlice_apply, id_eq] using hΦK t hx)
    Φ.continuous_toContMDiffMap_timeSlice

namespace SmoothForm

variable [IsManifold J ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
  {σ : SmoothForm J M F k}

/-- **`Symp_(c,0)` is path connected.** The endpoints of the compactly supported isotopies
preserving a smooth form `σ` form a path connected group for the inductive limit topology: such an
isotopy is itself a path from the identity to its endpoint. -/
theorem pathConnectedSpace_compactIsotopyStabilizer :
    PathConnectedSpace (compactIsotopyStabilizer σ) := by
  have hjoin (φ : compactIsotopyStabilizer σ) : Joined 1 φ := by
    obtain ⟨φ, hφ⟩ := φ
    obtain ⟨Φ, ⟨K, hK, hΦK⟩, hΦ, rfl⟩ := mem_compactIsotopyStabilizer.1 hφ
    let u : unitInterval → compactIsotopyStabilizer σ := fun t ↦
      ⟨Φ.timeSlice t, timeSlice_mem_compactIsotopyStabilizer hK hΦK hΦ t⟩
    have hu : Continuous u := Φ.continuous_timeSlice_compactSupportTopology hK hΦK _
    exact ⟨⟨⟨u, hu⟩, Subtype.ext Φ.timeSlice_zero, Subtype.ext Φ.final_def.symm⟩⟩
  exact ⟨⟨1⟩, fun φ ψ ↦ (hjoin φ).symm.trans (hjoin ψ)⟩

/-- **Compact families in `Symp_(c,0)`.** On a σ-compact manifold, a family of endpoints of
compactly supported `σ`-preserving isotopies, parametrized by a compact space, is continuous for the
inductive limit topology exactly when it is continuous for the weak Whitney topology and all its
members are the identity outside one compact set. -/
theorem continuous_compactIsotopyStabilizer_iff_exists_isCompact [LocallyCompactSpace E]
    [T2Space M] [SigmaCompactSpace M] {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {u : Y → compactIsotopyStabilizer σ} :
    Continuous u ↔
      (∃ K, IsCompact K ∧ ∀ y, (u y : M ≃ₘ⟮J, J⟯ M) ∈ Diffeomorph.fixingSubgroup Kᶜ) ∧
        Continuous fun y ↦ (u y : M ≃ₘ⟮J, J⟯ M).toContMDiffMap :=
  Diffeomorph.continuous_compactSupportTopology_iff_exists_isCompact fun y ↦
    exists_isCompact_mem_fixingSubgroup_of_mem_compactIsotopyStabilizer (u y).property

end SmoothForm

end TauCeti
