/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.ExtendFrom
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Topology.Connected.Basic

/-!
# Extending lifts through finite maps over a discrete set

Let `K` be a regular Hausdorff space, `Y` a Hausdorff space and `v : K → Y` a finite map, that is, a
continuous closed map with finite fibres, for example a continuous map with finite fibres from a
compact Hausdorff space to a Hausdorff one. Let `w : X → Y` be a continuous map from a manifold of
real dimension greater than one. A continuous lift of `w` through `v` defined off a closed discrete
subset of `X` extends to a continuous lift on all of `X`
(`TauCeti.exists_continuous_eqOn_comp_eq_of_mem_codiscrete`).

Near a removed point `x` the lift tends to the finite fibre `v⁻¹(w x)`, because `v` is closed. As
`x` has arbitrarily small neighbourhoods which stay connected when `x` is removed
(`TauCeti.exists_mem_nhds_subset_isConnected_sdiff_singleton`), the lift tends to a single point of
the fibre (`Filter.Tendsto.exists_mem_tendsto_nhds`). On Riemann surfaces the extension is
holomorphic as soon as the lift is, by the removable singularity theorem.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- **A lift through a finite map extends over a closed discrete set.** Let `X` be a manifold
modelled on a real normed space of dimension greater than one, `K` a regular Hausdorff space, `Y` a
Hausdorff space, `v : K → Y` a continuous closed map with finite fibres, and `w : X → Y`
continuous. If `φ` is continuous on a codiscrete set `A`, with
`v ∘ φ = w` on `A`, then some continuous `ψ : X → K` agrees with `φ` on `A` and satisfies
`v ∘ ψ = w` everywhere. -/
theorem exists_continuous_eqOn_comp_eq_of_mem_codiscrete {E X K Y : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X] [TopologicalSpace K] [T3Space K]
    [TopologicalSpace Y] [T2Space Y] (hE : 1 < Module.rank ℝ E) {v : K → Y} (hv : Continuous v)
    (hvc : IsClosedMap v) (hfib : ∀ y, (v ⁻¹' {y}).Finite) {w : X → Y} (hw : Continuous w)
    {A : Set X} (hA : A ∈ codiscrete X) {φ : X → K} (hφ : ContinuousOn φ A)
    (h : EqOn (v ∘ φ) w A) : ∃ ψ : X → K, Continuous ψ ∧ EqOn ψ φ A ∧ v ∘ ψ = w := by
  have hAx (x : X) : A ∈ 𝓝[≠] x := mem_codiscrete_iff_forall_mem_nhdsNE.1 hA x
  -- Every punctured neighbourhood contains a connected one inside `A`.
  have hsmall (x : X) (s : Set X) (hs : s ∈ 𝓝[≠] x) :
      ∃ t ∈ 𝓝[≠] x, t ⊆ s ∩ A ∧ IsConnected t := by
    obtain ⟨V, hVx, hVs, hV⟩ := exists_mem_nhds_subset_isConnected_sdiff_singleton hE x
      (mem_nhdsWithin_iff_eventually.1 (inter_mem hs (hAx x)))
    exact ⟨V \ {x}, inter_mem (mem_nhdsWithin_of_mem_nhds hVx) self_mem_nhdsWithin,
      fun z hz ↦ hVs hz.1 hz.2, hV⟩
  have hne (x : X) : (𝓝[≠] x).NeBot := forall_mem_nonempty_iff_neBot.1 fun s hs ↦ by
    obtain ⟨t, -, hts, ht⟩ := hsmall x s hs
    exact ht.nonempty.mono (hts.trans inter_subset_left)
  -- So the lift has a limit at every point.
  have hlim (x : X) : ∃ a, Tendsto φ (𝓝[≠] x) (𝓝 a) := by
    have hfibre : Tendsto φ (𝓝[≠] x) (𝓝ˢ (v ⁻¹' {w x})) :=
      (tendsto_comap_iff.2 ((hw.continuousAt.mono_left nhdsWithin_le_nhds).congr'
        (mem_of_superset (hAx x) fun z hz ↦ (h hz).symm))).mono_right hvc.comap_nhds_le
    obtain ⟨a, -, ha⟩ := hfibre.exists_mem_tendsto_nhds (hfib _) fun s hs ↦ by
      obtain ⟨t, ht, hts, htc⟩ := hsmall x s hs
      exact ⟨t, ht, hts.trans inter_subset_left,
        htc.isPreconnected.image φ (hφ.mono (hts.trans inter_subset_right))⟩
    exact ⟨a, ha⟩
  have hAd : Dense A := fun x ↦ mem_closure_iff_nhdsWithin_neBot.2 <|
    (hne x).mono <| le_inf nhdsWithin_le_nhds <| le_principal_iff.2 (hAx x)
  have hψ : Continuous (extendFrom A φ) := continuous_extendFrom hAd fun x ↦ by
    by_cases hx : x ∈ A
    · exact ⟨φ x, hφ x hx⟩
    · obtain ⟨a, ha⟩ := hlim x
      exact ⟨a, ha.mono_left (nhdsWithin_mono x fun z hz ↦ ne_of_mem_of_not_mem hz hx)⟩
  have heq : EqOn (extendFrom A φ) φ A := extendFrom_extends hφ
  exact ⟨_, hψ, heq, (hv.comp hψ).ext_on hAd hw fun x hx ↦ (congrArg v (heq hx)).trans (h hx)⟩

end TauCeti
