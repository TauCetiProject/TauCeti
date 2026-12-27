/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.RepresentationTheory.Continuous.Subrepresentation

/-!
# Invariant functionals on a single continuous orbit

A continuous orbit under a compact group can be averaged without assuming that the action is
continuous in operator norm, or even that other orbits are continuous. The average is fixed
(`ContRepresentation.integral_apply_mem_invariants`) and has the same value as the original vector
under any continuous linear functional that is constant on the orbit. Thus invariant functionals
vanish on continuous orbits in invariant subspaces without nonzero fixed vectors. Completeness is
only needed on the subspace being averaged.

If the action is jointly continuous and no nonzero bounded functional is invariant, then every
bounded functional has mean zero over every orbit
(`TauCeti.ContinuousRep.integral_apply_eq_zero_of_forall_invariant_eq_zero`).

This gives the compact-stabilizer vanishing argument used for Fourier coefficients of theta
integrals in `New.Exchange.apply_eq_zero_of_forall_fixed_eq_zero` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Determinant/Exchange/NegativeIndices.lean).
Normalized Haar measure and integrability of continuous orbits come from
`TauCeti.haarProb` and `TauCeti.integrable_continuousMap`.

`TauCeti.ContinuousRep.integral_apply_eq_zero_of_forall_invariant_eq_zero` is adapted from the
averaging step of `New.Exchange.integral_theta_pairWeil_stabilizer_eq_zero` in
`src/New/Determinant/Exchange/NegativeIndices.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from grh-lean above), stated there for the Weil representation.
-/

public section

open MeasureTheory

namespace ContRepresentation

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- The Haar average `∫ g, π g v` of a continuous orbit of a compact group on a Banach space is a
fixed vector. -/
theorem integral_apply_mem_invariants [CompleteSpace V] [NormedSpace ℝ V]
    (π : ContRepresentation 𝕜 G V) {v : V} (hv : Continuous fun g ↦ π g v) :
    ∫ g, π g v ∂TauCeti.haarProb G ∈ π.invariants := by
  have hi : Integrable (fun g ↦ π g v) (TauCeti.haarProb G) :=
    TauCeti.integrable_continuousMap G ⟨_, hv⟩
  intro h
  rw [← (π h).integral_comp_comm hi]
  simpa only [← mul_apply_eq_comp, ← map_mul] using
    integral_mul_left_eq_self (μ := TauCeti.haarProb G) (fun g ↦ π g v) h

/-- A continuous orbit of a compact group on a Banach space has a fixed vector with the same
value as its initial vector under every continuous linear functional constant on the orbit. -/
theorem exists_mem_invariants_forall_apply_eq_of_continuous_orbit [CompleteSpace V]
    (π : ContRepresentation 𝕜 G V) {v : V} (hv : Continuous fun g ↦ π g v) :
    ∃ w ∈ π.invariants, ∀ ℓ : V →L[𝕜] 𝕜, (∀ g, ℓ (π g v) = ℓ v) → ℓ w = ℓ v := by
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  have hi : Integrable (fun g ↦ π g v) (TauCeti.haarProb G) :=
    TauCeti.integrable_continuousMap G ⟨_, hv⟩
  refine ⟨∫ g, π g v ∂TauCeti.haarProb G, π.integral_apply_mem_invariants hv, fun ℓ hℓ ↦ ?_⟩
  rw [← ℓ.integral_comp_comm hi]
  simp [hℓ]

/-- A bounded functional constant on the orbit of `v` vanishes at `v` if that orbit is continuous
and lies in a complete invariant subspace with no nonzero fixed vectors. The ambient space need
not be complete; in particular a finite-dimensional invariant subspace suffices. -/
theorem apply_eq_zero_of_forall_fixed_eq_zero (π : ContRepresentation 𝕜 G V)
    {W : Submodule 𝕜 V} [CompleteSpace W] (hW : ∀ g, ∀ w ∈ W, π g w ∈ W)
    (hfixed : W ⊓ π.invariants = ⊥) {v : W} (hv : Continuous fun g ↦ π g (v : V))
    (ℓ : V →L[𝕜] 𝕜) (hℓ : ∀ g, ℓ (π g (v : V)) = ℓ v) : ℓ v = 0 := by
  -- Average in the invariant subspace itself, so the ambient space need not be complete.
  let σ := π.subrepresentation W hW
  have hvσ : Continuous fun g ↦ σ g v := by
    rw [Topology.IsInducing.subtypeVal.continuous_iff]
    simpa only [Function.comp_def, σ, coe_subrepresentation_apply] using hv
  obtain ⟨w, hw, h⟩ := σ.exists_mem_invariants_forall_apply_eq_of_continuous_orbit hvσ
  have hw₀ : (w : V) = 0 := by
    have hw' : (w : V) ∈ W ⊓ π.invariants :=
      ⟨w.property, mem_invariants_subrepresentation.mp hw⟩
    rwa [hfixed, Submodule.mem_bot] at hw'
  have he := h (ℓ.comp W.subtypeL) (by
    simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, σ,
      coe_subrepresentation_apply] using hℓ)
  simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hw₀, map_zero] using he.symm

end ContRepresentation

namespace TauCeti

/-- Let a compact group act jointly continuously on a normed space `V` on which every invariant
bounded functional is zero. Then every bounded functional `ℓ` has mean zero over every orbit:
`∫ ℓ (ρ g v) dg = 0` for the normalized Haar measure. -/
theorem ContinuousRep.integral_apply_eq_zero_of_forall_invariant_eq_zero {𝕜 G V : Type*}
    [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (ρ : ContinuousRep G 𝕜 V)
    (hρ : ∀ ℓ : V →L[𝕜] 𝕜, (∀ g v, ℓ (ρ g v) = ℓ v) → ℓ = 0) (ℓ : V →L[𝕜] 𝕜) (v : V) :
    ∫ g, ℓ (ρ g v) ∂haarProb G = 0 := by
  -- The orbit functions `g ↦ ℓ (ρ g v)` depend continuously on `v`, uniformly in `g`, so their
  -- mean is a bounded functional of `v`. It is invariant, hence zero.
  let F : C(V × G, 𝕜) := ⟨fun p ↦ ℓ (ρ p.2 p.1), by fun_prop⟩
  let orbit : V →L[𝕜] C(G, 𝕜) :=
    { toFun := F.curry
      map_add' := fun v w ↦ by ext g; simp [F]
      map_smul' := fun c v ↦ by ext g; simp [F]
      cont := F.curry.continuous }
  have h_mean (v : V) : (haarAverage G (𝕜 := 𝕜)).comp orbit v =
      ∫ g, ℓ (ρ g v) ∂haarProb G := by
    simp [haarAverage_apply, orbit, F]
  suffices h : (haarAverage G (𝕜 := 𝕜)).comp orbit = 0 by
    rw [← h_mean, h, zero_apply]
  refine hρ _ fun h v ↦ ?_
  rw [h_mean, h_mean]
  simpa only [map_mul, mul_apply_eq_comp] using
    integral_mul_right_eq_self (μ := haarProb G) (fun g ↦ ℓ (ρ g v)) h

end TauCeti
