/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.RepresentationTheory.Continuous.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.RepresentationTheory.Continuous.Subrepresentation

/-!
# Invariant functionals on a single continuous orbit

A continuous orbit under a compact group can be averaged without assuming that the action is
continuous in operator norm, or even that other orbits are continuous. The average is fixed and
has the same value as the original vector under any continuous linear functional that is constant
on the orbit. Thus invariant functionals vanish on continuous orbits in invariant subspaces
without nonzero fixed vectors. Completeness is only needed on the subspace being averaged.

This gives the compact-stabilizer vanishing argument used for Fourier coefficients of theta
integrals in `New.Exchange.apply_eq_zero_of_forall_fixed_eq_zero` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Determinant/Exchange/NegativeIndices.lean).
Normalized Haar measure and integrability of continuous orbits come from
`TauCeti.haarProb` and `TauCeti.integrable_continuousMap`.
-/

public section

open MeasureTheory

namespace ContRepresentation

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- A continuous orbit of a compact group on a Banach space has a fixed vector with the same
value as its initial vector under every continuous linear functional constant on the orbit. -/
theorem exists_mem_invariants_forall_apply_eq_of_continuous_orbit [CompleteSpace V]
    (π : ContRepresentation 𝕜 G V) {v : V} (hv : Continuous fun g ↦ π g v) :
    ∃ w ∈ π.invariants, ∀ ℓ : V →L[𝕜] 𝕜, (∀ g, ℓ (π g v) = ℓ v) → ℓ w = ℓ v := by
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  have hi : Integrable (fun g ↦ π g v) (TauCeti.haarProb G) :=
    TauCeti.integrable_continuousMap G ⟨_, hv⟩
  refine ⟨∫ g, π g v ∂TauCeti.haarProb G, ?_, ?_⟩
  · intro h
    rw [← (π h).integral_comp_comm hi]
    simpa only [← mul_apply_eq_comp, ← map_mul] using
      integral_mul_left_eq_self (μ := TauCeti.haarProb G) (fun g ↦ π g v) h
  · intro ℓ hℓ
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
