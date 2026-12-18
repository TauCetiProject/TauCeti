/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Connected
public import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Dynamics.Ergodic.Action.AEInvariants
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# An ergodic measure on a single component orbit

Let a connected subgroup act ergodically and let a σ-compact subgroup `H`
contain it. Suppose that `H` has countably many components. If an `H`-orbit
has positive measure, an orbit of the identity component of `H` has full
measure. This reduces the support argument to a connected subgroup.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §3.
-/

public section

open Filter Set MeasureTheory MulAction Topology

namespace MulAction

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MulAction G X] {U H : Subgroup G}

variable [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [ContinuousSMul G X] {ν : Measure X}

omit [IsTopologicalGroup G] in
/-- A positive-measure orbit of a σ-compact group containing the acting group
has full measure. -/
theorem measure_compl_orbit_eq_zero_of_le [SigmaCompactSpace H] [ErgodicSMul U X ν]
    (hUH : U ≤ H) {y : X}
    (hy : ν (orbit H y) ≠ 0) : ν (orbit H y)ᶜ = 0 := by
  have hi (u : U) : (fun z ↦ u • z) ⁻¹' orbit H y =ᵐ[ν] orbit H y := by
    have he (z : X) : u • z = Subgroup.inclusion hUH u • z := by
      rw [Subgroup.smul_def, Subgroup.smul_def (Subgroup.inclusion hUH u),
        Subgroup.coe_inclusion]
    simp_rw [he]
    rw [Set.preimage_smul, MulAction.smul_orbit]
  exact ae_iff.mp (ae_mem_of_forall_preimage_smul_ae_eq_of_measure_ne_zero
    (measurableSet_orbit H y).nullMeasurableSet hi hy)

variable [SigmaCompactSpace H] [Countable (H ⧸ Subgroup.connectedComponentOfOne H)]
  [ConnectedSpace U] [ErgodicSMul U X ν]

/-- If the orbit of `y` under the σ-compact subgroup `H` has positive measure,
some point of that orbit has an identity-component orbit of full measure.
Here `H` has countably many components and contains the connected subgroup
`U` that acts ergodically. -/
theorem exists_mem_orbit_measure_compl_orbit_ambientConnectedComponentOfOne_eq_zero
    (hUH : U ≤ H) {y : X} (hy : ν (orbit H y) ≠ 0) :
    ∃ x ∈ orbit H y, ν (orbit H.ambientConnectedComponentOfOne x)ᶜ = 0 := by
  obtain ⟨x, hx, he⟩ :=
    exists_orbit_eq_iUnion_orbit_ambientConnectedComponentOfOne H y
  rw [he] at hy
  obtain ⟨c, hc⟩ := exists_measure_pos_of_not_measure_iUnion_null hy
  have : SigmaCompactSpace H.ambientConnectedComponentOfOne := by
    apply isSigmaCompact_iff_sigmaCompactSpace.mp
    rw [Subgroup.coe_ambientConnectedComponentOfOne, connectedComponentIn_eq_image H.one_mem]
    exact IsSigmaCompact.image (continuous_subtypeVal : Continuous (Subtype.val : H → G))
      (isSigmaCompact_iff_sigmaCompactSpace.mpr
        (Subgroup.isClosed_connectedComponentOfOne (G := H)).sigmaCompactSpace)
  exact ⟨x c, hx c, measure_compl_orbit_eq_zero_of_le
    (Subgroup.le_ambientConnectedComponentOfOne hUH) hc.ne'⟩

/-- A single orbit of a closed subgroup that carries the ergodic measure
can be reduced to an orbit of a closed connected subgroup. -/
theorem exists_isClosed_connectedSpace_subgroup_measure_compl_orbit_eq_zero
    (hH : IsClosed (H : Set G)) (hUH : U ≤ H)
    (y : X) (hy : ν (orbit H y)ᶜ = 0) :
    ∃ (L : Subgroup G) (x : X), U ≤ L ∧ L ≤ H ∧ IsClosed (L : Set G) ∧
      ConnectedSpace L ∧ x ∈ orbit H y ∧ ν (orbit L x)ᶜ = 0 := by
  suffices ∃ x ∈ orbit H y, ν (orbit H.ambientConnectedComponentOfOne x)ᶜ = 0 by
    obtain ⟨x, hx, hx'⟩ := this
    exact ⟨H.ambientConnectedComponentOfOne, x, Subgroup.le_ambientConnectedComponentOfOne hUH,
      H.ambientConnectedComponentOfOne_le, Subgroup.isClosed_ambientConnectedComponentOfOne hH,
      inferInstance, hx, hx'⟩
  by_cases hν : ν = 0
  · exact ⟨y, mem_orbit_self y, by simp [hν]⟩
  have : NeZero ν := ⟨hν⟩
  apply exists_mem_orbit_measure_compl_orbit_ambientConnectedComponentOfOne_eq_zero hUH
  have ha : ∀ᵐ z ∂ν, z ∈ orbit H y := ae_iff.mpr hy
  exact frequently_ae_iff.mp ha.frequently

end MulAction
