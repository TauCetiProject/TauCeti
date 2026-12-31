/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.OrbitalIntegral
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.MeasureTheory.Group.QuotientMeasure.Proper
import TauCeti.Topology.Algebra.Group.ConjAct
import TauCeti.Topology.Algebra.GroupAction.LocallyClosedOrbit

/-!
# Orbital measures of closed conjugacy classes

Let `G` be a second countable locally compact group, `γ ∈ G`, and `H` a closed unimodular subgroup
of the centralizer of `γ`. When the conjugacy class of `γ` is closed and `H` is cocompact in the
centralizer, the orbital measure of `H \ G` is finite on compact sets, so orbital integrals of
continuous functions with compact support converge.

## Main results

* `MeasureTheory.Measure.isFiniteMeasureOnCompacts_orbitalMeasure`: orbital measures of closed
  conjugacy classes are finite on compact sets.

## References

* R. Ranga Rao, *Orbital integrals in reductive groups*, Annals of Mathematics 96 (1972), 505–510.
-/

public section

open MeasureTheory Measure Set Topology

open scoped Pointwise

namespace MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

namespace Measure

variable {γ : G} (μ : Measure G)

/-- **Orbital integrals over a closed conjugacy class converge.** If the conjugacy class of `γ` is
closed and `H` is a closed unimodular cocompact subgroup of the centralizer of `γ`, the orbital
measure of `H \ G` is finite on compact sets. The measure on `G` need only be finite
on compact sets and invariant under `H`. -/
theorem isFiniteMeasureOnCompacts_orbitalMeasure {H : Subgroup G} [IsClosed (H : Set G)]
    [IsFiniteMeasureOnCompacts μ] [SMulInvariantMeasure H G μ]
    (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (hH : H ≤ Subgroup.centralizer {γ}) (hγ : IsClosed (conjugatesOf γ)) {C : Set G}
    (hC : IsCompact C) (hHC : (Subgroup.centralizer {γ} : Set G) ⊆ H * C) :
    IsFiniteMeasureOnCompacts (μ.orbitalMeasure ν hH) := by
  refine ⟨fun Ω hΩ ↦ ?_⟩
  have horb : MulAction.orbit (ConjAct G) γ = conjugatesOf γ := by
    ext x
    exact ConjAct.mem_orbit_conjAct.trans isConj_comm
  obtain ⟨D, hD, hΩD⟩ := TauCeti.exists_isCompact_subset_image_smul_of_isLocallyClosed
    (G := ConjAct G) (x := γ) (horb ▸ hγ.isLocallyClosed) (K := Ω ∩ conjugatesOf γ)
    (hΩ.inter_right hγ) (horb ▸ inter_subset_right)
  rw [orbitalMeasure_apply _ _ _ hΩ.measurableSet]
  have : LocallyCompactSpace H := ‹IsClosed (H : Set G)›.locallyCompactSpace
  have : ν.IsInvInvariant := isInvInvariant_of_isMulRightInvariant ν
  have : HasOrbitCutoff ν G := Subgroup.hasOrbitCutoff_of_isClosed ν
  refine cutoffMeasure_lt_top_of_forall_exists_smul_mem
    (hC.mul (hD.image TauCeti.continuous_ofConjAct).inv) fun x hx ↦ ?_
  obtain ⟨d, hd, hdx⟩ := hΩD ⟨hx, isConj_iff.2 ⟨x⁻¹, by simp⟩⟩
  simp only [ConjAct.smul_def] at hdx
  -- `x` and `d⁻¹` conjugate `γ` to the same element, so `x d` centralizes `γ`.
  have hcent : x * ConjAct.ofConjAct d ∈ Subgroup.centralizer {γ} :=
    Subgroup.mul_mem_centralizer_singleton_iff.2 hdx.symm
  obtain ⟨h, hh, c, hc, hhc⟩ := hHC hcent
  refine ⟨⟨h, hh⟩⁻¹, c, hc, _, inv_mem_inv.2 (mem_image_of_mem _ hd), ?_⟩
  rw [mul_inv_eq_iff_eq_mul, Subgroup.smul_def, smul_eq_mul, mul_assoc, ← hhc]
  simp

end Measure

end MeasureTheory
