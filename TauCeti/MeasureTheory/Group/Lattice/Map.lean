/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Lattice
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Measure.Haar.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Group.ContinuousAut.ClosedSubgroup

/-!
# Images of lattices under isomorphisms

An isomorphism `e : G ≃ₜ* G'` of topological groups carries lattices of `G` to lattices of `G'`,
for the image of the Haar measure. When `G` is second countable and locally compact, so is `G'`, and
lattices do not depend on the Haar measure, so `Γ` is a lattice exactly when `e(Γ)` is one, for any
two Haar measures. In particular automorphisms of `G` preserve lattices. The same holds for uniform
lattices.

Conjugation by `g` is an isomorphism from a subgroup `H` of a topological group to `g H g⁻¹`. So
`Γ ∩ H` is a lattice in `H` exactly when `g Γ g⁻¹ ∩ g H g⁻¹` is a lattice in `g H g⁻¹`.

## Main results

* `Subgroup.IsLattice.map`: the image of a lattice, for the image measure.
* `Subgroup.IsUniformLattice.map`: the same for uniform lattices.
* `ContinuousMulEquiv.isLattice_map_iff`: `e(Γ)` is a lattice exactly when `Γ` is, for arbitrary
  Haar measures on the two groups.
* `ContinuousMulEquiv.isUniformLattice_map_iff`: the same for uniform lattices.
* `Subgroup.isLattice_subgroupOf_iff_of_conjAct_smul_eq`: the lattice condition on the intersection
  with a subgroup, for conjugate pairs of subgroups.
* `Subgroup.isUniformLattice_subgroupOf_iff_of_conjAct_smul_eq`: the same for uniform lattices.
-/

public section

open MeasureTheory
open scoped Pointwise

variable {G G' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [MeasurableSpace G']
  [BorelSpace G'] {Γ : Subgroup G} {μ : Measure G}

/-- **An isomorphism of topological groups carries lattices to lattices**, for the image of the
Haar measure. -/
theorem Subgroup.IsLattice.map (h : Γ.IsLattice μ) (e : G ≃ₜ* G') :
    (Γ.map (e : G →* G')).IsLattice (μ.map e) := by
  have := h.isHaarMeasure
  have := h.isMulRightInvariant
  have := h.discreteTopology
  have he : Measurable e := e.continuous.measurable
  obtain ⟨s, hs, hμs⟩ := h.exists_isFundamentalDomain_measure_lt_top
  have hsymm : MeasurePreserving e.symm (μ.map e) μ :=
    MeasurePreserving.symm e.toHomeomorph.toMeasurableEquiv
      ⟨he, rfl⟩
  refine ⟨e.isHaarMeasure_map μ,
    Measure.isMulRightInvariant_map e.toMulEquiv.toMulHom he e.surjective, ?_, e.symm ⁻¹' s, ?_, ?_⟩
  · exact (e.toHomeomorph.image (Γ : Set G)).discreteTopology
  · let f : Γ ≃* Γ.map (e : G →* G') := Γ.equivMapOfInjective _ e.injective
    refine hs.preimage_of_equiv hsymm.quasiMeasurePreserving
      (e := (Γ.equivOp.symm.trans (f.toEquiv.trans (Subgroup.equivOp _)))) (Equiv.bijective _)
      fun g x ↦ ?_
    apply e.injective
    simp [f, Subgroup.smul_def]
  · rwa [hsymm.measure_preimage hs.nullMeasurableSet]

/-- An isomorphism of topological groups carries uniform lattices to uniform lattices, for the
image of the Haar measure. -/
theorem Subgroup.IsUniformLattice.map (h : Γ.IsUniformLattice μ) (e : G ≃ₜ* G') :
    (Γ.map (e : G →* G')).IsUniformLattice (μ.map e) := by
  obtain ⟨K, hK, hKΓ⟩ := h.exists_isCompact_mul_eq_univ
  refine ⟨h.toIsLattice.map e, e '' K, hK.image e.continuous, ?_⟩
  rw [Subgroup.coe_map, MonoidHom.coe_ofClass, ← Set.image_mul, hKΓ, Set.image_univ,
    e.surjective.range_eq]

namespace ContinuousMulEquiv

/-- **An isomorphism of topological groups preserves and reflects lattices.** The Haar measures on
the two groups are arbitrary. -/
theorem isLattice_map_iff [LocallyCompactSpace G] [SecondCountableTopology G] (e : G ≃ₜ* G')
    [μ.IsHaarMeasure] {ν : Measure G'} [ν.IsHaarMeasure] :
    (Γ.map (e : G →* G')).IsLattice ν ↔ Γ.IsLattice μ :=
  e.map_iff_of_isHaarMeasure (P := Subgroup.IsLattice) (P' := Subgroup.IsLattice)
    (fun h ↦ h.map e) (fun h ↦ h.map e.symm) (fun h ↦ h.of_isHaarMeasure)
    fun h ↦ h.of_isHaarMeasure

/-- **An isomorphism of topological groups preserves and reflects uniform lattices.** The Haar
measures on the two groups are arbitrary. -/
theorem isUniformLattice_map_iff [LocallyCompactSpace G] [SecondCountableTopology G] (e : G ≃ₜ* G')
    [μ.IsHaarMeasure] {ν : Measure G'} [ν.IsHaarMeasure] :
    (Γ.map (e : G →* G')).IsUniformLattice ν ↔ Γ.IsUniformLattice μ :=
  e.map_iff_of_isHaarMeasure (P := Subgroup.IsUniformLattice) (P' := Subgroup.IsUniformLattice)
    (fun h ↦ h.map e) (fun h ↦ h.map e.symm) (fun h ↦ h.of_isHaarMeasure)
    fun h ↦ h.of_isHaarMeasure

end ContinuousMulEquiv

namespace Subgroup

/-! ### Intersections with conjugate subgroups -/

variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  {H H' Δ Δ' : Subgroup L} {g : L} [LocallyCompactSpace H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] [MeasurableSpace H'] [BorelSpace H']
  {μH : Measure H} [μH.IsHaarMeasure] {ν : Measure H'} [ν.IsHaarMeasure]

/-- **Lattices in conjugate subgroups.** If `Δ' = g Δ g⁻¹` and `H' = g H g⁻¹`, then `Δ' ∩ H'` is a
lattice in `H'` exactly when `Δ ∩ H` is a lattice in `H`. The Haar measures on `H` and `H'` are
arbitrary. -/
theorem isLattice_subgroupOf_iff_of_conjAct_smul_eq (hΔ : ConjAct.toConjAct g • Δ = Δ')
    (hH : ConjAct.toConjAct g • H = H') :
    (Δ'.subgroupOf H').IsLattice ν ↔ (Δ.subgroupOf H).IsLattice μH := by
  have hmem (x : L) : x ∈ H' ↔ g⁻¹ * x * g ∈ H := by rw [← hH, mem_conjAct_smul_iff]
  rw [← TauCeti.ContinuousAut.map_conjOfSubgroups_subgroupOf hmem hΔ]
  exact (TauCeti.ContinuousAut.conjOfSubgroups g hmem).isLattice_map_iff

/-- **Uniform lattices in conjugate subgroups.** If `Δ' = g Δ g⁻¹` and `H' = g H g⁻¹`, then
`Δ' ∩ H'` is a uniform lattice in `H'` exactly when `Δ ∩ H` is a uniform lattice in `H`. The Haar
measures on `H` and `H'` are arbitrary. -/
theorem isUniformLattice_subgroupOf_iff_of_conjAct_smul_eq (hΔ : ConjAct.toConjAct g • Δ = Δ')
    (hH : ConjAct.toConjAct g • H = H') :
    (Δ'.subgroupOf H').IsUniformLattice ν ↔ (Δ.subgroupOf H).IsUniformLattice μH := by
  have hmem (x : L) : x ∈ H' ↔ g⁻¹ * x * g ∈ H := by rw [← hH, mem_conjAct_smul_iff]
  rw [← TauCeti.ContinuousAut.map_conjOfSubgroups_subgroupOf hmem hΔ]
  exact (TauCeti.ContinuousAut.conjOfSubgroups g hmem).isUniformLattice_map_iff

end Subgroup
