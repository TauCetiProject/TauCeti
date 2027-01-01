/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Lattice
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Trim
import TauCeti.Dynamics.Ergodic.Action.Map
import TauCeti.Dynamics.Ergodic.Action.QuotientProbability
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Group.ModularCharacter.FiniteCovolume
import TauCeti.MeasureTheory.Group.OrbitSection
import TauCeti.MeasureTheory.Group.QuotientMeasure.Discrete
import TauCeti.Topology.Algebra.GroupAction.Covering
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Lattice stabilizers of orbits of finite volume

Consider an action of a second-countable locally compact group on a Hausdorff space.
Assume that open sets are measurable. Suppose the orbit map at a point is continuous,
the stabilizer is discrete and an invariant measure gives the orbit positive finite mass.
Then the stabilizer is a lattice. The action away from the orbit need not be continuous.

Pass to the Borel measure on the orbit. A measurable section gives almost everywhere
measurability of each translation on this orbit. Transfer the invariant measure to
the quotient by the stabilizer. Inversion exchanges left and right cosets, so the
right quotient carries a finite right invariant measure. The Haar lift of this
measure gives a fundamental domain of finite measure.

## References

For the orbit measure argument see G. A. Margulis and G. M. Tomanov,
*Invariant measures for actions of unipotent groups over local fields on homogeneous spaces*,
Invent. Math. 116 (1994), §10, pp. 386–387.
-/

public section

open MeasureTheory MulAction Set
open scoped ENNReal

variable {G : Type*} [Group G] [MeasurableSpace G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [BorelSpace G] [SecondCountableTopology G]

/-- Let `G` be a second-countable locally compact Hausdorff group with its Borel σ-algebra.
If the left coset space of a discrete subgroup `Γ` has a finite nonzero invariant measure,
then `Γ` is a lattice for every Haar measure on `G`. -/
theorem Subgroup.isLattice_of_smulInvariantMeasure [T2Space G] (Γ : Subgroup G)
    [DiscreteTopology Γ] (ν : Measure (G ⧸ Γ)) [SMulInvariantMeasure G (G ⧸ Γ) ν]
    [IsFiniteMeasure ν] [NeZero ν] (m : Measure G) [m.IsHaarMeasure] :
    Γ.IsLattice m := by
  have : IsClosed (Γ : Set G) := Γ.isClosed_of_discreteTopology
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace G
  have : SecondCountableTopology (G ⧸ Γ) :=
    Topology.IsOpenQuotientMap.secondCountableTopology QuotientGroup.isOpenQuotientMap_mk
  let e : (G ⧸ Γ) ≃ₜ orbitRel.Quotient Γ G :=
    (QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel Γ).symm
  have he : MeasurableEmbedding e := e.measurableEmbedding
  let κ := ν.map e
  have : NeZero κ := ⟨(Measure.map_ne_zero_iff he.measurable.aemeasurable).mpr (NeZero.ne ν)⟩
  have : SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient Γ G) κ := by
    refine (he.smulInvariantMeasure_map_iff_of_surjective
      (φ := fun g : G ↦ MulOpposite.op g⁻¹) ?_ ?_).mpr inferInstance
    · exact fun t ↦ ⟨t.unop⁻¹, by simp⟩
    · intro g q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      -- Inversion takes left translation by g to right translation by its inverse.
      dsimp only [e]
      rw [MulAction.Quotient.smul_coe, smul_eq_mul,
        QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel_symm_mk,
        QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel_symm_mk, mul_inv_rev]
      rfl
  obtain ⟨m', hm', hκ⟩ := Γ.exists_isHaarMeasure_quotientMeasureEqMeasurePreimage κ
  obtain ⟨s, -, hs⟩ := Γ.exists_isFundamentalDomain_mul_left m'
  have hfin : m' s < ∞ := by
    have h := hs.projection_respects_measure_apply κ MeasurableSet.univ
    rw [preimage_univ, univ_inter] at h
    exact h ▸ measure_lt_top κ univ
  have : Countable Γ := countable_of_Lindelof_of_discrete
  have := hs.isMulRightInvariant_of_measure_ne_top hfin.ne
  apply Subgroup.IsLattice.of_isHaarMeasure (μ := m')
  exact Subgroup.isLattice_iff_discreteTopology_and_exists_isFundamentalDomain_measure_lt_top.mpr
    ⟨inferInstance, s, hs, hfin⟩

namespace MulAction

variable {X : Type*} [MeasurableSpace X] [MulAction G X] {μ : Measure X} {y : X}
  [SMulInvariantMeasure G X μ]

/-- Let a second-countable locally compact group act on a Hausdorff space with measurable
open sets. Suppose the orbit map at `y` is continuous. If an invariant measure gives this
orbit positive finite mass and the stabilizer of `y` is discrete, the stabilizer is a
lattice for every Haar measure. -/
theorem isLattice_stabilizer_of_orbit
    [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]
    [DiscreteTopology (stabilizer G y)] (hc : Continuous (fun g : G ↦ g • y))
    (hpos : 0 < μ (orbit G y)) (hfin : μ (orbit G y) < ∞)
    (m : Measure G) [m.IsHaarMeasure] :
    (stabilizer G y).IsLattice m := by
  have := ContinuousAt.t2Space_of_discreteTopology_stabilizer hc.continuousAt
  have hO := measurableSet_orbit G y hc
  let ρ := μ.restrict (orbit G y)
  have : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr hfin.ne
  have hρ : ρ ≠ 0 := mt Measure.restrict_eq_zero.mp hpos.ne'
  have : SMulInvariantMeasure G X ρ := by
    apply SMulInvariantMeasure.restrict hO
    intro g
    rw [Set.preimage_smul, smul_orbit]
  have hcompl : ρ (orbit G y)ᶜ = 0 := by
    simp [ρ, Measure.restrict_apply hO.compl]
  -- The given σ-algebra may be finer than the Borel σ-algebra. Record the facts about
  -- `ρ` before passing to the Borel σ-algebra, where `hc.measurable` applies.
  have hb : borel X ≤ ‹MeasurableSpace X› := OpensMeasurableSpace.borel_le
  let ν := ρ.trim hb
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  have : NeZero ν :=
    ⟨Measure.measure_univ_pos.mp ((Measure.measure_univ_pos.mpr hρ).trans_le (le_trim hb))⟩
  have hν : ν (orbit G y)ᶜ = 0 :=
    (trim_measurableSet_eq (μ := ρ) hb (measurableSet_orbit G y hc).compl).trans hcompl
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace G
  obtain ⟨σ, hσ, hs⟩ := TauCeti.exists_measurable_orbit_section G y hc
  have : SMulInvariantMeasure G X ν := by
    constructor
    intro g S hS
    have hm : AEMeasurable (g • ·) ν := by
      refine ⟨fun x ↦ (g * σ x) • y, hc.measurable.comp ((measurable_const_mul g).comp hσ), ?_⟩
      filter_upwards [show ∀ᵐ x ∂ν, x ∈ orbit G y from mem_ae_iff.mpr hν] with x hx
      rw [mul_smul, hs x hx]
    rw [trim_nullMeasurableSet_eq hb (hm.nullMeasurable hS), measure_preimage_smul ρ,
      trim_measurableSet_eq hb hS]
  have : IsClosed (stabilizer G y : Set G) :=
    (stabilizer G y).isClosed_of_discreteTopology
  have : SecondCountableTopology (G ⧸ stabilizer G y) :=
    Topology.IsOpenQuotientMap.secondCountableTopology QuotientGroup.isOpenQuotientMap_mk
  obtain ⟨η, hη, hp⟩ :=
    exists_smulInvariantMeasure_measurePreserving_ofQuotientStabilizer hc hν
  have : IsFiniteMeasure η := (Measure.isFiniteMeasure_map_iff hp.measurable.aemeasurable).mp
    (by rw [hp.map_eq]; infer_instance)
  have : NeZero η := ⟨(Measure.map_ne_zero_iff hp.measurable.aemeasurable).mp
    (by rw [hp.map_eq]; exact NeZero.ne ν)⟩
  exact (stabilizer G y).isLattice_of_smulInvariantMeasure η m

end MulAction
