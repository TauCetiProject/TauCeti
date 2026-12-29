/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Lattice
public import TauCeti.MeasureTheory.Group.OrbitLift.Basic
import TauCeti.Dynamics.Ergodic.Conservative
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Group.OrbitLift.FundamentalDomain
import TauCeti.MeasureTheory.Group.OrbitLift.Haar
import TauCeti.MeasureTheory.Group.OrbitSection
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Instances.NNReal
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Lattice stabilizers of orbits of finite volume

A finite nonzero invariant measure on an orbit with discrete stabilizer lifts to a Haar
measure. The modular character is constant on each fiber of the orbit map. Its value
on a measurable section cannot increase strictly under translation, by conservativity.
Thus the lift is right invariant. The section gives a fundamental domain of finite measure.

## References

For the orbit measure argument see G. A. Margulis and G. M. Tomanov,
*Invariant measures for actions of unipotent groups over local fields on homogeneous spaces*,
Invent. Math. 116 (1994), §10, pp. 386–387.
-/

public section

open MeasureTheory
open scoped NNReal

namespace MulAction

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace X] [MulAction G X] {μ : Measure X} {y : X}
  [IsFiniteMeasure μ] [SMulInvariantMeasure G X μ]

/-- If the counting lift of a finite invariant measure is
a left Haar measure, it is also right invariant. No topology on `X` is required. -/
theorem OrbitLift.isMulRightInvariant_measure [SigmaCompactSpace G]
    (a : OrbitLift G y μ) [a.measure.IsHaarMeasure] :
    a.measure.IsMulRightInvariant := by
  have : NeZero μ := by
    constructor
    intro h
    subst μ
    apply NeZero.ne a.measure
    simp only [OrbitLift.measure_def, Measure.map_zero, Measure.sum_zero]
  let χ : G →* ℝ≥0 := Measure.modularCharacter
  have hker : stabilizer G y ≤ χ.ker := by
    intro g hg
    have hs : a.measure.map (· * g) = a.measure := a.map_mul_right_eq_self ⟨g, hg⟩
    rw [MonoidHom.mem_ker]
    dsimp only [χ]
    rw [TauCeti.modularCharacter_apply, Measure.modularCharacterFun_eq_haarScalarFactor a.measure g]
    simp only [hs, Measure.haarScalarFactor_self]
  let f := χ ∘ a.repr
  have hf : Measurable f := TauCeti.continuous_modularCharacter.measurable.comp a.measurable_repr
  have hle (g : G) : χ g ≤ 1 := by
    by_contra! hg
    have he : ∀ᵐ x ∂μ, f (g • x) = χ g * f x := by
      filter_upwards [a.ae_mem_orbit] with x hx
      have hx' : g • x ∈ orbit G y := mapsTo_smul_orbit g y hx
      dsimp only [f, Function.comp_apply]
      rw [← map_mul, χ.eq_iff]
      apply hker
      rw [← TauCeti.smul_eq_smul_iff_inv_mul_mem_stabilizer, mul_smul, a.repr_smul x hx,
        a.repr_smul _ hx']
    have hm : Measurable (χ g * ·) := measurable_id.const_mul _
    have hp : MeasurePreserving (χ g * ·) (μ.map f) (μ.map f) := by
      refine ⟨hm, ?_⟩
      rw [Measure.map_map hm hf]
      ext S hS
      rw [Measure.map_apply (hm.comp hf) hS, Measure.map_apply hf hS,
        ← SMulInvariantMeasure.measure_preimage_smul g (hf hS)]
      apply measure_congr
      filter_upwards [he] with x hx
      simp only [Set.mem_preimage, Function.comp_apply, hx]
    have hEq := hp.conservative.comp_ae_eq_of_ae_le_comp measurable_id.nullMeasurable
      (Filter.Eventually.of_forall fun z ↦ le_mul_of_one_le_left zero_le hg.le)
    obtain ⟨x, hx⟩ := (ae_of_ae_map hf.aemeasurable hEq).exists
    have hu : IsUnit (f x) := (Group.isUnit (a.repr x)).map χ
    exact hg.ne' (hu.mul_eq_right.mp hx)
  apply Measure.isMulRightInvariant_of_modularCharacter_eq_one a.measure
  exact fun g ↦ χ.eq_one_of_mem_of_forall_le (K := ⊤) (M := 1) (fun b _ ↦ hle b)
    (Subgroup.mem_top g)

/-- The discrete stabilizer of an orbit that carries a finite nonzero invariant
measure is a lattice for every Haar measure. -/
theorem isLattice_stabilizer_of_orbit [SecondCountableTopology G]
    [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X] [ContinuousSMul G X]
    [NeZero μ] [DiscreteTopology (stabilizer G y)]
    (hμ : μ (orbit G y)ᶜ = 0) (m : Measure G) [m.IsHaarMeasure] :
    (stabilizer G y).IsLattice m := by
  have hc : IsClosed (stabilizer G y : Set G) :=
    TauCeti.isClosed_stabilizer (continuous_id.smul continuous_const)
  have : T2Space G := IsTopologicalGroup.t2Space_iff_one_closed.mpr (by
    simpa only [Set.image_singleton, Subgroup.coe_one] using
      hc.isClosedEmbedding_subtypeVal.isClosedMap ({1} : Set (stabilizer G y)) isClosed_singleton)
  have hi : Measurable[‹MeasurableSpace X›, borel X] (id : X → X) :=
    fun _ hs ↦ OpensMeasurableSpace.borel_le _ hs
  let mX := ‹MeasurableSpace X›
  let ν := @Measure.map X X mX (borel X) id μ
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ id
  have : NeZero ν := by
    constructor
    intro h
    have hu : ν Set.univ = μ Set.univ := Measure.map_apply (μ := μ) hi MeasurableSet.univ
    exact (NeZero.ne μ) (Measure.measure_univ_eq_zero.mp (hu.symm.trans (by simp [h])))
  have : SMulInvariantMeasure G X ν :=
    @smulInvariantMeasure_map G X X mX (borel X) _ _ _ μ _ id (fun _ _ ↦ rfl) hi
  have hν : ν (orbit G y)ᶜ = 0 :=
    (Measure.map_apply (μ := μ) hi
      (measurableSet_orbit G y (continuous_id.smul continuous_const)).compl).trans hμ
  have : Countable (stabilizer G y) := countable_of_Lindelof_of_discrete
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace G
  obtain ⟨σ, hσ, hs⟩ := TauCeti.exists_measurable_orbit_section G y
    (continuous_id.smul continuous_const)
  let a : OrbitLift G y ν := OrbitLift.ofSection hσ hs hν
  have := a.isHaarMeasure_measure
  apply Subgroup.IsLattice.of_isHaarMeasure (μ := a.measure)
  refine ⟨inferInstance, a.isMulRightInvariant_measure, inferInstance, a.transversal,
    a.isFundamentalDomain_transversal _, ?_⟩
  rw [a.measure_transversal]
  exact measure_lt_top ν _

end MulAction
