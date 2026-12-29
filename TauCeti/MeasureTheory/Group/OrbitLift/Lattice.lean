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
import TauCeti.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Group.OrbitLift.FundamentalDomain
import TauCeti.MeasureTheory.Group.OrbitLift.Haar
import TauCeti.MeasureTheory.Group.OrbitSection
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Instances.NNReal
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Lattice stabilizers of orbits of finite volume

Suppose each group element acts continuously and the chosen orbit map is continuous.
Restrict an invariant measure to an orbit of positive finite mass with discrete stabilizer.
This restriction lifts to a Haar measure.
A measurable nonnegative real character that is trivial on the stabilizer is constant
on each fiber of the orbit map. Its value on a measurable section cannot increase strictly
under translation, by conservativity. Applied to the modular character, this gives right
invariance of the lift. The section gives a fundamental domain of finite measure.

## References

For the orbit measure argument see G. A. Margulis and G. M. Tomanov,
*Invariant measures for actions of unipotent groups over local fields on homogeneous spaces*,
Invent. Math. 116 (1994), §10, pp. 386–387.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace MulAction

variable {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X]
  [MulAction G X] {μ : Measure X} {y : X} [SMulInvariantMeasure G X μ]

/-- For a finite nonzero invariant measure carried by an orbit with a measurable section,
a measurable character into `ℝ≥0` that is trivial on the stabilizer is trivial on the group. -/
theorem OrbitLift.monoidHom_eq_one_of_stabilizer_le_ker [IsFiniteMeasure μ] [NeZero μ]
    (a : OrbitLift G y μ) (χ : G →* ℝ≥0) (hχ : Measurable χ)
    (hker : stabilizer G y ≤ χ.ker) : χ = 1 := by
  let f := χ ∘ a.repr
  have hf : Measurable f := hχ.comp a.measurable_repr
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
  apply MonoidHom.ext
  exact fun g ↦ χ.eq_one_of_mem_of_forall_le (K := ⊤) (M := 1) (fun b _ ↦ hle b)
    (Subgroup.mem_top g)

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G]

/-- If the counting lift of a finite invariant measure is
a left Haar measure, it is also right invariant. No topology on `X` is required. -/
theorem OrbitLift.isMulRightInvariant_measure [SigmaCompactSpace G] [IsFiniteMeasure μ]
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
  exact (Measure.modularCharacter_eq_one_iff_isMulRightInvariant a.measure).mp
    (a.monoidHom_eq_one_of_stabilizer_le_ker χ TauCeti.continuous_modularCharacter.measurable hker)

/-- Suppose each group element acts continuously and the orbit map at `y` is continuous.
If an invariant measure gives this orbit positive finite mass and the stabilizer of `y`
is discrete, the stabilizer is a lattice for every Haar measure. -/
theorem isLattice_stabilizer_of_orbit [SecondCountableTopology G]
    [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X] [ContinuousConstSMul G X]
    [DiscreteTopology (stabilizer G y)] (hc : Continuous (fun g : G ↦ g • y))
    (hpos : 0 < μ (orbit G y)) (hfin : μ (orbit G y) < ∞)
    (m : Measure G) [m.IsHaarMeasure] :
    (stabilizer G y).IsLattice m := by
  have hs : IsClosed (stabilizer G y : Set G) := TauCeti.isClosed_stabilizer hc
  have : T2Space G := IsTopologicalGroup.t2Space_iff_one_closed.mpr (by
    simpa only [Set.image_singleton, Subgroup.coe_one] using
      hs.isClosedEmbedding_subtypeVal.isClosedMap ({1} : Set (stabilizer G y)) isClosed_singleton)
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
  have hi : Measurable[‹MeasurableSpace X›, borel X] (id : X → X) :=
    fun _ hs ↦ OpensMeasurableSpace.borel_le _ hs
  let mX := ‹MeasurableSpace X›
  let ν := @Measure.map X X mX (borel X) id ρ
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map ρ id
  have : NeZero ν := ⟨(Measure.map_ne_zero_iff (μ := ρ) hi.aemeasurable).mpr hρ⟩
  have : SMulInvariantMeasure G X ν :=
    @smulInvariantMeasure_map G X X mX (borel X) _ _ _ ρ _ id (fun _ _ ↦ rfl) hi
  have hν : ν (orbit G y)ᶜ = 0 :=
    (Measure.map_apply (μ := ρ) hi (measurableSet_orbit G y hc).compl).trans hcompl
  have : Countable (stabilizer G y) := countable_of_Lindelof_of_discrete
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace G
  obtain ⟨σ, hσ, hs⟩ := TauCeti.exists_measurable_orbit_section G y hc
  let a : OrbitLift G y ν := OrbitLift.ofSection hc hσ hs hν
  have := a.isHaarMeasure_measure hc
  apply Subgroup.IsLattice.of_isHaarMeasure (μ := a.measure)
  refine ⟨inferInstance, a.isMulRightInvariant_measure, inferInstance, a.transversal,
    a.isFundamentalDomain_transversal hc.measurable _, ?_⟩
  rw [a.measure_transversal hc.measurable]
  exact measure_lt_top ν _

end MulAction
