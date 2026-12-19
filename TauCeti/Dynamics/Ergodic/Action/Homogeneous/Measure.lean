/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.DenseOrbit
public import TauCeti.MeasureTheory.Group.TranslationStabilizer
import TauCeti.MeasureTheory.Group.Action
import Mathlib.Topology.Connected.TotallyDisconnected
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Closed orbits and homogeneous ergodic measures

For a connected acting subgroup and a nonzero finite measure, this file gives a
criterion for a closed homogeneous orbit of full measure. It tests whether the
identity component of the measure stabilizer has closed orbits on a set of positive
measure. A separate argument treats atoms without countability assumptions.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §§7–10.
-/

public section

open Filter Set MeasureTheory MulAction
open scoped Topology

variable {G X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

omit [TopologicalSpace X] in
private theorem smulInvariantMeasure_of_measurePreserving {M : Type*} [SMul M X]
    (hp : ∀ c : M, MeasurePreserving (fun x : X ↦ c • x) μ μ) : SMulInvariantMeasure M X μ :=
  ⟨fun c _ hs ↦ (hp c).measure_preimage hs.nullMeasurableSet⟩

variable [Group G] [MulAction G X]

namespace MeasureTheory.Measure

variable [TopologicalSpace G]

/-- The closed homogeneous orbit conclusion of measure classification. A connected
closed subgroup containing `U` preserves `μ` and has a closed orbit of full measure. -/
def HasClosedHomogeneousOrbit (μ : Measure X) (U : Subgroup G) : Prop :=
  ∃ (L : Subgroup G) (x : X), U ≤ L ∧ IsClosed (L : Set G) ∧ ConnectedSpace L ∧
    IsClosed (orbit L x) ∧ μ (orbit L x)ᶜ = 0 ∧
    ∀ l : L, MeasurePreserving (fun y : X ↦ l • y) μ μ

/-- The subgroup, point and orbit conditions that witness homogeneity. -/
theorem hasClosedHomogeneousOrbit_def {U : Subgroup G} :
    μ.HasClosedHomogeneousOrbit U ↔
      ∃ (L : Subgroup G) (x : X), U ≤ L ∧ IsClosed (L : Set G) ∧ ConnectedSpace L ∧
        IsClosed (orbit L x) ∧ μ (orbit L x)ᶜ = 0 ∧
        ∀ l : L, MeasurePreserving (fun y : X ↦ l • y) μ μ := (Iff.rfl)

/-- If the measure is homogeneous, any point of the support can serve as the
base point. The orbit through that point equals the entire support. -/
theorem HasClosedHomogeneousOrbit.exists_orbit_eq_support
    [ContinuousConstSMul G X] {U : Subgroup G}
    (h : μ.HasClosedHomogeneousOrbit U) {x : X} (hx : x ∈ μ.support) :
    ∃ L : Subgroup G, U ≤ L ∧ IsClosed (L : Set G) ∧ ConnectedSpace L ∧
      orbit L x = μ.support ∧ μ (orbit L x)ᶜ = 0 ∧
      ∀ l : L, MeasurePreserving (fun y : X ↦ l • y) μ μ := by
  obtain ⟨L, y, hUL, hc, hconn, hclosed, hμ, hp⟩ := Measure.hasClosedHomogeneousOrbit_def.mp h
  have : SMulInvariantMeasure L X μ := smulInvariantMeasure_of_measurePreserving hp
  have hs := Measure.support_subset_of_isClosed hclosed (μ := μ) hμ
  have he : orbit L x = orbit L y := orbit_eq_iff.mpr (hs hx)
  have heq := Measure.orbit_eq_support_of_support_subset_orbit (le_refl L) hs hx
  exact ⟨L, hUL, hc, hconn, heq, he.symm ▸ hμ, hp⟩

end MeasureTheory.Measure

namespace MeasureTheory

variable {U L : Subgroup G} [ContinuousConstSMul L X]

/-- Suppose a subgroup of symmetries contains the ergodic subgroup.
If a set of positive measure consists of points with closed orbits under the larger
subgroup, one such orbit equals the support. -/
theorem exists_orbit_eq_support [OpensMeasurableSpace X] [SecondCountableTopology X]
    [ErgodicSMul U X μ] [SMulInvariantMeasure L X μ]
    (hUL : U ≤ L)
    (h : μ {x | IsClosed (orbit L x)} ≠ 0) :
    ∃ x : X, orbit L x = μ.support := by
  have : ContinuousConstSMul U X :=
    ⟨fun u ↦ continuous_const_smul (⟨u.val, hUL u.property⟩ : L)⟩
  have hf : ∃ᵐ x ∂μ, IsClosed (orbit L x) := frequently_ae_iff.mpr h
  obtain ⟨x, hx, hd⟩ := (hf.and_eventually (ae_closure_orbit_eq_support U)).exists
  have hxs : x ∈ μ.support := hd ▸ subset_closure (mem_orbit_self (M := U) x)
  refine ⟨x, Subset.antisymm (Measure.orbit_subset_support hxs) ?_⟩
  rw [← hd]
  exact closure_minimal (orbit_subgroup_mono hUL x) hx

end MeasureTheory

variable [TopologicalSpace G] [IsTopologicalGroup G] {U V : Subgroup G}

/-- For almost every point, its orbit under the connected stabilizer equals the support.
The subgroup `V` need not act ergodically or be connected. -/
theorem MeasureTheory.Measure.HasClosedHomogeneousOrbit.ae_orbit_connectedSMulStabilizer_eq_support
    [MeasurableConstSMul G X] [ContinuousConstSMul G X] [HereditarilyLindelofSpace X]
    (h : μ.HasClosedHomogeneousOrbit V) :
    ∀ᵐ y ∂μ, orbit (μ.connectedSMulStabilizer G) y = μ.support := by
  obtain ⟨L, x, -, -, hL, hc, hμ, hp⟩ := Measure.hasClosedHomogeneousOrbit_def.mp h
  have : SMulInvariantMeasure L X μ := smulInvariantMeasure_of_measurePreserving hp
  have hle := Measure.le_connectedSMulStabilizer (μ := μ) (U := L)
  exact Measure.ae_orbit_eq_support_of_support_subset_orbit hle
    (Measure.support_subset_of_isClosed hc (μ := μ) hμ)

namespace MeasureTheory.Measure

variable [IsFiniteMeasure μ]

section Criterion

variable [BorelSpace X] [ContinuousSMul G X] [FirstCountableTopology G] [HasOuterApproxClosed X]

/-- If the connected stabilizer acts transitively on the support, its orbit witnesses
homogeneity for any connected subgroup that preserves the measure. -/
theorem HasClosedHomogeneousOrbit.of_orbit_connectedSMulStabilizer_eq_support
    [HereditarilyLindelofSpace X] (U : Subgroup G) [ConnectedSpace U]
    [SMulInvariantMeasure U X μ] {x : X} (hx : orbit (μ.connectedSMulStabilizer G) x = μ.support) :
    μ.HasClosedHomogeneousOrbit U :=
  Measure.hasClosedHomogeneousOrbit_def.mpr
    ⟨μ.connectedSMulStabilizer G, x, Measure.le_connectedSMulStabilizer,
      μ.isClosed_connectedSMulStabilizer G,
      inferInstance, hx.symm ▸ Measure.isClosed_support,
      by rw [hx]; exact Measure.measure_compl_support, fun l ↦ measurePreserving_smul l μ⟩

/-- If `μ` has a closed homogeneous orbit for a subgroup `V`, it has one for
every connected subgroup `U` that preserves `μ`. -/
theorem HasClosedHomogeneousOrbit.of_smulInvariantMeasure
    [HereditarilyLindelofSpace X] [NeZero μ]
    (h : μ.HasClosedHomogeneousOrbit V) (U : Subgroup G) [ConnectedSpace U]
    [SMulInvariantMeasure U X μ] : μ.HasClosedHomogeneousOrbit U := by
  obtain ⟨x, hx⟩ := h.ae_orbit_connectedSMulStabilizer_eq_support.exists
  exact HasClosedHomogeneousOrbit.of_orbit_connectedSMulStabilizer_eq_support U hx

variable [SecondCountableTopology X]

/-- A connected ergodic action admits a closed homogeneous orbit of full measure
if and only if the connected stabilizer has closed orbits on a set of positive measure.
In the reverse direction, this stabilizer itself gives the required subgroup. -/
theorem hasClosedHomogeneousOrbit_iff_measure_setOf_isClosed_orbit_connectedSMulStabilizer_ne_zero
    [NeZero μ] (U : Subgroup G) [ConnectedSpace U]
    [ErgodicSMul U X μ] :
    μ.HasClosedHomogeneousOrbit U ↔
    μ {x | IsClosed (orbit (μ.connectedSMulStabilizer G) x)} ≠ 0 := by
  constructor
  · intro h
    have ha := h.ae_orbit_connectedSMulStabilizer_eq_support
    exact frequently_ae_iff.mp (ha.mono fun _ he ↦ he.symm ▸ Measure.isClosed_support).frequently
  · intro h
    have hle := Measure.le_connectedSMulStabilizer (μ := μ) (U := U)
    obtain ⟨x, hx⟩ := MeasureTheory.exists_orbit_eq_support hle h
    exact HasClosedHomogeneousOrbit.of_orbit_connectedSMulStabilizer_eq_support U hx

/-- Closed orbits on a set of positive measure suffice. The acting subgroup itself
need not be closed. This includes periodic orbits. -/
theorem HasClosedHomogeneousOrbit.of_measure_setOf_isClosed_orbit_ne_zero (U : Subgroup G)
    [ConnectedSpace U] [ErgodicSMul U X μ] (h : μ {x | IsClosed (orbit U x)} ≠ 0) :
    μ.HasClosedHomogeneousOrbit U := by
  obtain ⟨x, hx⟩ := MeasureTheory.exists_orbit_eq_support (le_refl U) h
  have hle := Measure.le_connectedSMulStabilizer (μ := μ) (U := U)
  have hxs : x ∈ μ.support := hx ▸ mem_orbit_self (M := U) x
  exact HasClosedHomogeneousOrbit.of_orbit_connectedSMulStabilizer_eq_support U
    (Measure.orbit_eq_support_of_support_subset_orbit hle hx.ge hxs)

end Criterion

/-- If the action of a connected subgroup `U` is ergodic and `μ {x} ≠ 0`, then `μ` has a
closed homogeneous orbit for `U`. The closure of `U` fixes `x`, and `μ` is carried by `{x}`. -/
theorem HasClosedHomogeneousOrbit.of_measure_singleton_ne_zero [T1Space X]
    [MeasurableSingletonClass X] [ContinuousSMul G X] [MeasurableConstSMul G X]
    (U : Subgroup G) [ConnectedSpace U] [ErgodicSMul U X μ] {x : X} (hx : μ {x} ≠ 0) :
    μ.HasClosedHomogeneousOrbit U := by
  have := finite_orbit_of_measure_singleton_ne_zero (G := U) hx
  have hc : IsPreconnected (orbit U x) := isPreconnected_range (continuous_id.smul continuous_const)
  have hs := hc.isDiscrete_iff_subsingleton.mp (Set.toFinite (orbit U x)).isDiscrete
  have hf := mem_fixedPoints.mp (subsingleton_orbit_iff_mem_fixedPoints.mp hs)
  have hi (u : U) : (u • ·) ⁻¹' {x} =ᵐ[μ] {x} := by
    refine ae_of_all μ fun y ↦ ?_
    simp only [mem_preimage, mem_singleton_iff, smul_eq_iff_eq_inv_smul, hf]
  have ha : ∀ᵐ y ∂μ, y ∈ ({x} : Set X) :=
    MeasureTheory.ae_mem_of_forall_preimage_smul_ae_eq_of_measure_ne_zero
      (measurableSet_singleton x).nullMeasurableSet hi hx
  have hcl : U.topologicalClosure ≤ stabilizer G x :=
    U.topologicalClosure_minimal (fun g hg ↦ mem_stabilizer_iff.mpr (by
      simpa only [Subgroup.mk_smul] using hf ⟨g, hg⟩))
      (TauCeti.isClosed_stabilizer (continuous_id.smul continuous_const))
  have he (g : U.topologicalClosure) : g • x = x := by
    rw [Subgroup.smul_def]
    exact mem_stabilizer_iff.mp (hcl g.property)
  have ho : orbit U.topologicalClosure x = {x} :=
    (subsingleton_orbit_iff_mem_fixedPoints.mpr (mem_fixedPoints.mpr he)).eq_singleton_of_mem
      (mem_orbit_self x)
  refine Measure.hasClosedHomogeneousOrbit_def.mpr ⟨U.topologicalClosure, x,
    U.le_topologicalClosure, U.isClosed_topologicalClosure,
    inferInstance, ?_, ?_, ?_⟩
  · rw [ho]
    exact isClosed_singleton
  · rw [ho]
    exact ae_iff.mp ha
  · intro g
    refine (MeasurePreserving.id μ).congr (measurable_const_smul g) ?_
    filter_upwards [ha] with y hy
    rw [mem_singleton_iff.mp hy]
    exact (he g).symm

end MeasureTheory.Measure
