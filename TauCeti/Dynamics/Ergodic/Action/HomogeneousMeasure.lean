/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import TauCeti.MeasureTheory.Group.Action
public import TauCeti.MeasureTheory.Group.TranslationStabilizer
import Mathlib.Topology.Connected.TotallyDisconnected
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Closed orbits and homogeneous ergodic measures

For a continuous ergodic group action on a second-countable space, almost every
orbit is dense in the support of the measure. For a connected acting subgroup
and a nonzero finite measure, the theorem
`MeasureTheory.Measure.hasClosedHomogeneousOrbit_iff_measure_setOf_isClosed_orbit_ne_zero` gives
a criterion for a closed homogeneous orbit of full measure. It tests whether the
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

variable [Group G] [MulAction G X]

omit [TopologicalSpace X] in
/-- An almost invariant event of positive measure has full measure for an ergodic action. -/
theorem MeasureTheory.ae_mem_of_forall_preimage_smul_ae_eq_of_measure_ne_zero
    {M : Type*} [SMul M X]
    [ErgodicSMul M X μ] {s : Set X} (hs : NullMeasurableSet s μ)
    (hi : ∀ g : M, (g • ·) ⁻¹' s =ᵐ[μ] s) (hμ : μ s ≠ 0) : ∀ᵐ x ∂μ, x ∈ s :=
  (eventuallyEmptyOrUniv_iff.mp
    (MeasureTheory.aeconst_of_forall_preimage_smul_ae_eq M hs hi)).resolve_right
    fun h ↦ hμ (measure_eq_zero_iff_ae_notMem.mpr h)

section DenseOrbit

variable (G) [OpensMeasurableSpace X] [ContinuousConstSMul G X] [ErgodicSMul G X μ]

/-- For an ergodic action, almost every orbit meets a given open set of positive measure. -/
theorem MeasureTheory.ae_exists_smul_mem_of_isOpen {s : Set X} (hs : IsOpen s)
    (hμs : μ s ≠ 0) : ∀ᵐ x ∂μ, ∃ g : G, g • x ∈ s := by
  let A := {x : X | ∃ g : G, g • x ∈ s}
  have ho : IsOpen A := by
    have : A = ⋃ g : G, (g • ·) ⁻¹' s := by ext; simp [A]
    rw [this]
    exact isOpen_iUnion fun g ↦ hs.preimage (continuous_const_smul g)
  have hi (g : G) : (g • ·) ⁻¹' A =ᵐ[μ] A := by
    refine ae_of_all μ fun x ↦ ?_
    simp only [mem_preimage, A, mem_ofPred_eq]
    exact ⟨fun ⟨h, hh⟩ ↦ ⟨h * g, by rwa [mul_smul]⟩,
      fun ⟨h, hh⟩ ↦ ⟨h * g⁻¹, by rwa [mul_smul, inv_smul_smul]⟩⟩
  refine MeasureTheory.ae_mem_of_forall_preimage_smul_ae_eq_of_measure_ne_zero
      (s := A) ho.measurableSet.nullMeasurableSet hi ?_
  intro hA
  apply hμs
  apply measure_mono_null _ hA
  exact fun x hx ↦ ⟨1, by rwa [one_smul]⟩

open TopologicalSpace in
/-- For an ergodic action with continuous translations on a second-countable space,
almost every orbit has closure equal to the support.
The acting group need not be countable. -/
theorem MeasureTheory.ae_closure_orbit_eq_support [SecondCountableTopology X] :
    ∀ᵐ x ∂μ, closure (orbit G x) = μ.support := by
  have hb := isBasis_countableBasis X
  have h : ∀ᵐ x ∂μ, ∀ s ∈ countableBasis X, μ s ≠ 0 → ∃ g : G, g • x ∈ s := by
    rw [ae_ball_iff (countable_countableBasis X)]
    intro s hs
    by_cases hμs : μ s = 0
    · simp [hμs]
    exact (ae_exists_smul_mem_of_isOpen G (hb.isOpen hs) hμs).mono fun _ hx _ ↦ hx
  filter_upwards [h, Measure.support_mem_ae (μ := μ)] with x hx hxs
  refine Subset.antisymm
    (closure_minimal (Measure.orbit_subset_support hxs) Measure.isClosed_support) ?_
  intro y hy
  refine hb.mem_closure_iff.mpr fun t ht hyt ↦ ?_
  have hμt := hb.nhds_hasBasis.mem_measureSupport.mp hy t ⟨ht, hyt⟩
  obtain ⟨g, hg⟩ := hx t ht hμt.ne'
  exact ⟨g • x, hg, g, rfl⟩

end DenseOrbit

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
theorem MeasureTheory.Measure.HasClosedHomogeneousOrbit.ae_orbit_connectedSmulStabilizer_eq_support
    [MeasurableConstSMul G X] [ContinuousConstSMul G X] [HereditarilyLindelofSpace X]
    (h : μ.HasClosedHomogeneousOrbit V) :
    ∀ᵐ y ∂μ, orbit (μ.connectedSmulStabilizer G) y = μ.support := by
  obtain ⟨L, x, -, -, hL, hc, hμ, hp⟩ := Measure.hasClosedHomogeneousOrbit_def.mp h
  have : SMulInvariantMeasure L X μ :=
    Measure.le_smulStabilizer_iff.mp fun g hg ↦ Measure.mem_smulStabilizer.mpr (by
      simpa only [Subgroup.mk_smul] using hp ⟨g, hg⟩)
  have hle := Measure.le_connectedSmulStabilizer (μ := μ) (U := L)
  exact Measure.ae_orbit_eq_support_of_support_subset_orbit hle
    (Measure.support_subset_of_isClosed hc (μ := μ) hμ)

namespace MeasureTheory.Measure

variable [IsFiniteMeasure μ]

section Criterion

variable [BorelSpace X] [ContinuousSMul G X] [FirstCountableTopology G] [HasOuterApproxClosed X]

/-- If the connected stabilizer acts transitively on the support, its orbit witnesses
homogeneity for any connected subgroup that preserves the measure. -/
theorem HasClosedHomogeneousOrbit.of_orbit_connectedSmulStabilizer_eq_support
    [HereditarilyLindelofSpace X] (U : Subgroup G) [ConnectedSpace U]
    [SMulInvariantMeasure U X μ] {x : X} (hx : orbit (μ.connectedSmulStabilizer G) x = μ.support) :
    μ.HasClosedHomogeneousOrbit U :=
  Measure.hasClosedHomogeneousOrbit_def.mpr
    ⟨μ.connectedSmulStabilizer G, x, Measure.le_connectedSmulStabilizer,
      μ.isClosed_connectedSmulStabilizer G,
      inferInstance, hx.symm ▸ Measure.isClosed_support,
      by rw [hx]; exact Measure.measure_compl_support, fun l ↦ measurePreserving_smul l μ⟩

/-- If `μ` has a closed homogeneous orbit for a subgroup `V`, it has one for
every connected subgroup `U` that preserves `μ`. -/
theorem HasClosedHomogeneousOrbit.of_invariant
    [HereditarilyLindelofSpace X] [NeZero μ]
    (h : μ.HasClosedHomogeneousOrbit V) (U : Subgroup G) [ConnectedSpace U]
    [SMulInvariantMeasure U X μ] : μ.HasClosedHomogeneousOrbit U := by
  obtain ⟨x, hx⟩ := h.ae_orbit_connectedSmulStabilizer_eq_support.exists
  exact HasClosedHomogeneousOrbit.of_orbit_connectedSmulStabilizer_eq_support U hx

variable [SecondCountableTopology X]

/-- A connected ergodic action admits a closed homogeneous orbit of full measure
if and only if the connected stabilizer has closed orbits on a set of positive measure.
In the reverse direction, this stabilizer itself gives the required subgroup. -/
theorem hasClosedHomogeneousOrbit_iff_measure_setOf_isClosed_orbit_ne_zero
    [NeZero μ] (U : Subgroup G) [ConnectedSpace U]
    [ErgodicSMul U X μ] :
    μ.HasClosedHomogeneousOrbit U ↔
    μ {x | IsClosed (orbit (μ.connectedSmulStabilizer G) x)} ≠ 0 := by
  constructor
  · intro h
    have ha := h.ae_orbit_connectedSmulStabilizer_eq_support
    exact frequently_ae_iff.mp (ha.mono fun _ he ↦ he.symm ▸ Measure.isClosed_support).frequently
  · intro h
    have hle := Measure.le_connectedSmulStabilizer (μ := μ) (U := U)
    obtain ⟨x, hx⟩ := MeasureTheory.exists_orbit_eq_support hle h
    exact HasClosedHomogeneousOrbit.of_orbit_connectedSmulStabilizer_eq_support U hx

/-- Closed orbits on a set of positive measure suffice. The acting subgroup itself
need not be closed. This includes periodic orbits. -/
theorem HasClosedHomogeneousOrbit.of_measure_setOf_isClosed_orbit_ne_zero (U : Subgroup G)
    [ConnectedSpace U] [ErgodicSMul U X μ] (h : μ {x | IsClosed (orbit U x)} ≠ 0) :
    μ.HasClosedHomogeneousOrbit U := by
  obtain ⟨x, hx⟩ := MeasureTheory.exists_orbit_eq_support (le_refl U) h
  have hle := Measure.le_connectedSmulStabilizer (μ := μ) (U := U)
  have hxs : x ∈ μ.support := hx ▸ mem_orbit_self (M := U) x
  exact HasClosedHomogeneousOrbit.of_orbit_connectedSmulStabilizer_eq_support U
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
  have hU : IsConnected (U : Set G) := isConnected_iff_connectedSpace.mpr inferInstance
  refine Measure.hasClosedHomogeneousOrbit_def.mpr ⟨U.topologicalClosure, x,
    U.le_topologicalClosure, U.isClosed_topologicalClosure,
    isConnected_iff_connectedSpace.mp (by rw [Subgroup.topologicalClosure_coe]; exact hU.closure),
    ?_, ?_, ?_⟩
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
