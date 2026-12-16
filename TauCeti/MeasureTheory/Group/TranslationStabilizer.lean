/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import TauCeti.Topology.Algebra.Group.Connected
import Mathlib.MeasureTheory.Group.MeasurableEquiv
-- Proof-only: continuity of a parametric integral under a uniform bound.
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The group elements preserving a measure

For an action of a group `G` on a measurable space `X` and a measure `ν` on `X`, the elements
`g` with `ν.map (g • ·) = ν` form a subgroup of `G`. For a continuous action of a first-countable
topological group on a space in which bounded continuous integrals determine finite measures
(`HasOuterApproxClosed`, for instance a pseudometrizable space), this subgroup is closed when `ν`
is finite: `g ↦ ∫ x, f (g • x) ∂ν` is continuous for every bounded continuous `f`. Consequently a
finite measure preserved by the action of an element `a` whose integer powers `a ^ n` are dense
is invariant under the whole group. For left translation of a group on itself, this says that
the measure is left-invariant.

## Main definitions

* `MeasureTheory.Measure.smulStabilizer`: the subgroup that preserves the measure.
* `MeasureTheory.Measure.connectedSmulStabilizer`: its identity component in the ambient group.

## Main results

* For a finite measure, the stabilizer and its identity component are closed
  (`Measure.isClosed_smulStabilizer` and `Measure.isClosed_connectedSmulStabilizer`).
* A connected subgroup that preserves the measure lies in the identity component
  of its stabilizer (`Measure.le_connectedSmulStabilizer`).
* `MeasureTheory.Measure.isClosed_setOf_map_smul_eq_self`,
  `MeasureTheory.Measure.isClosed_setOf_map_vadd_eq_self`: the elements whose action preserves a
  finite measure form a closed set.
* `MeasureTheory.Measure.smulInvariantMeasure_of_denseRange_zpow`,
  `MeasureTheory.Measure.vaddInvariantMeasure_of_denseRange_zsmul`: a finite measure preserved by
  the action of an element with dense powers (or multiples) is invariant under the whole group.
* `MeasureTheory.Measure.isMulLeftInvariant_of_denseRange_zpow`,
  `MeasureTheory.Measure.isAddLeftInvariant_of_denseRange_zsmul`: a finite measure preserved by a
  translation with dense powers (or multiples) is left-invariant.
-/

public section

open Set Topology
open scoped BoundedContinuousFunction

namespace MeasureTheory.Measure

section ClosedSet

variable {M G X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [HasOuterApproxClosed X]

/-- The elements of `M` whose action preserves a finite measure on `X` form a closed set. -/
@[to_additive /-- The elements of `M` whose action preserves a finite measure on `X` form a closed
set. -/]
theorem isClosed_setOf_map_smul_eq_self [TopologicalSpace M] [FirstCountableTopology M] [SMul M X]
    [ContinuousSMul M X] (ν : Measure X) [IsFiniteMeasure ν] :
    IsClosed {g : M | ν.map (g • ·) = ν} := by
  have key : {g : M | ν.map (g • ·) = ν} =
      ⋂ f : X →ᵇ ℝ, {g | ∫ x, f (g • x) ∂ν = ∫ x, f x ∂ν} := by
    ext g
    simp only [mem_ofPred_eq, mem_iInter]
    have hm : Measurable (g • · : X → X) := (continuous_const_smul g).measurable
    constructor
    · intro h f
      conv_rhs => rw [← h]
      rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
    · intro h
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
      rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable, h f]
  rw [key]
  refine isClosed_iInter fun f ↦ isClosed_eq ?_ continuous_const
  refine continuous_of_dominated (bound := fun _ ↦ ‖f‖) (fun g ↦ ?_) (fun g ↦ ?_)
    (integrable_const _) ?_
  · exact (f.continuous.comp (continuous_const_smul g)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x ↦ f.norm_coe_le_norm _
  · exact Filter.Eventually.of_forall fun x ↦
      f.continuous.comp (continuous_id.smul continuous_const)

/-- **Actions with dense powers.** A finite measure preserved by the action of `a`, where the
integer powers of `a` are dense, is invariant under the action of the whole group. -/
@[to_additive /-- **Actions with dense multiples.** A finite measure preserved by the action of
`a`, where the integer multiples of `a` are dense, is invariant under the action of the whole
group. -/]
theorem smulInvariantMeasure_of_denseRange_zpow [Group G] [TopologicalSpace G]
    [FirstCountableTopology G] [MulAction G X] [ContinuousSMul G X] {a : G}
    (ha : DenseRange (fun n : ℤ ↦ a ^ n)) {ν : Measure X} [IsFiniteMeasure ν]
    (hν : ν.map (a • ·) = ν) : SMulInvariantMeasure G X ν := by
  -- The preserving elements form a subgroup. Mathlib's stabilizer for the action of `Gᵈᵐᵃ` on
  -- measures has no additive counterpart, so the closure properties are checked directly.
  have hmul {g h : G} (hg : ν.map (g • ·) = ν) (hh : ν.map (h • ·) = ν) :
      ν.map ((g * h) • ·) = ν := by
    rw [show ((g * h) • · : X → X) = (g • ·) ∘ (h • ·) from funext fun x ↦ mul_smul g h x,
      ← map_map (measurable_const_smul g) (measurable_const_smul h), hh, hg]
  have hinv : ν.map (a⁻¹ • ·) = ν := by
    conv_lhs => rw [← hν]
    rw [map_map (measurable_const_smul _) (measurable_const_smul a)]
    simp [Function.comp_def]
  have hpow : ∀ n : ℤ, ν.map (a ^ n • ·) = ν := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add_one]; exact hmul ih hν
    | pred n ih => rw [zpow_sub_one]; exact hmul ih hinv
  have hall : {g : G | ν.map (g • ·) = ν} = univ :=
    eq_univ_of_univ_subset <| ha.closure_range ▸ closure_minimal (range_subset_iff.mpr hpow)
      (isClosed_setOf_map_smul_eq_self ν)
  refine ⟨fun g s hs ↦ ?_⟩
  rw [← map_apply (measurable_const_smul g) hs, (hall ▸ mem_univ g :)]

/-- **Translations with dense powers.** A finite measure preserved by the left translation by
`a`, where the integer powers of `a` are dense, is preserved by every left translation. -/
@[to_additive /-- **Translations with dense multiples.** A finite measure preserved by the left
translation by `a`, where the integer multiples of `a` are dense, is preserved by every left
translation. -/]
theorem isMulLeftInvariant_of_denseRange_zpow [Group G] [TopologicalSpace G]
    [FirstCountableTopology G] [MeasurableSpace G] [BorelSpace G] [HasOuterApproxClosed G]
    [ContinuousMul G] {a : G} (ha : DenseRange (fun n : ℤ ↦ a ^ n)) {ν : Measure G}
    [IsFiniteMeasure ν] (hν : ν.map (a * ·) = ν) : IsMulLeftInvariant ν :=
  have := smulInvariantMeasure_of_denseRange_zpow ha hν
  ⟨fun g ↦ (measurePreserving_smul g ν).map_eq⟩

end ClosedSet

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] {μ : Measure X}

section Stabilizer

variable [MeasurableConstSMul G X]

variable (G μ) in
/-- The subgroup of elements whose action preserves the measure. -/
@[to_additive /-- The additive subgroup of elements whose action preserves the measure. -/]
def smulStabilizer : Subgroup G where
  carrier := {g | MeasurePreserving (g • ·) μ μ}
  one_mem' := by
    simp only [mem_ofPred_eq, one_smul]
    exact MeasurePreserving.id μ
  mul_mem' := by
    intro g h hg hh
    simp only [mem_ofPred_eq] at hg hh
    simp only [mem_ofPred_eq, mul_smul]
    exact hg.comp hh
  inv_mem' := by
    intro g hg
    simp only [mem_ofPred_eq] at hg ⊢
    refine ⟨measurable_const_smul _, ?_⟩
    calc
      μ.map (g⁻¹ • ·) = (μ.map (g • ·)).map (g⁻¹ • ·) := by rw [hg.map_eq]
      _ = μ := by
        rw [Measure.map_map (measurable_const_smul _) hg.measurable]
        simp [Function.comp_def]

/-- An element stabilizes a measure exactly when its action preserves that measure. -/
@[to_additive (attr := simp)]
theorem mem_smulStabilizer {g : G} :
    g ∈ μ.smulStabilizer G ↔ MeasurePreserving (g • ·) μ μ :=
  Iff.rfl

/-- Membership in the stabilizer in terms of the pushforward by the action. -/
@[to_additive]
theorem mem_smulStabilizer_iff_map_eq {g : G} :
    g ∈ μ.smulStabilizer G ↔ μ.map (g • ·) = μ := by
  rw [mem_smulStabilizer]
  exact ⟨fun hg ↦ hg.map_eq, fun hg ↦ ⟨measurable_const_smul g, hg⟩⟩

/-- The carrier of the stabilizer consists of the elements that fix the pushforward. -/
@[to_additive]
theorem coe_smulStabilizer : (μ.smulStabilizer G : Set G) = {g : G | μ.map (g • ·) = μ} := by
  ext g
  exact mem_smulStabilizer_iff_map_eq

/-- A subgroup lies in the stabilizer exactly when it preserves the measure. -/
@[to_additive]
theorem le_smulStabilizer_iff {U : Subgroup G} :
    U ≤ μ.smulStabilizer G ↔ SMulInvariantMeasure U X μ := by
  constructor
  · intro h
    refine ⟨fun u _ hs ↦ ?_⟩
    simp only [Subgroup.smul_def]
    exact (mem_smulStabilizer.mp (h u.property)).measure_preimage hs.nullMeasurableSet
  · intro h g hg
    apply mem_smulStabilizer.mpr
    simpa only [Subgroup.mk_smul] using measurePreserving_smul (⟨g, hg⟩ : U) μ

@[to_additive]
instance : SMulInvariantMeasure (μ.smulStabilizer G) X μ :=
  le_smulStabilizer_iff.mp le_rfl

variable [TopologicalSpace G] [IsTopologicalGroup G]

variable (G μ) in
/-- The connected component of the identity in the stabilizer of the measure. -/
@[to_additive /-- The connected component of zero in the additive stabilizer of the measure. -/]
noncomputable def connectedSmulStabilizer : Subgroup G :=
  (μ.smulStabilizer G).ambientConnectedComponentOfOne

/-- The connected stabilizer is the ambient identity component of the stabilizer. -/
@[to_additive]
theorem connectedSmulStabilizer_def :
    μ.connectedSmulStabilizer G = (μ.smulStabilizer G).ambientConnectedComponentOfOne := (rfl)

/-- Membership in the connected stabilizer is membership in the component of the identity. -/
@[to_additive (attr := simp)]
theorem mem_connectedSmulStabilizer {g : G} :
    g ∈ μ.connectedSmulStabilizer G ↔
      g ∈ connectedComponentIn (μ.smulStabilizer G : Set G) 1 := by
  rw [connectedSmulStabilizer_def, ← SetLike.mem_coe, Subgroup.coe_ambientConnectedComponentOfOne]

/-- The identity component of the stabilizer preserves the measure. -/
@[to_additive]
theorem connectedSmulStabilizer_le_smulStabilizer :
    μ.connectedSmulStabilizer G ≤ μ.smulStabilizer G :=
  (μ.smulStabilizer G).ambientConnectedComponentOfOne_le

@[to_additive]
instance : SMulInvariantMeasure (μ.connectedSmulStabilizer G) X μ :=
  le_smulStabilizer_iff.mp connectedSmulStabilizer_le_smulStabilizer

@[to_additive]
instance : ConnectedSpace (μ.connectedSmulStabilizer G) :=
  inferInstanceAs (ConnectedSpace (μ.smulStabilizer G).ambientConnectedComponentOfOne)

/-- A connected subgroup that preserves the measure lies in its connected stabilizer. -/
@[to_additive]
theorem le_connectedSmulStabilizer {U : Subgroup G} [ConnectedSpace U]
    [SMulInvariantMeasure U X μ] : U ≤ μ.connectedSmulStabilizer G :=
  Subgroup.le_ambientConnectedComponentOfOne (le_smulStabilizer_iff.mpr inferInstance)

end Stabilizer

variable (G μ) in
/-- The stabilizer of a finite measure is closed for a continuous action. -/
@[to_additive]
theorem isClosed_smulStabilizer [TopologicalSpace G] [FirstCountableTopology G]
    [TopologicalSpace X] [BorelSpace X] [ContinuousSMul G X] [HasOuterApproxClosed X]
    [IsFiniteMeasure μ] : IsClosed (μ.smulStabilizer G : Set G) := by
  rw [coe_smulStabilizer]
  exact μ.isClosed_setOf_map_smul_eq_self

variable (G μ) in
/-- The identity component of the stabilizer of a finite measure is closed. -/
@[to_additive]
theorem isClosed_connectedSmulStabilizer [TopologicalSpace G] [IsTopologicalGroup G]
    [FirstCountableTopology G] [TopologicalSpace X] [BorelSpace X] [ContinuousSMul G X]
    [HasOuterApproxClosed X] [IsFiniteMeasure μ] :
    IsClosed (μ.connectedSmulStabilizer G : Set G) :=
  Subgroup.isClosed_ambientConnectedComponentOfOne (μ.isClosed_smulStabilizer G)

end MeasureTheory.Measure
