/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import TauCeti.Topology.Algebra.Group.Connected
import Mathlib.Topology.CompactOpen
-- Proof-only: continuity of a parametric integral under a uniform bound.
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Dynamics.Ergodic.Action.Map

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
* `MeasureTheory.Measure.connectedSMulStabilizer`: its identity component in the ambient group.

## Main results

* If a translation carries one measure to another, the new stabilizer is the conjugate
  of the original stabilizer (`MeasureTheory.MeasurePreserving.smulStabilizer_eq_map_conj`).
* For a finite measure, the stabilizer and its identity component are closed
  (`Measure.isClosed_smulStabilizer` and `Measure.isClosed_connectedSMulStabilizer`).
* A connected subgroup that preserves the measure lies in the identity component
  of its stabilizer (`Measure.le_connectedSMulStabilizer`).
* `MeasureTheory.SMulInvariantMeasure.topologicalClosure` and
  `MeasureTheory.VAddInvariantMeasure.topologicalClosure` extend invariance under a subgroup
  to its closure for a regular measure and a continuous action.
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

namespace MeasureTheory

/-- For a continuous action on a space with measurable open sets, a subgroup that preserves
a regular measure has a closure that preserves the same measure. -/
@[to_additive /-- For a continuous additive action on a space with measurable open sets, an
additive subgroup that preserves a regular measure has a closure that preserves it. -/]
theorem SMulInvariantMeasure.topologicalClosure {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X} [ν.Regular]
    {H : Subgroup G} [SMulInvariantMeasure H X ν] :
    SMulInvariantMeasure H.topologicalClosure X ν := by
  let F : C(G, C(X, X)) := (⟨fun p : G × X ↦ p.1 • p.2, continuous_smul⟩ : C(G × X, X)).curry
  have hle (g : H.topologicalClosure) (S : Set X) : ν ((g • ·) ⁻¹' S) ≤ ν S := by
    rw [S.measure_eq_iInf_isOpen ν]
    refine le_iInf fun U ↦ le_iInf fun hs ↦ le_iInf fun ho ↦ ?_
    refine le_trans (measure_mono (preimage_mono hs)) ?_
    rw [(ho.preimage (continuous_const_smul g)).measure_eq_iSup_isCompact ν]
    refine iSup_le fun K ↦ iSup_le fun hK ↦ iSup_le fun hk ↦ ?_
    -- Nearby group elements also send the compact set into the open set.
    have hg : g.val ∈ closure (H : Set G) := g.property
    have h := (ContinuousMap.isOpen_setOfPred_mapsTo hk ho).preimage F.continuous
    have hF (b : G) : b ∈ F ⁻¹' {f | MapsTo f K U} ↔ K ⊆ (b • ·) ⁻¹' U := by
      simp only [mem_preimage, mem_ofPred_eq, F, MapsTo, ContinuousMap.curry_apply,
        ContinuousMap.coe_mk, subset_def]
    obtain ⟨b, hb, hb'⟩ := mem_closure_iff.mp hg _ h ((hF g.val).mpr hK)
    have hsub : K ⊆ ((⟨b, hb'⟩ : H) • ·) ⁻¹' U := by
      simpa only [Subgroup.smul_def] using (hF b).mp hb
    exact (measure_mono hsub).trans
      (SMulInvariantMeasure.measure_preimage_smul (⟨b, hb'⟩ : H) ho.measurableSet).le
  constructor
  intro g S _
  refine le_antisymm (hle g S) ?_
  simpa only [preimage_preimage, Function.comp_def, smul_inv_smul, preimage_id']
    using hle g⁻¹ ((g • ·) ⁻¹' S)

end MeasureTheory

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

end ClosedSet

section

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

/-- If translation by `g` sends `μ` to `ν`, conjugation by `g` sends the stabilizer
of `μ` onto the stabilizer of `ν`. -/
theorem _root_.MeasureTheory.MeasurePreserving.smulStabilizer_eq_map_conj
    {g : G} {ν : Measure X} (hg : MeasurePreserving (g • ·) μ ν) :
    ν.smulStabilizer G = (μ.smulStabilizer G).map (MulAut.conj g).toMonoidHom := by
  have hmap {a : G} {σ τ : Measure X} (ha : MeasurePreserving (a • ·) σ τ) :
      (σ.smulStabilizer G).map (MulAut.conj a).toMonoidHom ≤ τ.smulStabilizer G := by
    rw [← ha.map_eq]
    exact le_smulStabilizer_iff.mpr
      (Subgroup.smulInvariantMeasure_map_conj (H := σ.smulStabilizer G) (μ := σ) a)
  refine le_antisymm ?_ (hmap hg)
  have hi : MeasurePreserving (g⁻¹ • ·) ν μ := MeasurePreserving.symm (MeasurableEquiv.smul g) hg
  intro a ha
  apply Subgroup.mem_map_equiv.mpr
  simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, MulAut.conj_symm_apply] using
    hmap hi (Subgroup.mem_map_of_mem (MulAut.conj g⁻¹).toMonoidHom ha)

variable [TopologicalSpace G] [IsTopologicalGroup G]

variable (G μ) in
/-- The connected component of the identity in the stabilizer of the measure. -/
@[to_additive /-- The connected component of zero in the additive stabilizer of the measure. -/]
noncomputable def connectedSMulStabilizer : Subgroup G :=
  (μ.smulStabilizer G).ambientConnectedComponentOfOne

/-- The connected stabilizer is the ambient identity component of the stabilizer. -/
@[to_additive]
theorem connectedSMulStabilizer_def :
    μ.connectedSMulStabilizer G = (μ.smulStabilizer G).ambientConnectedComponentOfOne := (rfl)

/-- Membership in the connected stabilizer is membership in the component of the identity. -/
@[to_additive (attr := simp)]
theorem mem_connectedSMulStabilizer {g : G} :
    g ∈ μ.connectedSMulStabilizer G ↔
      g ∈ connectedComponentIn (μ.smulStabilizer G : Set G) 1 := by
  rw [connectedSMulStabilizer_def, ← SetLike.mem_coe, Subgroup.coe_ambientConnectedComponentOfOne]

/-- The identity component of the stabilizer preserves the measure. -/
@[to_additive]
theorem connectedSMulStabilizer_le_smulStabilizer :
    μ.connectedSMulStabilizer G ≤ μ.smulStabilizer G :=
  (μ.smulStabilizer G).ambientConnectedComponentOfOne_le

@[to_additive]
instance : SMulInvariantMeasure (μ.connectedSMulStabilizer G) X μ :=
  le_smulStabilizer_iff.mp connectedSMulStabilizer_le_smulStabilizer

@[to_additive]
instance : ConnectedSpace (μ.connectedSMulStabilizer G) :=
  inferInstanceAs (ConnectedSpace (μ.smulStabilizer G).ambientConnectedComponentOfOne)

/-- A connected subgroup that preserves the measure lies in its connected stabilizer. -/
@[to_additive]
theorem le_connectedSMulStabilizer {U : Subgroup G} [ConnectedSpace U]
    [SMulInvariantMeasure U X μ] : U ≤ μ.connectedSMulStabilizer G :=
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
theorem isClosed_connectedSMulStabilizer [TopologicalSpace G] [IsTopologicalGroup G]
    [FirstCountableTopology G] [TopologicalSpace X] [BorelSpace X] [ContinuousSMul G X]
    [HasOuterApproxClosed X] [IsFiniteMeasure μ] :
    IsClosed (μ.connectedSMulStabilizer G : Set G) :=
  Subgroup.isClosed_ambientConnectedComponentOfOne (μ.isClosed_smulStabilizer G)

end

section DensePowers

variable {G X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [HasOuterApproxClosed X]

/-- **Actions with dense powers.** A finite measure preserved by the action of `a`, where the
integer powers of `a` are dense, is invariant under the action of the whole group. -/
@[to_additive /-- **Actions with dense multiples.** A finite measure preserved by the action of
`a`, where the integer multiples of `a` are dense, is invariant under the action of the whole
group. -/]
theorem smulInvariantMeasure_of_denseRange_zpow [Group G] [TopologicalSpace G]
    [FirstCountableTopology G] [MulAction G X] [ContinuousSMul G X] {a : G}
    (ha : DenseRange (fun n : ℤ ↦ a ^ n)) {ν : Measure X} [IsFiniteMeasure ν]
    (hν : ν.map (a • ·) = ν) : SMulInvariantMeasure G X ν := by
  have hm : a ∈ ν.smulStabilizer G := mem_smulStabilizer_iff_map_eq.mpr hν
  have hsub : range (fun n : ℤ ↦ a ^ n) ⊆ (ν.smulStabilizer G : Set G) :=
    range_subset_iff.mpr fun n ↦ (ν.smulStabilizer G).zpow_mem hm n
  have hall := closure_minimal hsub (ν.isClosed_smulStabilizer G)
  rw [ha.closure_range] at hall
  exact ⟨fun g _ hs ↦
    (mem_smulStabilizer.mp (hall (mem_univ g))).measure_preimage hs.nullMeasurableSet⟩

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

end DensePowers

end MeasureTheory.Measure
