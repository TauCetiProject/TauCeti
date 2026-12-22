/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.SubordinatePartition
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Data.ENNReal.Inv
public import TauCeti.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.Probability.ConditionalProbability

/-!
# Haar measure on a partition atom

Restrict a measure to the group elements that stay in the current atom.
Its pushforward under the orbit map and the corresponding conditional
probability give the comparison measures in the leaf entropy argument.
The intended measure is Haar measure.

## References

* G. A. Margulis and G. M. Tomanov, Invariant measures for actions of unipotent groups over local
  fields on homogeneous spaces, Invent. Math. 116 (1994), 347–392, §9.3, pp. 381–383,
  doi:10.1007/BF01231565.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Topology

namespace TauCeti

section Leaf

variable {X V Y Z : Type*} [Group V] [MulAction V X] [MeasurableSpace V]

/-- Group elements that send the base point to its partition atom. -/
def leafSet (V : Type*) [Group V] [MulAction V X] (a : X → Y) (x : X) : Set V :=
  {v | a (v • x) = a x}

omit [MeasurableSpace V] in
@[simp] theorem mem_leafSet {v : V} {a : X → Y} {x : X} :
    v ∈ leafSet V a x ↔ a (v • x) = a x :=
  Iff.rfl

/-- Volume of the part of a leaf inside its atom. -/
noncomputable def leafVolume (m : Measure V) (a : X → Y) (x : X) : ℝ≥0∞ :=
  m (leafSet V a x)

theorem leafVolume_def (m : Measure V) (a : X → Y) (x : X) :
    leafVolume m a x = m (leafSet V a x) :=
  (rfl)

variable [MeasurableSpace X]

/-- Push forward the restriction of `m` to the leaf set by the orbit map. -/
noncomputable def leafMeasure (m : Measure V) (a : X → Y) (x : X) : Measure X :=
  (m.restrict (leafSet V a x)).map (fun v : V ↦ v • x)

theorem leafMeasure_def (m : Measure V) (a : X → Y) (x : X) :
    leafMeasure m a x = (m.restrict (leafSet V a x)).map (fun v : V ↦ v • x) :=
  (rfl)

/-- Push forward the conditional measure of the leaf set by the orbit map. -/
noncomputable def normalizedLeaf (m : Measure V) (a : X → Y) (x : X) : Measure X :=
  (ProbabilityTheory.cond m (leafSet V a x)).map (fun v : V ↦ v • x)

theorem normalizedLeaf_def (m : Measure V) (a : X → Y) (x : X) :
    normalizedLeaf m a x =
      (ProbabilityTheory.cond m (leafSet V a x)).map (fun v : V ↦ v • x) :=
  (rfl)

/-- Conditioning before the pushforward divides the leaf measure by its mass. -/
theorem normalizedLeaf_eq_inv_smul_leafMeasure [MeasurableSMul V X]
    (m : Measure V) (a : X → Y) (x : X) :
    normalizedLeaf m a x = (leafVolume m a x)⁻¹ • leafMeasure m a x := by
  rw [normalizedLeaf_def, ProbabilityTheory.cond, Measure.map_smul, leafVolume_def,
    leafMeasure_def]
  exact (measurable_smul_const x).aemeasurable

variable [MeasurableSMul V X] (m : Measure V) {a : X → Y} {b : X → Z}

theorem leafMeasure_apply (a : X → Y) (x : X) {s : Set X} (hs : MeasurableSet s) :
    leafMeasure m a x s = m {v : V | v • x ∈ s ∧ a (v • x) = a x} := by
  have hv : Measurable (fun v : V ↦ v • x) := measurable_smul_const x
  rw [leafMeasure_def, Measure.map_apply hv hs, Measure.restrict_apply (hv hs)]
  -- The preimage intersects the leaf set in precisely these two conditions.
  rfl

theorem normalizedLeaf_apply (a : X → Y) (x : X) {s : Set X} (hs : MeasurableSet s) :
    normalizedLeaf m a x s =
      m {v : V | v • x ∈ s ∧ a (v • x) = a x} / leafVolume m a x := by
  have hv : Measurable (fun v : V ↦ v • x) := measurable_smul_const x
  rw [normalizedLeaf_def, Measure.map_apply hv hs, cond_apply' (hv hs), inter_comm,
    leafVolume_def, div_eq_mul_inv, mul_comm]
  -- Membership in the preimage and in the leaf set gives the two conditions.
  rfl

@[simp] theorem leafMeasure_univ (a : X → Y) (x : X) :
    leafMeasure m a x univ = leafVolume m a x := by
  rw [leafMeasure_apply m a x MeasurableSet.univ]
  simp [leafVolume, leafSet]

/-- A positive finite leaf volume gives a probability on the orbit. -/
theorem isProbabilityMeasure_normalizedLeaf {x : X} (hp : leafVolume m a x ≠ 0)
    (hf : leafVolume m a x ≠ ∞) : IsProbabilityMeasure (normalizedLeaf m a x) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond m (leafSet V a x)) :=
    cond_isProbabilityMeasure_of_finite hp hf
  have hv : Measurable (fun v : V ↦ v • x) := measurable_smul_const x
  exact (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr this

/-- The normalized leaf gives mass one to its measurable orbit when its volume
is positive and finite. -/
theorem normalizedLeaf_orbit_self {x : X} (ho : MeasurableSet (MulAction.orbit V x))
    (hp : leafVolume m a x ≠ 0) (hf : leafVolume m a x ≠ ∞) :
    normalizedLeaf m a x (MulAction.orbit V x) = 1 := by
  rw [normalizedLeaf_apply m a x ho]
  have hset : {v : V | v • x ∈ MulAction.orbit V x ∧ a (v • x) = a x} = leafSet V a x := by
    ext v
    simp [MulAction.mem_orbit]
  rw [hset]
  exact ENNReal.div_self hp hf

/-- The normalized leaf gives mass zero to a different measurable orbit. -/
theorem normalizedLeaf_orbit_of_notMem (a : X → Y) {x y : X}
    (ho : MeasurableSet (MulAction.orbit V x)) (hn : y ∉ MulAction.orbit V x) :
    normalizedLeaf m a y (MulAction.orbit V x) = 0 := by
  rw [normalizedLeaf_apply m a y ho]
  have hset : {v : V | v • y ∈ MulAction.orbit V x ∧ a (v • y) = a y} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro v ⟨hv, -⟩
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hv
    exact hn ⟨v⁻¹ * g, by simp only [mul_smul, hg, inv_smul_smul]⟩
  rw [hset]
  simp

theorem measurableSet_leafSet [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ha : Measurable a) (x : X) : MeasurableSet (leafSet V a x) :=
  (measurable_smul_const x) (ha (measurableSet_singleton (a x)))

section Measurable

variable [MeasurableSpace Y] [MeasurableEq Y] [SFinite m]

omit [MeasurableSMul V X] in
/-- For s-finite `m` the restricted orbit measure depends measurably on the base point. -/
theorem measurable_leafMeasure [MeasurableSMul₂ V X] (ha : Measurable a) :
    Measurable (leafMeasure m a) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hm : Measurable (fun p : X × V ↦ p.2 • p.1) := measurable_snd.smul measurable_fst
  have hS : MeasurableSet {p : X × V | p.2 • p.1 ∈ s ∧ a (p.2 • p.1) = a p.1} :=
    (hm hs).inter (measurableSet_eq_fun (ha.comp hm) (ha.comp measurable_fst))
  simp_rw [leafMeasure_apply m a _ hs]
  exact measurable_measure_prodMk_left hS

omit [MeasurableSMul V X] in
/-- The volume of each leaf is measurable in the base point for s-finite `m`. -/
theorem measurable_leafVolume [MeasurableSMul₂ V X] (ha : Measurable a) :
    Measurable (leafVolume m a) := by
  have h := Measure.measurable_measure.mp (measurable_leafMeasure m ha) univ MeasurableSet.univ
  simpa only [leafMeasure_univ] using h

omit [MeasurableSMul V X] in
/-- The normalized leaf is measurable in its base point for s-finite `m`. -/
theorem measurable_normalizedLeaf [MeasurableSMul₂ V X] (ha : Measurable a) :
    Measurable (normalizedLeaf m a) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [normalizedLeaf_eq_inv_smul_leafMeasure, smul_apply, smul_eq_mul]
  exact (measurable_leafVolume m ha).inv.mul
    (Measure.measurable_measure.mp (measurable_leafMeasure m ha) s hs)

end Measurable

section ChangePoint

variable [MeasurableMul V] [m.IsMulRightInvariant] {x y : X}

/-- For right-invariant `m`, the leaf measure is constant on each atom within an orbit. -/
theorem leafMeasure_eq_of_mem (hy : a y = a x) (ho : y ∈ MulAction.orbit V x) :
    leafMeasure m a y = leafMeasure m a x := by
  obtain ⟨g, rfl⟩ := ho
  ext s hs
  rw [leafMeasure_apply m a _ hs, leafMeasure_apply m a x hs, hy,
    ← measure_preimage_mul_right m g {v : V | v • x ∈ s ∧ a (v • x) = a x}]
  simp only [preimage_ofPred_eq, mul_smul]

omit [MeasurableSpace X] [MeasurableSMul V X] in
/-- Right invariance makes leaf volume constant on each atom inside an orbit. -/
theorem leafVolume_eq_of_mem (hy : a y = a x) (ho : y ∈ MulAction.orbit V x) :
    leafVolume m a y = leafVolume m a x := by
  obtain ⟨g, rfl⟩ := ho
  rw [leafVolume, leafVolume, ← measure_preimage_mul_right m g (leafSet V a x)]
  simp only [leafSet, hy, preimage_ofPred_eq, mul_smul]

/-- Under right invariance the same atom and orbit give the same normalized leaf. -/
theorem normalizedLeaf_eq_of_mem (hy : a y = a x) (ho : y ∈ MulAction.orbit V x) :
    normalizedLeaf m a y = normalizedLeaf m a x := by
  simp only [normalizedLeaf_eq_inv_smul_leafMeasure, leafVolume_eq_of_mem m hy ho,
    leafMeasure_eq_of_mem m hy ho]

end ChangePoint

variable [MeasurableSpace Z] {x : X}

/-- The comparison mass of a refined atom is its relative volume. -/
theorem normalizedLeaf_preimage_singleton [MeasurableSingletonClass Z]
    (hb : Measurable b) (h : b ⁻¹' {b x} ⊆ a ⁻¹' {a x}) :
    normalizedLeaf m a x (b ⁻¹' {b x}) = leafVolume m b x / leafVolume m a x := by
  rw [normalizedLeaf_apply m a x (hb (measurableSet_singleton (b x)))]
  congr 2
  exact Set.ext fun _ ↦ and_iff_left_of_imp (@h _)

/-- Normalization on a finer atom agrees with restriction and normalization
of the larger leaf measure, including when the larger atom has zero volume. -/
theorem normalizedLeaf_apply_eq_div_of_subset [MeasurableSingletonClass Z] (hb : Measurable b)
    (h : b ⁻¹' {b x} ⊆ a ⁻¹' {a x})
    (hf : leafVolume m a x ≠ ∞) {s : Set X}
    (hs : MeasurableSet s) :
    normalizedLeaf m b x s =
      normalizedLeaf m a x (s ∩ b ⁻¹' {b x}) / normalizedLeaf m a x (b ⁻¹' {b x}) := by
  by_cases hp : leafVolume m a x = 0
  · have hz : leafVolume m b x = 0 := by
      apply measure_mono_null _ hp
      exact fun v hv ↦ mem_leafSet.mpr (h (mem_leafSet.mp hv))
    have h₁ : leafMeasure m a x = 0 :=
      Measure.measure_univ_eq_zero.mp ((leafMeasure_univ m a x).trans hp)
    have h₂ : leafMeasure m b x = 0 :=
      Measure.measure_univ_eq_zero.mp ((leafMeasure_univ m b x).trans hz)
    simp [normalizedLeaf_eq_inv_smul_leafMeasure, h₁, h₂]
  rw [normalizedLeaf_preimage_singleton m hb h, normalizedLeaf_apply m b x hs,
    normalizedLeaf_apply m a x (hs.inter (hb (measurableSet_singleton (b x)))),
    ENNReal.div_div_div_cancel_right hp hf]
  congr 2
  exact Set.ext fun _ ↦ (and_iff_left_of_imp fun h' ↦ h h'.2).symm

omit [MeasurableSMul V X] in
/-- The conditional Haar mass of a second label is measurable.
This holds without a refinement assumption. -/
theorem measurable_normalizedLeaf_preimage_singleton
    [MeasurableSpace Y] [MeasurableEq Y] [MeasurableEq Z]
    [MeasurableSMul₂ V X] [SFinite m] (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x ↦ normalizedLeaf m a x (b ⁻¹' {b x})) := by
  let c := fun x ↦ (b x, a x)
  have he (x : X) : normalizedLeaf m a x (b ⁻¹' {b x}) = leafVolume m c x / leafVolume m a x := by
    rw [normalizedLeaf_apply m a x (hb (measurableSet_singleton (b x)))]
    simp [leafVolume, leafSet, c]
  simp_rw [he]
  exact (measurable_leafVolume m (hb.prodMk ha)).div (measurable_leafVolume m ha)

/-- The leaf law gives full mass to the atom through its base point. -/
theorem ae_normalizedLeaf_eq [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ha : Measurable a) (x : X) :
    ∀ᵐ y ∂normalizedLeaf m a x, a y = a x := by
  have hs : MeasurableSet {y | ¬a y = a x} := (ha (measurableSet_singleton _)).compl
  rw [ae_iff, normalizedLeaf_apply m a x hs]
  simp

end Leaf

namespace SubordinatePartition

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [MulAction G X]
  [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {V : Subgroup G}
  [MeasurableSpace V] (m : Measure V) {μ : Measure X}
  (η : SubordinatePartition G μ V Y)

/-- The leaf volume is positive almost everywhere. -/
theorem ae_leafVolume_ne_zero [m.IsOpenPosMeasure] :
    ∀ᵐ x ∂μ, leafVolume m η.label x ≠ 0 := by
  filter_upwards [η.ae_isSubordinateAt] with x hx
  obtain ⟨U, hu, hu1, hU⟩ := (isSubordinateAt_iff.mp hx).2
  refine (m.measure_pos_of_mem_nhds (x := 1) (s := leafSet V η.label x) ?_).ne'
  refine Filter.mem_of_superset (hu.mem_nhds hu1) fun v hv ↦ ?_
  rw [mem_leafSet, Subgroup.smul_def]
  exact hU ⟨v, hv, rfl⟩

/-- If the action is almost everywhere free, leaf volumes are finite almost everywhere. -/
theorem ae_leafVolume_ne_top [IsFiniteMeasureOnCompacts m]
    (hfree : ∀ᵐ x ∂μ, Function.Injective (fun v : V ↦ v • x)) :
    ∀ᵐ x ∂μ, leafVolume m η.label x ≠ ∞ := by
  filter_upwards [η.ae_isSubordinateAt, hfree] with x hx hinj
  obtain ⟨K, hK, h⟩ := (isSubordinateAt_iff.mp hx).1
  have hs : leafSet V η.label x ⊆ K := by
    intro v hv
    have hv' : v • x ∈ η.label ⁻¹' {η.label x} := mem_leafSet.mp hv
    obtain ⟨w, hw, he⟩ := h hv'
    exact (hinj ((Subgroup.smul_def w x).trans he)) ▸ hw
  exact ((measure_mono hs).trans_lt hK.measure_lt_top).ne

variable [MeasurableSMul V X]

/-- Almost everywhere freeness gives a probability on almost every leaf. -/
theorem ae_isProbabilityMeasure_normalizedLeaf [m.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts m]
    (hfree : ∀ᵐ x ∂μ, Function.Injective (fun v : V ↦ v • x)) :
    ∀ᵐ x ∂μ, IsProbabilityMeasure (normalizedLeaf m η.label x) := by
  filter_upwards [η.ae_leafVolume_ne_zero m, η.ae_leafVolume_ne_top m hfree] with x hx hf
  exact isProbabilityMeasure_normalizedLeaf m hx hf

end SubordinatePartition

end TauCeti
