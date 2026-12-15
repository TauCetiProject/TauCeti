/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.SubordinatePartition
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Haar measure on a partition atom

Restrict Haar measure to the group elements that stay in the current
atom. Push this measure forward to the orbit and divide by its mass.
All evaluations are measurable, even when the label has uncountably
many values.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

section Leaf

variable {X V Y Z : Type*} [Group V] [MulAction V X] [MeasurableSpace V]

/-- Group elements that send the base point to its partition atom. -/
def leafSet (V : Type*) [Group V] [MulAction V X] (a : X → Y) (x : X) : Set V :=
  {v | a (v • x) = a x}

/-- Volume of the part of a leaf inside its atom. -/
noncomputable def leafVolume (m : Measure V) (a : X → Y) (x : X) : ℝ≥0∞ :=
  m (leafSet V a x)

variable [MeasurableSpace X]

/-- Haar measure along the orbit, restricted to the current atom. -/
noncomputable def leafMeasure (m : Measure V) (a : X → Y) (x : X) : Measure X :=
  (m.restrict (leafSet V a x)).map (fun v : V ↦ v • x)

/-- The normalized Haar law of the atom through the current point. -/
noncomputable def normalizedLeaf (m : Measure V) (a : X → Y) (x : X) : Measure X :=
  (leafVolume m a x)⁻¹ • leafMeasure m a x

variable [MeasurableSMul₂ V X] (m : Measure V) {a : X → Y} {b : X → Z}

theorem leafMeasure_apply (a : X → Y) (x : X) {s : Set X} (hs : MeasurableSet s) :
    leafMeasure m a x s = m {v : V | v • x ∈ s ∧ a (v • x) = a x} := by
  have hv : Measurable (fun v : V ↦ v • x) := measurable_id.smul_const x
  rw [leafMeasure, Measure.map_apply hv hs, Measure.restrict_apply (hv hs)]
  rfl

theorem normalizedLeaf_apply (a : X → Y) (x : X) {s : Set X} (hs : MeasurableSet s) :
    normalizedLeaf m a x s =
      m {v : V | v • x ∈ s ∧ a (v • x) = a x} / leafVolume m a x := by
  rw [normalizedLeaf, smul_apply, smul_eq_mul, leafMeasure_apply m a x hs,
    div_eq_mul_inv, mul_comm]

theorem leafMeasure_univ (a : X → Y) (x : X) : leafMeasure m a x univ = leafVolume m a x := by
  rw [leafMeasure_apply m a x MeasurableSet.univ]
  simp [leafVolume, leafSet]

theorem isProbabilityMeasure_normalizedLeaf {x : X} (hp : leafVolume m a x ≠ 0)
    (hf : leafVolume m a x ≠ ∞) : IsProbabilityMeasure (normalizedLeaf m a x) where
  measure_univ := by
    rw [normalizedLeaf, smul_apply, smul_eq_mul, leafMeasure_univ, ENNReal.inv_mul_cancel hp hf]

section Measurable

variable [MeasurableSpace Y] [MeasurableEq Y] [SFinite m]

omit [SFinite m] in
theorem measurableSet_leafSet (ha : Measurable a) (x : X) :
    MeasurableSet (leafSet V a x) :=
  (measurable_id.smul_const x) (ha (measurableSet_singleton (a x)))

theorem measurable_leafMeasure (ha : Measurable a) : Measurable (leafMeasure m a) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  let F : X → V → ℝ≥0∞ :=
    fun x ↦ {v : V | v • x ∈ s ∧ a (v • x) = a x}.indicator 1
  have hm : Measurable (fun p : X × V ↦ p.2 • p.1) := measurable_snd.smul measurable_fst
  have hF : Measurable (Function.uncurry F) :=
    measurable_one.indicator ((hm hs).inter (measurableSet_eq_fun (ha.comp hm)
      (ha.comp measurable_fst)))
  have he (x : X) : leafMeasure m a x s = ∫⁻ v, F x v ∂m := by
    rw [leafMeasure_apply m a x hs]
    exact (lintegral_indicator_one ((measurable_id.smul_const x) hs |>.inter
      (measurableSet_leafSet ha x))).symm
  simp_rw [he]
  exact hF.lintegral_prod_right

theorem measurable_leafVolume (ha : Measurable a) : Measurable (leafVolume m a) := by
  have h := Measure.measurable_measure.mp (measurable_leafMeasure m ha) univ MeasurableSet.univ
  simpa only [leafMeasure_univ] using h

theorem measurable_normalizedLeaf (ha : Measurable a) :
    Measurable (normalizedLeaf m a) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  exact (measurable_leafVolume m ha).inv.mul
    (Measure.measurable_measure.mp (measurable_leafMeasure m ha) s hs)

end Measurable

section ChangePoint

variable [MeasurableMul V] [m.IsMulRightInvariant] {x y : X}

/-- The restricted Haar measure has the same value at every point
of an orbit that belongs to the same atom. -/
theorem leafMeasure_eq_of_mem (hy : a y = a x) (ho : y ∈ MulAction.orbit V x) :
    leafMeasure m a y = leafMeasure m a x := by
  obtain ⟨g, rfl⟩ := ho
  ext s hs
  rw [leafMeasure_apply m a _ hs, leafMeasure_apply m a x hs, hy,
    ← measure_preimage_mul_right m g {v : V | v • x ∈ s ∧ a (v • x) = a x}]
  simp only [preimage_ofPred_eq, mul_smul]

omit [MeasurableSpace X] [MeasurableSMul₂ V X] in
theorem leafVolume_eq_of_mem (hy : a y = a x) (ho : y ∈ MulAction.orbit V x) :
    leafVolume m a y = leafVolume m a x := by
  obtain ⟨g, rfl⟩ := ho
  rw [leafVolume, leafVolume, ← measure_preimage_mul_right m g (leafSet V a x)]
  simp only [leafSet, hy, preimage_ofPred_eq, mul_smul]

theorem normalizedLeaf_eq_of_mem (hy : a y = a x) (ho : y ∈ MulAction.orbit V x) :
    normalizedLeaf m a y = normalizedLeaf m a x := by
  rw [normalizedLeaf, leafVolume_eq_of_mem m hy ho, leafMeasure_eq_of_mem m hy ho]
  rfl

end ChangePoint

variable [MeasurableSpace Z] [MeasurableEq Z] {x : X}

/-- The comparison mass of a refined atom is its relative volume. -/
theorem normalizedLeaf_atom (hb : Measurable b) (h : b ⁻¹' {b x} ⊆ a ⁻¹' {a x}) :
    normalizedLeaf m a x (b ⁻¹' {b x}) = leafVolume m b x / leafVolume m a x := by
  rw [normalizedLeaf_apply m a x (hb (measurableSet_singleton (b x)))]
  congr 2
  exact Set.ext fun _ ↦ and_iff_left_of_imp (@h _)

theorem div_div_cancel {u v t : ℝ≥0∞} (ht : t ≠ 0) (ht' : t ≠ ∞) :
    u / t / (v / t) = u / v := by
  have h0 : t⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ht'
  have hf : t⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr ht
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr hf) (Or.inr h0), inv_inv, mul_mul_mul_comm,
    ENNReal.inv_mul_cancel ht ht', mul_one]

/-- Normalizing directly on the finer atom gives the same probability
as restricting and normalizing the probability of the larger atom. -/
theorem normalizedLeaf_of_subset (hb : Measurable b) (h : b ⁻¹' {b x} ⊆ a ⁻¹' {a x})
    (hp : leafVolume m a x ≠ 0) (hf : leafVolume m a x ≠ ∞) {s : Set X}
    (hs : MeasurableSet s) :
    normalizedLeaf m b x s =
      normalizedLeaf m a x (s ∩ b ⁻¹' {b x}) / normalizedLeaf m a x (b ⁻¹' {b x}) := by
  rw [normalizedLeaf_atom m hb h, normalizedLeaf_apply m b x hs,
    normalizedLeaf_apply m a x (hs.inter (hb (measurableSet_singleton (b x)))),
    div_div_cancel hp hf]
  congr 2
  exact Set.ext fun _ ↦ (and_iff_left_of_imp fun h' ↦ h h'.2).symm

variable [MeasurableSpace Y] [MeasurableEq Y]

/-- The conditional Haar mass of a second label is measurable.
This holds without a refinement assumption. -/
theorem measurable_normalizedLeaf_atom [SFinite m] (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x ↦ normalizedLeaf m a x (b ⁻¹' {b x})) := by
  have : MeasurableEq (Z × Y) := by
    constructor
    have h₁ : MeasurableSet {p : (Z × Y) × (Z × Y) | p.1.1 = p.2.1} :=
      measurableSet_eq_fun measurable_fst.fst measurable_snd.fst
    have h₂ : MeasurableSet {p : (Z × Y) × (Z × Y) | p.1.2 = p.2.2} :=
      measurableSet_eq_fun measurable_fst.snd measurable_snd.snd
    simpa only [diagonal, Prod.ext_iff, ofPred_and] using h₁.inter h₂
  let c := fun x ↦ (b x, a x)
  have he (x : X) : normalizedLeaf m a x (b ⁻¹' {b x}) = leafVolume m c x / leafVolume m a x := by
    rw [normalizedLeaf_apply m a x (hb (measurableSet_singleton (b x)))]
    simp [leafVolume, leafSet, c]
  simp_rw [he]
  exact (measurable_leafVolume m (hb.prodMk ha)).div (measurable_leafVolume m ha)

/-- The leaf law gives full mass to the atom through its base point. -/
theorem ae_mem_atom_normalizedLeaf (ha : Measurable a) (x : X) :
    ∀ᵐ y ∂normalizedLeaf m a x, a y = a x := by
  apply ae_iff.mpr
  change normalizedLeaf m a x (a ⁻¹' {a x})ᶜ = 0
  rw [normalizedLeaf_apply m a x (ha (measurableSet_singleton (a x))).compl]
  simp

end Leaf

namespace SubordinatePartition

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [MulAction G X]
  [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {V : Subgroup G}
  [MeasurableSpace V] (m : Measure V) [m.IsHaarMeasure] {μ : Measure X}
  (η : SubordinatePartition G μ V Y)

/-- A neighborhood inside the atom gives it positive volume. -/
theorem ae_leafVolume_ne_zero :
    ∀ᵐ x ∂μ, leafVolume m η.label x ≠ 0 := by
  filter_upwards [η.ae_isSubordinateAt] with x hx
  obtain ⟨U, hu, hu1, hU⟩ := (isSubordinateAt_iff.mp hx).2
  refine (m.measure_pos_of_mem_nhds (x := 1) (s := leafSet V η.label x) ?_).ne'
  exact Filter.mem_of_superset (hu.mem_nhds hu1) fun v hv ↦ hU ⟨v, hv, rfl⟩

/-- On a free leaf the compact set of representatives bounds the entire
preimage in the acting group. -/
theorem ae_leafVolume_ne_top
    (hfree : ∀ᵐ x ∂μ, Function.Injective (fun v : V ↦ v • x)) :
    ∀ᵐ x ∂μ, leafVolume m η.label x ≠ ∞ := by
  filter_upwards [η.ae_isSubordinateAt, hfree] with x hx hinj
  obtain ⟨K, hK, h⟩ := (isSubordinateAt_iff.mp hx).1
  have hs : leafSet V η.label x ⊆ K := by
    intro v hv
    obtain ⟨w, hw, he⟩ := h hv
    exact (hinj he) ▸ hw
  exact ((measure_mono hs).trans_lt hK.measure_lt_top).ne

variable [MeasurableSMul₂ V X]

theorem ae_isProbabilityMeasure_normalizedLeaf
    (hfree : ∀ᵐ x ∂μ, Function.Injective (fun v : V ↦ v • x)) :
    ∀ᵐ x ∂μ, IsProbabilityMeasure (normalizedLeaf m η.label x) := by
  filter_upwards [η.ae_leafVolume_ne_zero m, η.ae_leafVolume_ne_top m hfree] with x hx hf
  exact isProbabilityMeasure_normalizedLeaf m hx hf

end SubordinatePartition

end TauCeti
