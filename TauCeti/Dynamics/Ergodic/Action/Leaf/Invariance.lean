/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Leaf.Uniqueness
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# From a Haar average to global invariance

A translation of a leaf preserves its volume until the translated point
leaves its atom. The measure of the points that leave their atom tends to
zero as the group element tends to the identity. Conjugating an arbitrary
translation by the contracting transformation now proves invariance.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TauCeti

section Local

variable {X V Y : Type*} [Group V] [MulAction V X] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableEq Y] {μ : Measure X} [IsProbabilityMeasure μ]

variable [MeasurableSpace V] [MeasurableMul V] [MeasurableSMul₂ V X]
  (m : Measure V) [m.IsMulLeftInvariant] [SFinite m] {a : X → Y}

omit [SFinite m] in
private theorem normalizedLeaf_translate_le (ha : Measurable a) (v : V) (x : X)
    {s : Set X} (hs : MeasurableSet s) :
    normalizedLeaf m a x {y | v • y ∈ s ∧ a (v • y) = a y} ≤ normalizedLeaf m a x s := by
  have hv : Measurable (fun y : X ↦ v • y) := measurable_id.const_smul v
  have hm : MeasurableSet {y | v • y ∈ s ∧ a (v • y) = a y} :=
    (hv hs).inter (measurableSet_eq_fun (ha.comp hv) ha)
  rw [normalizedLeaf_apply m a x hm, normalizedLeaf_apply m a x hs,
    ← measure_preimage_mul m v {g : V | g • x ∈ s ∧ a (g • x) = a x}]
  apply ENNReal.div_le_div_right
  apply measure_mono
  rintro g ⟨⟨hgs, hga⟩, hg⟩
  change (v * g) • x ∈ s ∧ a ((v * g) • x) = a x
  rw [mul_smul]
  exact ⟨hgs, hga.trans hg⟩

omit [IsProbabilityMeasure μ] in
/-- The mass gained by translating a set is bounded by the probability
of leaving the current atom, uniformly over all measurable sets. -/
theorem measure_translate_le_add (ha : Measurable a) (he : leafAverage μ m a = μ)
    (v : V) {s : Set X} (hs : MeasurableSet s) :
    μ ((fun y : X ↦ v • y) ⁻¹' s) ≤ μ s + μ {y | a (v • y) ≠ a y} := by
  have hv : Measurable (fun y : X ↦ v • y) := measurable_id.const_smul v
  let E := {y | v • y ∈ s ∧ a (v • y) = a y}
  have hE : MeasurableSet E := (hv hs).inter (measurableSet_eq_fun (ha.comp hv) ha)
  have hle : μ E ≤ μ s := by
    conv_lhs => rw [← he]
    conv_rhs => rw [← he]
    have hm := (measurable_normalizedLeaf m ha).aemeasurable (μ := μ)
    rw [leafAverage, Measure.bind_apply hE hm, Measure.bind_apply hs hm]
    exact lintegral_mono fun x ↦ normalizedLeaf_translate_le m ha v x hs
  have hsub : (fun y : X ↦ v • y) ⁻¹' s ⊆ E ∪ {y | a (v • y) ≠ a y} := by
    intro y hy
    by_cases h : a (v • y) = a y
    · exact Or.inl ⟨hy, h⟩
    exact Or.inr h
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hle le_rfl))

end Local

variable {X G Y : Type*} [Group G] [TopologicalSpace G] [MulAction G X] {V : Subgroup G}
  [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] (η : SubordinatePartition G μ V Y)

/-- The probability of a change of label tends to zero under translations
that tend to the identity. -/
theorem SubordinatePartition.tendsto_measure_change [MeasurableConstSMul V X]
    {v : ℕ → V} (hv : Tendsto v atTop (𝓝 1)) :
    Tendsto (fun n ↦ μ {x | η.label (v n • x) ≠ η.label x}) atTop (𝓝 0) := by
  let E (n : ℕ) := {x | η.label (v n • x) ≠ η.label x}
  have hm (n : ℕ) : MeasurableSet (E n) :=
    (measurableSet_eq_fun (η.measurable_label.comp (measurable_id.const_smul (v n)))
      η.measurable_label).compl
  have h : Tendsto (fun n ↦ ∫⁻ x, (E n).indicator 1 x ∂μ) atTop (𝓝 (∫⁻ _x, (0 : ℝ≥0∞) ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence 1
      (fun n ↦ measurable_one.indicator (hm n)) ?_ ?_ ?_
    · exact fun n ↦ Eventually.of_forall fun x ↦ indicator_le_self' (fun _ _ ↦ bot_le) x
    · simp
    filter_upwards [η.ae_isSubordinateAt] with x hx
    obtain ⟨U, ho, h1, hu⟩ := (isSubordinateAt_iff.mp hx).2
    have hstay : ∀ᶠ n in atTop, η.label (v n • x) = η.label x := by
      filter_upwards [hv (ho.mem_nhds h1)] with n hn using hu ⟨v n, hn, rfl⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [hstay] with n hn
    exact (indicator_of_notMem (show x ∉ E n from not_not.mpr hn) _).symm
  rw [lintegral_zero] at h
  exact h.congr fun n ↦ lintegral_indicator_one (hm n)

variable (A : ExpandingAction μ V) [MeasurableSpace V] [MeasurableMul V] [MeasurableSMul₂ V X]
  (m : Measure V) [m.IsMulLeftInvariant] [SFinite m]

include A in
/-- A stationary probability which equals its Haar average is invariant under
the full leaf group. -/
theorem smulInvariantMeasure_of_leafAverage_eq (he : leafAverage μ m η.label = μ) :
    SMulInvariantMeasure V X μ := by
  constructor
  intro v s hs
  have hv : Measurable (fun x : X ↦ v • x) := measurable_id.const_smul v
  have hinv : μ.map (fun x : X ↦ v • x) = μ := by
    apply Measure.eq_of_le_of_measure_univ_eq _ (by
      rw [Measure.map_apply hv MeasurableSet.univ, preimage_univ])
    apply Measure.le_iff.mpr
    intro U hU
    rw [Measure.map_apply hv hU]
    have ht := η.tendsto_measure_change (A.contracting v)
    have hl := (tendsto_const_nhds (x := μ U)).add ht
    rw [add_zero] at hl
    apply ge_of_tendsto hl
    refine Eventually.of_forall fun n ↦ ?_
    let W := A.T^[n] ⁻¹' U
    let w := A.D.symm^[n] v
    have hW : MeasurableSet W := (A.preserving.iterate n).measurable hU
    have hw : Measurable (fun x : X ↦ w • x) := measurable_id.const_smul w
    have h₁ : μ W = μ U := (A.preserving.iterate n).measure_preimage hU.nullMeasurableSet
    have h₂ : μ ((fun x : X ↦ w • x) ⁻¹' W) = μ ((fun x : X ↦ v • x) ⁻¹' U) := by
      rw [← (A.preserving_symm.iterate n).measure_preimage (hw hW).nullMeasurableSet]
      congr 1
      ext x
      change A.T^[n] (A.D.symm^[n] v • A.T.symm^[n] x) ∈ U ↔ v • x ∈ U
      have hinv : Function.LeftInverse A.T A.T.symm := A.T.apply_symm_apply
      rw [← iterate_smul_of_equivariant A.equivariant_symm, hinv.iterate n (v • x)]
    have h := measure_translate_le_add m η.measurable_label he w hW
    rw [h₁, h₂] at h
    exact h
  rw [← Measure.map_apply hv hs, hinv]

end TauCeti
