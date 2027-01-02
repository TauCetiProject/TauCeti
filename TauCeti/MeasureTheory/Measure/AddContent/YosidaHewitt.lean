/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import TauCeti.MeasureTheory.Measure.AddContent.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import TauCeti.MeasureTheory.SetAlgebra

/-!
# The Yosida–Hewitt decomposition of a nonnegative finitely additive set function

Let `m` be a finitely additive set function on the measurable sets of a measurable space `α`, with
values in `[0, ∞]`, that is, `m : AddContent ℝ≥0∞ {s : Set α | MeasurableSet s}`. Its *countably
additive part* `m.countablyAdditivePart` is the largest measure below `m`. It is given on every set
`s` by the infimum of the sums `∑' i, m (f i)` over the countable covers of `s` by measurable sets
`f i`, that is, it is the measure that Carathéodory's construction gives for `m`, although `m` is
not assumed to be countably subadditive.

The set function `m` is *purely finitely additive* when `0` is the only measure below it. If `m` has
finite mass, then `m` minus its countably additive part is purely finitely additive, and this is
the only way to write `m` as the sum of a measure and of a purely finitely additive set function.
This is the decomposition of Yosida and Hewitt.

The map `m ↦ m.countablyAdditivePart` is additive, commutes with finite scalars, lies between `0`
and the identity, and fixes the measures. For `m` of finite mass, these are the laws, on the
positive cone, of the band projection from the bounded finitely additive set functions onto the
countably additive ones.

Values at sets that are not measurable play no role: the comparisons and the decomposition are on
the measurable sets.

## Main definitions

* `MeasureTheory.AddContent.countablyAdditivePart`: the largest measure below `m`.
* `MeasureTheory.AddContent.IsPurelyFinitelyAdditive`: the only measure below `m` is `0`.
* `MeasureTheory.AddContent.purelyFinitelyAdditivePart`: the difference of `m` and of its countably
  additive part, for `m` of finite mass.

## Main statements

* `MeasureTheory.AddContent.le_countablyAdditivePart_iff`: a measure is below the countably additive
  part of `m` exactly when it is below `m` on the measurable sets.
* `MeasureTheory.AddContent.countablyAdditivePart_add`,
  `MeasureTheory.AddContent.countablyAdditivePart_smul`: the countably additive part is additive and
  commutes with finite scalars, without any finiteness of the mass.
* `MeasureTheory.AddContent.IsPurelyFinitelyAdditive.exists_measure_lt_apply_compl_eq_zero`: a
  purely finitely additive set function is carried by sets of arbitrarily small `μ`-measure, for
  every finite measure `μ`.
* `MeasureTheory.AddContent.isPurelyFinitelyAdditive_iff_forall_apply_singleton`: on a countable
  space with measurable points, the purely finitely additive set functions are those that vanish at
  the points.
* `MeasureTheory.AddContent.countablyAdditivePart_add_purelyFinitelyAdditivePart_apply`,
  `MeasureTheory.AddContent.isPurelyFinitelyAdditive_purelyFinitelyAdditivePart`: the existence of
  the decomposition, for `m` of finite mass.
* `MeasureTheory.AddContent.countablyAdditivePart_eq_of_forall_apply_eq_add`,
  `MeasureTheory.AddContent.purelyFinitelyAdditivePart_apply_eq_of_forall_apply_eq_add`: its
  uniqueness.

## References

* K. Yosida and E. Hewitt, *Finitely additive measures*, Trans. Amer. Math. Soc. 72 (1952), 46–66,
  Theorems 1.23 and 1.24 for the decomposition.

## Provenance

Adapted from LMLExplore (https://github.com/LeanMachineLearning/LMLExplore), commit
`cfea14054091173f5a8178327b47a4b3918f5b0e`, Apache 2.0, Copyright (c) 2026 LMLExplore contributors:
file `LMLExplore/MeasureTheory/Measure/AddContent/YosidaHewitt.lean`, declarations
`MeasureTheory.countablyAdditivePart`, `MeasureTheory.isGreatest_countablyAdditivePart`,
`MeasureTheory.countablyAdditivePart_fun_sub_countablyAdditivePart_self_eq_zero`,
`MeasureTheory.eq_countablyAdditivePart`, `MeasureTheory.apply_eq_sub_countablyAdditivePart` and
`MeasureTheory.exists_measurableSet_add_sub_countablyAdditivePart_lt`. There the countably additive
part is defined as a supremum of measures. Here it is defined by the formula with countable covers,
from which its additivity and the singularity of the purely finitely additive part are proved.
-/

public section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory.AddContent

variable {α : Type*} [mα : MeasurableSpace α]
  {m n p : AddContent ℝ≥0∞ {s : Set α | MeasurableSet s}} {μ : Measure α} {s : Set α}

/-! ### The countably additive part -/

/-- The outer measure of the countable covers by measurable sets: every measurable set is
Carathéodory measurable for it, by the finite additivity of `m`. -/
private theorem le_caratheodory (m : AddContent ℝ≥0∞ {s : Set α | MeasurableSet s}) :
    mα ≤ (inducedOuterMeasure (P := MeasurableSet) (fun t _ ↦ m t) .empty
      addContent_empty).caratheodory := fun _ ht ↦
  isCaratheodory_inducedOuterMeasure_of_mem isSetRing_measurableSet.isSetSemiring m ht

/-- The **countably additive part** of a finitely additive set function `m` on the measurable sets,
with values in `[0, ∞]`. It is the largest measure below `m` on the measurable sets
(`MeasureTheory.AddContent.le_countablyAdditivePart_iff`), and its value at a set `s` is the infimum
of `∑' i, m (f i)` over the countable covers of `s` by measurable sets `f i`
(`MeasureTheory.AddContent.countablyAdditivePart_apply`). -/
noncomputable def countablyAdditivePart (m : AddContent ℝ≥0∞ {s : Set α | MeasurableSet s}) :
    Measure α :=
  (inducedOuterMeasure (P := MeasurableSet) (fun t _ ↦ m t) .empty addContent_empty).toMeasure
    (le_caratheodory m)

/-- The countably additive part of `m` is below `m` on the measurable sets. -/
theorem countablyAdditivePart_apply_le (m : AddContent ℝ≥0∞ {s : Set α | MeasurableSet s})
    (hs : MeasurableSet s) : m.countablyAdditivePart s ≤ m s := by
  rw [countablyAdditivePart, toMeasure_apply _ _ hs]
  exact le_inducedOuterMeasure.1 le_rfl s hs

/-- The value of the countably additive part of `m` at a set `s` is the infimum of `∑' i, m (f i)`
over the countable covers of `s` by measurable sets `f i`. -/
theorem countablyAdditivePart_apply (m : AddContent ℝ≥0∞ {s : Set α | MeasurableSet s})
    (s : Set α) :
    m.countablyAdditivePart s =
      ⨅ (f : ℕ → Set α) (_ : ∀ i, MeasurableSet (f i)) (_ : s ⊆ ⋃ i, f i), ∑' i, m (f i) := by
  have h : m.countablyAdditivePart s =
      inducedOuterMeasure (P := MeasurableSet) (fun t _ ↦ m t) .empty addContent_empty s :=
    le_antisymm (le_inducedOuterMeasure (μ := m.countablyAdditivePart.toOuterMeasure).2
      (fun _ ht ↦ m.countablyAdditivePart_apply_le ht) s) (le_toMeasure_apply _ _ s)
  rw [h, inducedOuterMeasure,
    OuterMeasure.ofFunction_eq_iInf_mem (P := MeasurableSet) _ _ fun t ht ↦ extend_eq_top _ ht]
  refine iInf_congr fun f ↦ iInf_congr fun hf ↦ iInf_congr fun _ ↦ tsum_congr fun i ↦ ?_
  exact extend_eq _ (hf i)

/-- **The countably additive part of `m` is the largest measure below `m`**: a measure is below it
exactly when it is below `m` on the measurable sets. -/
theorem le_countablyAdditivePart_iff :
    μ ≤ m.countablyAdditivePart ↔ ∀ s, MeasurableSet s → μ s ≤ m s := by
  refine ⟨fun h s hs ↦ (h s).trans (m.countablyAdditivePart_apply_le hs), fun h ↦
    Measure.le_iff.2 fun s hs ↦ ?_⟩
  rw [countablyAdditivePart, toMeasure_apply _ _ hs]
  exact le_inducedOuterMeasure.2 h s

/-- The countably additive part is monotone, for the comparison on the measurable sets. -/
theorem countablyAdditivePart_mono (h : ∀ s, MeasurableSet s → m s ≤ n s) :
    m.countablyAdditivePart ≤ n.countablyAdditivePart :=
  le_countablyAdditivePart_iff.2 fun _ hs ↦ (m.countablyAdditivePart_apply_le hs).trans (h _ hs)

/-- The countably additive part depends only on the values on the measurable sets. -/
theorem countablyAdditivePart_congr (h : ∀ s, MeasurableSet s → m s = n s) :
    m.countablyAdditivePart = n.countablyAdditivePart :=
  le_antisymm (countablyAdditivePart_mono fun s hs ↦ (h s hs).le)
    (countablyAdditivePart_mono fun s hs ↦ (h s hs).ge)

/-- The countably additive part of a set function agrees with it at the measurable points. -/
@[simp]
theorem countablyAdditivePart_apply_singleton (m : AddContent ℝ≥0∞ {s : Set α | MeasurableSet s})
    {x : α} (hx : MeasurableSet {x}) : m.countablyAdditivePart {x} = m {x} := by
  refine le_antisymm (m.countablyAdditivePart_apply_le hx) ?_
  rw [m.countablyAdditivePart_apply]
  refine le_iInf₂ fun f hf ↦ le_iInf fun hxf ↦ ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 (singleton_subset_iff.1 hxf)
  exact (addContent_mono isSetRing_measurableSet.isSetSemiring hx (hf i)
    (singleton_subset_iff.2 hi)).trans (le_tsum (fun i ↦ m (f i)) i)

/-- The countably additive part of a set function that vanishes on the measurable `μ`-null sets is
absolutely continuous with respect to `μ`. -/
theorem countablyAdditivePart_absolutelyContinuous
    (h : ∀ s, MeasurableSet s → μ s = 0 → m s = 0) : m.countablyAdditivePart ≪ μ :=
  .mk fun s hs hμ ↦
    nonpos_iff_eq_zero.1 ((m.countablyAdditivePart_apply_le hs).trans_eq (h s hs hμ))

/-- The countably additive part of a set function of finite mass is a finite measure. -/
theorem isFiniteMeasure_countablyAdditivePart (hm : m univ ≠ ∞) :
    IsFiniteMeasure m.countablyAdditivePart :=
  ⟨(m.countablyAdditivePart_apply_le .univ).trans_lt hm.lt_top⟩

/-- If a measure `μ` is below the sum of `m` and of a set function `a` that is countably
superadditive at `s`, then `μ s` is at most the sum of the values at `s` of the countably additive
part of `m` and of `a`. -/
private theorem apply_le_countablyAdditivePart_apply_add {a : Set α → ℝ≥0∞}
    (h : ∀ t, MeasurableSet t → μ t ≤ m t + a t) (hs : MeasurableSet s)
    (ha : ∀ f : ℕ → Set α, (∀ i, MeasurableSet (f i)) → Pairwise (Disjoint on f) →
      (∀ i, f i ⊆ s) → ∑' i, a (f i) ≤ a s) :
    μ s ≤ m.countablyAdditivePart s + a s := by
  rw [m.countablyAdditivePart_apply]
  simp_rw [ENNReal.iInf_add]
  refine le_iInf₂ fun f hf ↦ le_iInf fun hsf ↦ ?_
  -- Cut `s` into pairwise disjoint pieces `g i ⊆ f i`.
  let g (i : ℕ) : Set α := s ∩ disjointed f i
  have hg (i : ℕ) : MeasurableSet (g i) := hs.inter (.disjointed hf i)
  have hgd : Pairwise (Disjoint on g) := fun _ _ hij ↦
    (disjoint_disjointed f hij).mono inter_subset_right inter_subset_right
  calc μ s ≤ ∑' i, μ (g i) := by
        refine (measure_mono ?_).trans (measure_iUnion_le _)
        rw [← inter_iUnion, iUnion_disjointed, inter_eq_left.2 hsf]
    _ ≤ ∑' i, (m (g i) + a (g i)) := tsum_le_tsum fun i ↦ h _ (hg i)
    _ ≤ ∑' i, m (f i) + a s := by
        rw [tsum_add]
        gcongr with i
        · exact addContent_mono isSetRing_measurableSet.isSetSemiring (hg i) (hf i)
            (inter_subset_right.trans (disjointed_subset f i))
        · exact ha g hg hgd fun _ ↦ inter_subset_left

/-- The countably additive part of the zero set function is zero. -/
@[simp]
theorem countablyAdditivePart_zero :
    (0 : AddContent ℝ≥0∞ {s : Set α | MeasurableSet s}).countablyAdditivePart = 0 :=
  Measure.measure_univ_eq_zero.1 (nonpos_iff_eq_zero.1 (countablyAdditivePart_apply_le 0 .univ))

/-- **The countably additive part is additive.** -/
@[simp]
theorem countablyAdditivePart_add (m n : AddContent ℝ≥0∞ {s : Set α | MeasurableSet s}) :
    (m + n).countablyAdditivePart = m.countablyAdditivePart + n.countablyAdditivePart := by
  refine le_antisymm (Measure.le_iff.2 fun s hs ↦ ?_) (le_countablyAdditivePart_iff.2 fun s hs ↦
    add_le_add (m.countablyAdditivePart_apply_le hs) (n.countablyAdditivePart_apply_le hs))
  -- Replace `m`, then `n`, by its countably additive part.
  have hm (t : Set α) (ht : MeasurableSet t) :
      (m + n).countablyAdditivePart t ≤ n t + m.countablyAdditivePart t := by
    rw [add_comm (n t)]
    exact apply_le_countablyAdditivePart_apply_add
      (fun u hu ↦ (m + n).countablyAdditivePart_apply_le hu) ht fun f hf hd hft ↦
        tsum_addContent_le_of_subset isSetRing_measurableSet.isSetSemiring hf hd ht hft
  rw [_root_.add_apply, add_comm (m.countablyAdditivePart s)]
  exact apply_le_countablyAdditivePart_apply_add hm hs fun f hf hd hfs ↦
    (tsum_meas_le_meas_iUnion_of_disjoint _ hf hd).trans (measure_mono (iUnion_subset hfs))

/-- The countably additive part commutes with the multiplication by a finite constant. -/
@[simp]
theorem countablyAdditivePart_smul (c : ℝ≥0) (m : AddContent ℝ≥0∞ {s : Set α | MeasurableSet s}) :
    (c • m).countablyAdditivePart = c • m.countablyAdditivePart := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  ext s -
  have hc' : (c : ℝ≥0∞) ≠ 0 := by simpa using hc
  simp only [countablyAdditivePart_apply, _root_.smul_apply, smul_apply, ENNReal.smul_def,
    smul_eq_mul, ENNReal.tsum_mul_left, ENNReal.mul_iInf_of_ne hc' ENNReal.coe_ne_top]

/-! ### Purely finitely additive set functions -/

/-- A finitely additive set function `m` on the measurable sets, with values in `[0, ∞]`, is
**purely finitely additive** if `0` is the only measure below `m` on the measurable sets. -/
def IsPurelyFinitelyAdditive (m : AddContent ℝ≥0∞ {s : Set α | MeasurableSet s}) : Prop :=
  ∀ μ : Measure α, (∀ s, MeasurableSet s → μ s ≤ m s) → μ = 0

/-- A finitely additive set function is purely finitely additive exactly when `0` is the only
measure below it on the measurable sets. -/
theorem isPurelyFinitelyAdditive_iff :
    m.IsPurelyFinitelyAdditive ↔ ∀ μ : Measure α, (∀ s, MeasurableSet s → μ s ≤ m s) → μ = 0 :=
  Iff.rfl

/-- A finitely additive set function is purely finitely additive exactly when its countably
additive part is zero. -/
theorem isPurelyFinitelyAdditive_iff_countablyAdditivePart_eq_zero :
    m.IsPurelyFinitelyAdditive ↔ m.countablyAdditivePart = 0 := by
  simp_rw [isPurelyFinitelyAdditive_iff, ← le_countablyAdditivePart_iff]
  exact ⟨fun h ↦ h _ le_rfl, fun h μ hμ ↦ Measure.nonpos_iff_eq_zero'.1 (hμ.trans_eq h)⟩

/-- The zero set function is purely finitely additive. -/
@[simp]
theorem isPurelyFinitelyAdditive_zero :
    (0 : AddContent ℝ≥0∞ {s : Set α | MeasurableSet s}).IsPurelyFinitelyAdditive := by
  simp [isPurelyFinitelyAdditive_iff_countablyAdditivePart_eq_zero]

/-- The sum of two purely finitely additive set functions is purely finitely additive. -/
theorem IsPurelyFinitelyAdditive.add (hm : m.IsPurelyFinitelyAdditive)
    (hn : n.IsPurelyFinitelyAdditive) : (m + n).IsPurelyFinitelyAdditive := by
  rw [isPurelyFinitelyAdditive_iff_countablyAdditivePart_eq_zero] at hm hn ⊢
  rw [countablyAdditivePart_add, hm, hn, add_zero]

/-- A finite multiple of a purely finitely additive set function is purely finitely additive. -/
theorem IsPurelyFinitelyAdditive.smul (hm : m.IsPurelyFinitelyAdditive) (c : ℝ≥0) :
    (c • m).IsPurelyFinitelyAdditive := by
  rw [isPurelyFinitelyAdditive_iff_countablyAdditivePart_eq_zero] at hm ⊢
  rw [countablyAdditivePart_smul, hm, smul_zero]

/-- A finitely additive set function below a purely finitely additive one on the measurable sets is
purely finitely additive. -/
theorem IsPurelyFinitelyAdditive.mono (hn : n.IsPurelyFinitelyAdditive)
    (h : ∀ s, MeasurableSet s → m s ≤ n s) : m.IsPurelyFinitelyAdditive :=
  fun μ hμ ↦ hn μ fun s hs ↦ (hμ s hs).trans (h s hs)

/-- On a countable space with measurable points, a finitely additive set function is purely finitely
additive exactly when it vanishes at the points. For instance, the `0`-`1`-valued set function of a
free ultrafilter on `ℕ` is purely finitely additive. -/
theorem isPurelyFinitelyAdditive_iff_forall_apply_singleton [Countable α]
    [MeasurableSingletonClass α] : m.IsPurelyFinitelyAdditive ↔ ∀ x, m {x} = 0 := by
  rw [isPurelyFinitelyAdditive_iff_countablyAdditivePart_eq_zero, Measure.ext_iff_singleton]
  simp

/-- **A purely finitely additive set function is singular to every finite measure**: it is carried
by sets of arbitrarily small measure. -/
theorem IsPurelyFinitelyAdditive.exists_measure_lt_apply_compl_eq_zero
    (hm : m.IsPurelyFinitelyAdditive) (μ : Measure α) [IsFiniteMeasure μ] {ε : ℝ≥0∞}
    (hε : ε ≠ 0) : ∃ E, MeasurableSet E ∧ μ E < ε ∧ m Eᶜ = 0 := by
  -- One step: finitely many terms of a cover of `univ` by sets of small total mass.
  have key {δ : ℝ≥0∞} (hδ : 0 < δ) : ∃ E, MeasurableSet E ∧ μ E < δ ∧ m Eᶜ < δ := by
    have h0 : m.countablyAdditivePart univ < δ := by
      rwa [isPurelyFinitelyAdditive_iff_countablyAdditivePart_eq_zero.1 hm]
    simp_rw [m.countablyAdditivePart_apply, iInf_lt_iff] at h0
    obtain ⟨f, hf, hfU, hfδ⟩ := h0
    have hU (n : ℕ) : MeasurableSet (⋃ i ∈ Finset.range n, f i) :=
      (Finset.range n).measurableSet_biUnion fun i _ ↦ hf i
    have hlim : Tendsto (fun n ↦ μ (⋃ i ∈ Finset.range n, f i)ᶜ) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := μ) (fun n ↦ (hU n).compl.nullMeasurableSet)
        (fun _ _ h ↦ compl_subset_compl.2 (biUnion_subset_biUnion_left (by simpa using h)))
        ⟨0, measure_ne_top μ _⟩
      have hempty : ⋂ n, (⋃ i ∈ Finset.range n, f i)ᶜ = ∅ := by
        rw [← compl_iUnion, compl_empty_iff, ← univ_subset_iff]
        exact hfU.trans (iUnion_subset fun i ↦ subset_iUnion_of_subset (i + 1)
          (subset_biUnion_of_mem (u := f) (by simp)))
      rwa [hempty, measure_empty] at h
    obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hδ).exists
    refine ⟨_, (hU n).compl, hn, ?_⟩
    rw [compl_compl]
    exact ((addContent_biUnion_le isSetRing_measurableSet fun i _ ↦ hf i).trans
      (sum_le_tsum _)).trans_lt hfδ
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_sum_of_countable' hε ℕ
  choose E hE hμE hmE using fun n ↦ key (hδ n)
  refine ⟨⋃ n, E n, .iUnion hE, ?_, ?_⟩
  · exact ((measure_iUnion_le E).trans (tsum_le_tsum fun n ↦ (hμE n).le)).trans_lt hδε
  · have hδ0 : Tendsto δ atTop (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hδε.ne_top
    refine nonpos_iff_eq_zero.1 (ge_of_tendsto' hδ0 fun n ↦ ?_)
    exact (addContent_mono isSetRing_measurableSet.isSetSemiring (MeasurableSet.iUnion hE).compl
      (hE n).compl (compl_subset_compl.2 (subset_iUnion E n))).trans (hmE n).le

/-! ### The Yosida–Hewitt decomposition -/

/-- The **purely finitely additive part** `s ↦ m s - m.countablyAdditivePart s` of a finitely
additive set function `m` of finite mass on the measurable sets. Without the finiteness of `m`,
this difference need not be additive. -/
noncomputable def purelyFinitelyAdditivePart (m : AddContent ℝ≥0∞ {s : Set α | MeasurableSet s})
    (hm : m univ ≠ ∞) : AddContent ℝ≥0∞ {s : Set α | MeasurableSet s} :=
  isSetRing_measurableSet.addContent_of_union (fun s ↦ m s - m.countablyAdditivePart s) (by simp)
    fun {s t} hs ht hst ↦ by
      have := isFiniteMeasure_countablyAdditivePart hm
      rw [addContent_union isSetRing_measurableSet hs ht hst, measure_union hst ht,
        (ENNReal.cancel_of_ne (measure_ne_top _ s)).tsub_add_tsub_comm
          (ENNReal.cancel_of_ne (measure_ne_top _ t)) (m.countablyAdditivePart_apply_le hs)
          (m.countablyAdditivePart_apply_le ht)]

/-- The purely finitely additive part is the difference of the set function and of its countably
additive part. -/
theorem purelyFinitelyAdditivePart_apply (hm : m univ ≠ ∞) (s : Set α) :
    m.purelyFinitelyAdditivePart hm s = m s - m.countablyAdditivePart s :=
  (rfl)

/-- The purely finitely additive part of a set function is below it. In particular it vanishes
where the set function does. -/
theorem purelyFinitelyAdditivePart_apply_le (hm : m univ ≠ ∞) (s : Set α) :
    m.purelyFinitelyAdditivePart hm s ≤ m s :=
  tsub_le_self

/-- **The Yosida–Hewitt decomposition**: a finitely additive set function of finite mass is, on the
measurable sets, the sum of its countably additive part, which is a measure, and of its purely
finitely additive part. -/
@[simp]
theorem countablyAdditivePart_add_purelyFinitelyAdditivePart_apply (hm : m univ ≠ ∞)
    (hs : MeasurableSet s) :
    m.countablyAdditivePart s + m.purelyFinitelyAdditivePart hm s = m s :=
  add_tsub_cancel_of_le (m.countablyAdditivePart_apply_le hs)

/-- The purely finitely additive part of a set function is purely finitely additive. -/
theorem isPurelyFinitelyAdditive_purelyFinitelyAdditivePart (hm : m univ ≠ ∞) :
    (m.purelyFinitelyAdditivePart hm).IsPurelyFinitelyAdditive := by
  have := isFiniteMeasure_countablyAdditivePart hm
  intro μ hμ
  -- The sum of `μ` and of the countably additive part is again below `m`.
  have hle : m.countablyAdditivePart + μ ≤ m.countablyAdditivePart + 0 := by
    rw [add_zero, le_countablyAdditivePart_iff]
    intro s hs
    rw [_root_.add_apply, ← countablyAdditivePart_add_purelyFinitelyAdditivePart_apply hm hs]
    gcongr
    exact hμ s hs
  exact Measure.nonpos_iff_eq_zero'.1 (Measure.le_of_add_le_add_left hle)

/-- **Uniqueness of the Yosida–Hewitt decomposition**, countably additive part: if `m` is, on the
measurable sets, the sum of a measure `μ` and of a purely finitely additive set function, then `μ`
is the countably additive part of `m`. The mass of `m` may be infinite. -/
theorem countablyAdditivePart_eq_of_forall_apply_eq_add (hp : p.IsPurelyFinitelyAdditive)
    (h : ∀ s, MeasurableSet s → m s = μ s + p s) : m.countablyAdditivePart = μ := by
  refine le_antisymm (Measure.le_iff.2 fun s hs ↦ ?_)
    (le_countablyAdditivePart_iff.2 fun s hs ↦ (h s hs).symm ▸ le_self_add)
  have := apply_le_countablyAdditivePart_apply_add (m := p) (a := μ) (fun t ht ↦
    (m.countablyAdditivePart_apply_le ht).trans_eq ((h t ht).trans (add_comm _ _))) hs
    fun f hf hd hfs ↦
      (tsum_meas_le_meas_iUnion_of_disjoint _ hf hd).trans (measure_mono (iUnion_subset hfs))
  rwa [isPurelyFinitelyAdditive_iff_countablyAdditivePart_eq_zero.1 hp, _root_.zero_apply,
    zero_add] at this

/-- **Uniqueness of the Yosida–Hewitt decomposition**, purely finitely additive part: if `m` has
finite mass and is, on the measurable sets, the sum of a measure and of a purely finitely additive
set function `p`, then `p` agrees with the purely finitely additive part of `m` on the measurable
sets. -/
theorem purelyFinitelyAdditivePart_apply_eq_of_forall_apply_eq_add (hm : m univ ≠ ∞)
    (hp : p.IsPurelyFinitelyAdditive) (h : ∀ s, MeasurableSet s → m s = μ s + p s)
    (hs : MeasurableSet s) : m.purelyFinitelyAdditivePart hm s = p s := by
  have := isFiniteMeasure_countablyAdditivePart hm
  have hμ := countablyAdditivePart_eq_of_forall_apply_eq_add hp h
  rw [purelyFinitelyAdditivePart_apply, h s hs, ← hμ,
    ENNReal.add_sub_cancel_left (measure_ne_top _ s)]

/-- A set function that agrees with a measure on the measurable sets has this measure as its
countably additive part. -/
theorem countablyAdditivePart_eq_of_forall_apply_eq (h : ∀ s, MeasurableSet s → m s = μ s) :
    m.countablyAdditivePart = μ :=
  countablyAdditivePart_eq_of_forall_apply_eq_add isPurelyFinitelyAdditive_zero
    fun s hs ↦ by simp [h s hs]

/-- A finitely additive set function agrees with its countably additive part on the measurable sets
exactly when it is countably additive on them. -/
theorem forall_countablyAdditivePart_apply_eq_iff :
    (∀ s, MeasurableSet s → m.countablyAdditivePart s = m s) ↔
      ∀ f : ℕ → Set α, (∀ i, MeasurableSet (f i)) → Pairwise (Disjoint on f) →
        m (⋃ i, f i) = ∑' i, m (f i) := by
  refine ⟨fun h f hf hd ↦ ?_, fun h s hs ↦ ?_⟩
  · simp_rw [← h _ (hf _), ← h _ (.iUnion hf)]
    exact measure_iUnion hd hf
  · have hμ {t : Set α} (ht : MeasurableSet t) :
        Measure.ofMeasurable (fun t _ ↦ m t) addContent_empty h t = m t :=
      Measure.ofMeasurable_apply t ht
    rw [countablyAdditivePart_eq_of_forall_apply_eq fun t ht ↦ (hμ ht).symm, hμ hs]

end MeasureTheory.AddContent
