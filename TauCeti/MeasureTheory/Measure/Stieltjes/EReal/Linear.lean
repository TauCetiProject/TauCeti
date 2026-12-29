/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Stieltjes.EReal.Basic
import TauCeti.Data.EReal.Sub
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Regions of infinite value and linearity of extended-real Stieltjes measures

Let `F : ℝ → EReal` be monotone and right-continuous, with measure `F.measure`. The measure charges
neither the set where `F` is `⊥` nor the set of points which have a point below them where `F` is
`⊤`. The remaining set is a countable union of intervals `(p, q]` of finite mass and of at most two
points of infinite mass, one at each end. It follows that `F.measure` is s-finite, although it need
not be σ-finite.

The measure is homogeneous in `F` for nonnegative real factors. It is additive in the following
sense: `(F + G).measure` is the restriction of `F.measure + G.measure` to the region that
`(F + G).measure` can charge. The restriction is needed: if `F = ⊤`, then `F + G = ⊤` has measure
`0`, but `G.measure` is arbitrary.

## Main results

* `TauCeti.ERealStieltjes.measure_setOf_eq_bot`,
  `TauCeti.ERealStieltjes.measure_setOf_exists_lt_eq_top`: the set `{x | F x = ⊥}` and the set
  `{x | ∃ y < x, F y = ⊤}` are null. The second one does not contain the first point where `F` is
  `⊤`, if there is one, and this point can have infinite mass.
* The measure of an extended-real Stieltjes function is s-finite (an instance).
* `TauCeti.ERealStieltjes.measure_smul`: `(c • F).measure = c • F.measure`.
* `TauCeti.ERealStieltjes.measure_add`: `(F + G).measure` is the restriction of
  `F.measure + G.measure` to the region described above.
* `TauCeti.ERealStieltjes.measure_add_Ioc`: on an interval `(a, b]` such that `F + G` is finite at
  `a` and `b`, the measure is additive without restriction.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Rémy Degenne: file
`Statlib/ForMathlib/MeasureTheory/Measure/ERealStieltjes.lean` by Rémy Degenne, declarations
`measure_setOf_eq_bot`, `measure_setOf_exists_lt_eq_top`, `measure_smul`, `measure_add` and the
`SFinite` instance; that file is adapted from testing-lower-bounds
(https://github.com/RemyDegenne/testing-lower-bounds) of Rémy Degenne and Lorenzo Luccioli. The
statements are those of Statlib. The s-finiteness and the measure of a sum are deduced here from
one decomposition of the region which the measure can charge.
-/

public section

open Set Filter Function MeasureTheory
open scoped Topology ENNReal NNReal

namespace TauCeti

namespace ERealStieltjes

variable (F G : ERealStieltjes)

/-! ### Regions of infinite value -/

/-- The measure of `F` does not charge the region where `F` is `⊥`. -/
@[simp]
theorem measure_setOf_eq_bot : F.measure {x | F x = ⊥} = 0 := by
  have h_Iic {y : ℝ} (hy : F y = ⊥) : F.measure (Iic y) = 0 := by
    have h_lim : Tendsto F atBot (𝓝 ⊥) := tendsto_const_nhds.congr' <|
      (eventually_le_atBot y).mono fun z hz ↦ (le_bot_iff.1 (hy ▸ F.mono hz)).symm
    simp [F.measure_Iic h_lim, hy]
  refine measure_null_of_locally_null _ fun x hx ↦ ?_
  by_cases h : ∃ y, x < y ∧ F y = ⊥
  · obtain ⟨y, hxy, hy⟩ := h
    exact ⟨Iic y, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hxy), h_Iic hy⟩
  · -- `x` is the largest point of the region
    refine ⟨Iic x, mem_of_superset self_mem_nhdsWithin fun y hy ↦ ?_, h_Iic hx⟩
    exact not_lt.1 fun hxy ↦ h ⟨y, hxy, hy⟩

/-- The measure of `F` does not charge the points which have a point below them where `F` is `⊤`. -/
@[simp]
theorem measure_setOf_exists_lt_eq_top : F.measure {x | ∃ y < x, F y = ⊤} = 0 := by
  refine measure_null_of_locally_null _ fun x ⟨y, hyx, hy⟩ ↦
    ⟨Ioi y, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hyx), ?_⟩
  have h_lim : Tendsto F atTop (𝓝 ⊤) := tendsto_const_nhds.congr' <|
    (eventually_ge_atTop y).mono fun z hz ↦ (top_le_iff.1 (hy ▸ F.mono hz)).symm
  simp [F.measure_Ioi h_lim, hy]

/-- The measure of `F` is concentrated on the points where `F` is not `⊥` and before which `F` is
not `⊤`. -/
theorem restrict_measure_eq_self :
    F.measure.restrict {x | F x ≠ ⊥ ∧ ∀ y < x, F y ≠ ⊤} = F.measure := by
  refine Measure.restrict_eq_self_of_ae_mem <| ae_iff.2 <| measure_mono_null (fun x hx ↦ ?_) <|
    measure_union_null F.measure_setOf_eq_bot F.measure_setOf_exists_lt_eq_top
  simpa [or_iff_not_imp_left] using hx

/-- The region which the measure of `F` can charge is the union of countably many intervals of
finite mass and of the points of infinite mass. -/
private theorem setOf_ne_bot_and_ne_top_eq :
    {x | F x ≠ ⊥ ∧ ∀ y < x, F y ≠ ⊤} =
      (⋃ p ∈ {p : ℚ × ℚ | F p.1 ≠ ⊥ ∧ F p.2 ≠ ⊤}, Ioc (p.1 : ℝ) p.2) ∪
        ⋃ x ∈ {x | F.measure {x} = ∞}, {x} := by
  simp only [measure_singleton_eq_top_iff]
  ext x
  simp only [mem_union, mem_iUnion, mem_ofPred_eq, mem_singleton_iff, exists_prop, exists_eq_right']
  refine ⟨fun ⟨hx_bot, hx_top⟩ ↦ ?_, ?_⟩
  · refine or_iff_not_imp_right.2 fun hx ↦ ?_
    push Not at hx
    obtain ⟨y, hyx, hy⟩ := hx
    have hy_bot : F y ≠ ⊥ := fun h ↦ hy (by rw [h, EReal.sub_bot hx_bot])
    have hx_lt : F x < ⊤ := Ne.lt_top fun h ↦ hy (by rw [h, EReal.top_sub (hx_top y hyx)])
    obtain ⟨z, hz, hxz⟩ : ∃ z, F z < ⊤ ∧ x < z :=
      ((((F.right_continuous x).mono Ioi_subset_Ici_self).eventually
        (eventually_lt_nhds hx_lt)).and self_mem_nhdsWithin).exists
    obtain ⟨p, hyp, hpx⟩ := exists_rat_btwn hyx
    obtain ⟨q, hxq, hqz⟩ := exists_rat_btwn hxz
    exact ⟨(p, q), ⟨ne_bot_of_le_ne_bot hy_bot (F.mono hyp.le),
      ne_top_of_le_ne_top hz.ne (F.mono hqz.le)⟩, hpx, hxq.le⟩
  · rintro (⟨p, ⟨hp, hq⟩, hpx, hxq⟩ | hx)
    · exact ⟨ne_bot_of_le_ne_bot hp (F.mono hpx.le),
        fun y hy ↦ ne_top_of_le_ne_top hq (F.mono (hy.le.trans hxq))⟩
    · obtain ⟨y, hy⟩ := exists_lt x
      exact ⟨fun h ↦ by simpa [h] using hx y hy, fun y hy h ↦ by simpa [h] using hx y hy⟩

/-- The points of infinite mass are countably many. In fact there are at most two: a first point
where `F` is not `⊥` and a first point where `F` is `⊤`. -/
private theorem countable_setOf_measure_singleton_eq_top :
    {x | F.measure {x} = ∞}.Countable := by
  simp only [measure_singleton_eq_top_iff]
  have h {x y : ℝ} (hy : ∀ z < y, F y - F z = ⊤) (hxy : x < y) : F x ≠ ⊤ := fun hx ↦ by
    simpa [hx] using hy x hxy
  have h' {x y : ℝ} (hx : ∀ z < x, F x - F z = ⊤) (hy : ∀ z < y, F y - F z = ⊤) (hxy : x < y) :
      F y = ⊤ := by
    obtain ⟨z, hz⟩ := exists_lt x
    have hx_bot : F x ≠ ⊥ := fun h ↦ by simpa [h] using hx z hz
    by_contra hy_top
    exact EReal.add_ne_top hy_top (by simpa using hx_bot) (sub_eq_add_neg (F y) _ ▸ hy x hxy)
  have h_union : {x | ∀ z < x, F x - F z = ⊤} ⊆
      {x | (∀ z < x, F x - F z = ⊤) ∧ F x = ⊤} ∪ {x | (∀ z < x, F x - F z = ⊤) ∧ F x ≠ ⊤} :=
    fun x hx ↦ (em (F x = ⊤)).imp (⟨hx, ·⟩) (⟨hx, ·⟩)
  refine (Set.Countable.union (Subsingleton.countable ?_) (Subsingleton.countable ?_)).mono h_union
  · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    exact le_antisymm (not_lt.1 fun hyx ↦ h hx hyx hy') (not_lt.1 fun hxy ↦ h hy hxy hx')
  · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    exact le_antisymm (not_lt.1 fun hyx ↦ hx' (h' hy hx hyx))
      (not_lt.1 fun hxy ↦ hy' (h' hx hy hxy))

/-- The mass of an interval at the ends of which `F` is finite is finite. -/
theorem measure_Ioc_lt_top {a b : ℝ} (ha : F a ≠ ⊥) (hb : F b ≠ ⊤) :
    F.measure (Ioc a b) < ∞ := by
  rw [measure_Ioc, lt_top_iff_ne_top, ne_eq, EReal.toENNReal_eq_top_iff, sub_eq_add_neg]
  exact EReal.add_ne_top hb (by simpa using ha)

/-- The measure of an extended-real Stieltjes function is s-finite. -/
instance : SFinite F.measure := by
  have h1 : SFinite (F.measure.restrict
      (⋃ p ∈ {p : ℚ × ℚ | F p.1 ≠ ⊥ ∧ F p.2 ≠ ⊤}, Ioc (p.1 : ℝ) p.2)) := by
    have (p : {p : ℚ × ℚ | F p.1 ≠ ⊥ ∧ F p.2 ≠ ⊤}) :
        IsFiniteMeasure (F.measure.restrict (Ioc (p.val.1 : ℝ) p.val.2)) :=
      isFiniteMeasure_restrict.2 (F.measure_Ioc_lt_top p.property.1 p.property.2).ne
    exact sfinite_of_absolutelyContinuous
      (Measure.restrict_biUnion_le (to_countable _)).absolutelyContinuous
  have h2 : SFinite (F.measure.restrict (⋃ x ∈ {x | F.measure {x} = ∞}, {x})) := by
    have := F.countable_setOf_measure_singleton_eq_top.to_subtype
    have (x : {x | F.measure {x} = ∞}) : SFinite (F.measure.restrict {x.val}) := by
      rw [Measure.restrict_singleton]
      infer_instance
    exact sfinite_of_absolutelyContinuous
      (Measure.restrict_biUnion_le ‹_›).absolutelyContinuous
  rw [← F.restrict_measure_eq_self, setOf_ne_bot_and_ne_top_eq]
  exact sfinite_of_absolutelyContinuous (Measure.restrict_union_le _ _).absolutelyContinuous

/-! ### Linearity -/

/-- The measure of the zero function is zero. -/
@[simp]
theorem measure_zero : (0 : ERealStieltjes).measure = 0 := by
  have h (l : Filter ℝ) : Tendsto (0 : ERealStieltjes) l (𝓝 0) :=
    tendsto_const_nhds.congr fun x ↦ (ERealStieltjes.zero_apply x).symm
  rw [← Measure.measure_univ_eq_zero, measure_univ _ (h _) (h _)]
  simp

/-- The measure is homogeneous for nonnegative real factors. -/
@[simp]
theorem measure_smul (c : ℝ≥0) : (c • F).measure = c • F.measure := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have h_length : (c • F).length = (c : ℝ≥0∞) • F.length := by
    ext s
    simp only [Pi.smul_apply, smul_eq_mul, length_def, ERealStieltjes.smul_apply,
      EReal.toENNReal_coe_mul_sub_coe_mul,
      ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.2 hc) ENNReal.coe_ne_top]
  have h_outer : (c • F).outer = (c : ℝ≥0∞) • F.outer := by
    rw [outer_def, outer_def, OuterMeasure.smul_ofFunction ENNReal.coe_ne_top]
    congr 1
  ext s hs
  rw [smul_apply, measure_eq_outer _ hs, measure_eq_outer _ hs, h_outer, smul_apply,
    ENNReal.smul_def]

/-- The increments of a sum are at most the sums of the increments. -/
private theorem toENNReal_add_sub_add_le (a b : ℝ) :
    ((F + G) b - (F + G) a).toENNReal ≤ (F b - F a).toENNReal + (G b - G a).toENNReal := by
  by_cases ha : (F + G) a = ⊤
  · simp [ha]
  obtain ⟨hFa, hGa⟩ := not_or.1 (mt add_apply_eq_top_iff.2 ha)
  by_cases hb : (F + G) b = ⊤
  · rcases add_apply_eq_top_iff.1 hb with h | h
    · simp [h, EReal.top_sub hFa]
    · simp [h, EReal.top_sub hGa]
  obtain ⟨hFb, hGb⟩ := not_or.1 (mt add_apply_eq_top_iff.2 hb)
  rw [add_apply_eq_add (.inl hFa) (.inr hGa), add_apply_eq_add (.inl hFb) (.inr hGb),
    EReal.add_sub_add_comm (.inr hGa) (.inl hFa)]
  exact EReal.toENNReal_add_le

/-- A point of infinite mass for `F + G` has infinite mass for `F` or `G`. -/
private theorem measure_add_singleton_le (x : ℝ) :
    (F + G).measure {x} ≤ F.measure {x} + G.measure {x} := by
  simp only [measure_singleton_eq_iInf]
  refine ENNReal.le_iInf_add_iInf fun y z ↦ ?_
  refine (iInf_le_of_le (y ⊔ z) (F.toENNReal_add_sub_add_le G _ x)).trans ?_
  gcongr
  · exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl (F.mono le_sup_left))
  · exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl (G.mono le_sup_right))

/-- On an interval `(a, b]` the measure is additive, without the restriction of `measure_add`, if
`F + G` is not `⊥` at `a` and not `⊤` at `b`. For the right derivatives of two divergence functions,
this applies to the intervals with end points in the interior of the common effective domain. -/
theorem measure_add_Ioc {a b : ℝ} (ha : (F + G) a ≠ ⊥) (hb : (F + G) b ≠ ⊤) :
    (F + G).measure (Ioc a b) = F.measure (Ioc a b) + G.measure (Ioc a b) := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioc_eq_empty_of_le hba]
  -- the values of `F` and `G` at `a` are finite, and those at `b` are not `⊤`
  have hFab := F.mono hab.le
  have hGab := G.mono hab.le
  obtain ⟨hFb, hGb⟩ := not_or.1 (mt add_apply_eq_top_iff.2 hb)
  have hFa := ne_top_of_le_ne_top hFb hFab
  have hGa := ne_top_of_le_ne_top hGb hGab
  rw [ne_eq, add_apply_eq_bot_iff] at ha
  simp only [hFa, hGa, ne_eq, not_false_eq_true, and_true, true_and, not_or] at ha
  rw [measure_Ioc, measure_Ioc, measure_Ioc, add_apply_eq_add (.inl hFa) (.inr hGa),
    add_apply_eq_add (.inl hFb) (.inr hGb), EReal.add_sub_add_comm (.inr hGa) (.inl hFa),
    EReal.toENNReal_add ((EReal.sub_nonneg (.inr hFa) (.inr ha.1)).2 hFab)
      ((EReal.sub_nonneg (.inr hGa) (.inr ha.2)).2 hGab)]

/-- The measure of a sum is the restriction of the sum of the measures to the region where `F + G`
is not `⊥` and before which it is not `⊤`. By `restrict_measure_eq_self`, this is the region that
the measure of `F + G` can charge. -/
theorem measure_add :
    (F + G).measure =
      (F.measure + G.measure).restrict {x | (F + G) x ≠ ⊥ ∧ ∀ y < x, (F + G) y ≠ ⊤} := by
  conv_lhs => rw [← restrict_measure_eq_self]
  rw [setOf_ne_bot_and_ne_top_eq, Measure.restrict_union_congr,
    Measure.restrict_biUnion_congr (to_countable _),
    Measure.restrict_biUnion_congr (F + G).countable_setOf_measure_singleton_eq_top]
  refine ⟨fun p ⟨hp, hq⟩ ↦ ?_, fun x hx ↦ ?_⟩
  · have : IsFiniteMeasure ((F + G).measure.restrict (Ioc (p.1 : ℝ) p.2)) :=
      isFiniteMeasure_restrict.2 ((F + G).measure_Ioc_lt_top hp hq).ne
    refine Measure.ext_of_Ioc _ _ fun a b _ ↦ ?_
    rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
      Ioc_inter_Ioc, add_apply]
    exact F.measure_add_Ioc G (ne_bot_of_le_ne_bot hp ((F + G).mono le_sup_right))
      (ne_top_of_le_ne_top hq ((F + G).mono inf_le_right))
  · have h : F.measure {x} + G.measure {x} = ∞ :=
      top_le_iff.1 (hx.symm.trans_le (F.measure_add_singleton_le G x))
    rw [Measure.restrict_singleton, Measure.restrict_singleton, hx, add_apply, h]

end ERealStieltjes

end TauCeti
