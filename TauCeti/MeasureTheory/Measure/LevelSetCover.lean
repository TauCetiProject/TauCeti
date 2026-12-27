/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Open covers by neighbourhoods of level sets

Let `μ` be an outer regular measure which is finite on compact sets, `g ≥ 0` a continuous function
and `K` a compact set. Then `K` is covered by finitely many open sets `V j`, on which `g` is at most
a constant `c j`, such that `∑ μ(V j) c j` is at most the integral of `g` over `K` up to an
arbitrarily small error. The sets `V j` are neighbourhoods of the level sets
`{x ∈ K | ⌊g x / ε⌋ = j}`.

This is the level-set argument in the proof of the Riesz representation theorem. A quantity which is
at most `∑ μ(V j) c j` for every such cover is at most the integral of `g` over `K`
(`MeasureTheory.Measure.le_setLIntegral_of_forall_isOpen_cover`); the domination of a current by its
mass measure is proved in this way, on an open set of a normed space
(`Distribution.enorm_apply_le_lintegral_massMeasure`) and on a manifold
(`TauCeti.Current.eNorm_apply_le_lintegral_massMeasure`).

## Main results

* `MeasureTheory.Measure.sum_measure_floor_eq_mul_le`: the estimate for the level sets.
* `MeasureTheory.Measure.exists_isOpen_cover_sum_measure_mul_le`: the open cover.
* `MeasureTheory.Measure.le_setLIntegral_of_forall_isOpen_cover`: a quantity bounded by
  `∑ μ(V j) c j` for every such cover is bounded by the integral.

## References

* W. Rudin, *Real and Complex Analysis*, third edition, Theorem 2.14.
-/

public section

open Set
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

/-- For `g ≥ 0` measurable, `ε > 0` and a measurable set `K`, the sum over `j < N` of
`(j + 2) ε` times the measure of the level set `{x ∈ K | ⌊g x / ε⌋ = j}` is at most the integral of
`g + 2 ε` over `K`. -/
theorem sum_measure_floor_eq_mul_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {g : X → ℝ≥0} (hg : Measurable g) {K : Set X} (hK : MeasurableSet K) {ε : ℝ≥0} (hε : 0 < ε)
    (N : ℕ) : ∑ j : Fin N, μ (K ∩ {x | ⌊g x / ε⌋₊ = j}) * ((j + 2) * ε : ℝ≥0) ≤
      ∫⁻ x in K, g x ∂μ + ε * (2 * μ K) := by
  let L (j : Fin N) : Set X := K ∩ {x | ⌊g x / ε⌋₊ = j}
  have hLm (j : Fin N) : MeasurableSet (L j) :=
    hK.inter (Nat.measurable_floor.comp (hg.div_const ε) (measurableSet_singleton _))
  have hdisj : Pairwise (Function.onFun Disjoint L) := fun i j hij ↦
    disjoint_left.2 fun x hi hj ↦ hij (Fin.ext (hi.2.symm.trans hj.2))
  -- On the level set `L j` the constant exceeds `g` by at most `2 ε`.
  have hlevel (j : Fin N) :
      μ (L j) * ((j + 2) * ε : ℝ≥0) ≤ ∫⁻ x in L j, (g x + 2 * ε : ℝ≥0) ∂μ := by
    rw [mul_comm, ← setLIntegral_const]
    refine setLIntegral_mono' (hLm j) fun x hx ↦ ENNReal.coe_le_coe.2 ?_
    have : (j : ℝ≥0) * ε ≤ g x := by
      rw [← hx.2]
      exact (le_div_iff₀ hε).1 (Nat.floor_le zero_le)
    rw [add_mul]
    gcongr
  calc ∑ j, μ (L j) * ((j + 2) * ε : ℝ≥0) ≤ ∑ j, ∫⁻ x in L j, (g x + 2 * ε : ℝ≥0) ∂μ :=
        Finset.sum_le_sum fun j _ ↦ hlevel j
    _ = ∫⁻ x in ⋃ j, L j, (g x + 2 * ε : ℝ≥0) ∂μ := by
        rw [lintegral_iUnion hLm hdisj, tsum_fintype]
    _ ≤ ∫⁻ x in K, (g x + 2 * ε : ℝ≥0) ∂μ :=
        lintegral_mono_set (iUnion_subset fun j ↦ inter_subset_left)
    _ = ∫⁻ x in K, g x ∂μ + ε * (2 * μ K) := by
        simp only [ENNReal.coe_add]
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
        push_cast
        ring

/-- A compact set `K` is covered by finitely many open sets on which a continuous function
`g ≥ 0` has upper bounds `c j`, in such a way that `∑ c j μ(V j)` is at most the integral of `g`
over `K` up to a small error. -/
theorem exists_isOpen_cover_sum_measure_mul_le {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [μ.OuterRegular]
    [IsFiniteMeasureOnCompacts μ] {g : X → ℝ≥0} (hg : Continuous g) {K : Set X} (hK : IsCompact K)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ (N : ℕ) (V : Fin N → Set X) (c : Fin N → ℝ≥0), (∀ j, IsOpen (V j)) ∧ K ⊆ ⋃ j, V j ∧
      (∀ j, ∀ x ∈ V j, g x ≤ c j) ∧ ∑ j, μ (V j) * c j ≤ ∫⁻ x in K, g x ∂μ + η := by
  have hKμ : μ K ≠ ⊤ := hK.measure_lt_top.ne
  -- The mesh `ε` of the levels.
  obtain ⟨ε, hε, hεη⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 2 * μ K) (b := η / 2)
    (by finiteness) (ENNReal.half_pos hη.ne').ne'
  obtain ⟨B, hB⟩ := hK.bddAbove_image hg.continuousOn
  let N := ⌊B / ε⌋₊ + 1
  let c (j : Fin N) : ℝ≥0 := (j + 2) * ε
  let L (j : Fin N) : Set X := K ∩ {x | ⌊g x / ε⌋₊ = j}
  -- Open neighbourhoods of the level sets, of almost the same measure.
  obtain ⟨δ, hδ, hδη⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := ∑ j, (c j : ℝ≥0∞))
    (ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.coe_ne_top) (ENNReal.half_pos hη.ne').ne'
  have hG (j : Fin N) : ∃ G ⊇ L j, IsOpen G ∧ μ G < μ (L j) + δ :=
    (L j).exists_isOpen_lt_of_lt _ <| ENNReal.lt_add_right
      (ne_top_of_le_ne_top hKμ (measure_mono inter_subset_left)) (by simpa using hδ.ne')
  choose G hLG hGo hGμ using hG
  refine ⟨N, fun j ↦ G j ∩ {x | g x < c j}, c,
    fun j ↦ (hGo j).inter (isOpen_lt hg continuous_const), fun x hx ↦ ?_,
    fun j x hx ↦ hx.2.le, ?_⟩
  · have hj : ⌊g x / ε⌋₊ < N := Nat.lt_succ_of_le <|
      Nat.floor_mono (div_le_div_of_nonneg_right (hB (mem_image_of_mem _ hx)) hε.le)
    refine mem_iUnion.2 ⟨⟨_, hj⟩, hLG _ ⟨hx, rfl⟩,
      ((div_lt_iff₀ hε).1 (Nat.lt_floor_add_one (g x / ε))).trans_le ?_⟩
    dsimp only [c]
    gcongr
    norm_num
  calc ∑ j, μ (G j ∩ {x | g x < c j}) * c j ≤ ∑ j, (μ (L j) + δ) * c j := by
        gcongr with j
        exact (measure_mono inter_subset_left).trans (hGμ j).le
    _ = ∑ j, μ (L j) * c j + δ * ∑ j, (c j : ℝ≥0∞) := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∫⁻ x in K, g x ∂μ + η / 2 + η / 2 := by
        gcongr
        exact (sum_measure_floor_eq_mul_le μ hg.measurable hK.measurableSet hε N).trans
          (by gcongr)
    _ = ∫⁻ x in K, g x ∂μ + η := by rw [add_assoc, ENNReal.add_halves]

/-- Let `g ≥ 0` be continuous and `K` compact. If `a ≤ ∑ μ(V j) c j` for every finite cover of `K`
by open sets `V j` on which `g` is at most `c j`, then `a` is at most the integral of `g` over
`K`. -/
theorem le_setLIntegral_of_forall_isOpen_cover {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [μ.OuterRegular]
    [IsFiniteMeasureOnCompacts μ] {g : X → ℝ≥0} (hg : Continuous g) {K : Set X} (hK : IsCompact K)
    {a : ℝ≥0∞} (h : ∀ (N : ℕ) (V : Fin N → Set X) (c : Fin N → ℝ≥0), (∀ j, IsOpen (V j)) →
      K ⊆ ⋃ j, V j → (∀ j, ∀ x ∈ V j, g x ≤ c j) → a ≤ ∑ j, μ (V j) * c j) :
    a ≤ ∫⁻ x in K, g x ∂μ := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  obtain ⟨N, V, c, hV, hKV, hc, hsum⟩ :=
    μ.exists_isOpen_cover_sum_measure_mul_le hg hK (ENNReal.coe_pos.2 hη)
  exact (h N V c hV hKV hc).trans hsum

end MeasureTheory.Measure
