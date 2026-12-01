/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# `Lʳ` seminorms of the pieces of a function

Let `J₁, …, J_N` be pairwise disjoint measurable sets and `1 ≤ r ≤ ∞`. The restrictions `1_{Jᵢ} g`
of a function `g` have `Lʳ` seminorms whose `ℓʳ` sum is at most `‖g‖_r`, so by Hölder's inequality
in `ℝᴺ` their plain sum satisfies

`∑ᵢ ‖1_{Jᵢ} g‖_r ≤ N^{1 - 1/r} ‖g‖_r`

(`TauCeti.sum_eLpNorm_indicator_le`). For `r = 1` this is additivity of the integral over disjoint
sets, and for `r = ∞` it is the bound of each piece by `‖g‖_∞`. Such sums arise when a function is
cut into many pieces of comparable size, as in the dyadic decompositions behind the Christ–Kiselev
lemma.

For `0 < p < ∞` the `p`-th powers of the `Lᵖ` seminorms of two functions whose supports are
disjoint up to a null set add up to that of their sum (`MeasureTheory.AEDisjoint.eLpNorm_add_rpow`).

A function `f` in `Lᵖ(t ∩ s)` extends by zero off a measurable set `s` to a function in `Lᵖ(t)`
(`TauCeti.memLp_indicator_of_memLp_restrict_inter`). A function vanishing off `s` has the same
`Lᵖ` seminorm as its indicator of `s` (`TauCeti.eLpNorm_eq_eLpNorm_indicator_of_forall_notMem`).

Conversely, a bound `M` on the `Lᵖ` seminorms of the restrictions `1_{A k} f` to an exhausting
sequence of measurable sets bounds `‖f‖_p` (`TauCeti.eLpNorm_le_of_forall_eLpNorm_indicator_le`).
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace TauCeti

/-- **Hölder's inequality for disjoint pieces.** For `1 ≤ r`, the `Lʳ` seminorms of the restrictions
of `g` to the members of a finite family of `N` pairwise disjoint measurable sets add up to at most
`N^{1 - 1/r} ‖g‖_r`. -/
theorem sum_eLpNorm_indicator_le {α ι F : Type*} [MeasurableSpace α] [TopologicalSpace F]
    [ESeminormedAddMonoid F]
    {μ : Measure α} {r : ℝ≥0∞} (hr : 1 ≤ r) (s : Finset ι) {J : ι → Set α}
    (hJ : ∀ i ∈ s, MeasurableSet (J i)) (hd : (s : Set ι).PairwiseDisjoint J) (g : α → F) :
    ∑ i ∈ s, eLpNorm ((J i).indicator g) r μ ≤
      (s.card : ℝ≥0∞) ^ (1 - r.toReal⁻¹) * eLpNorm g r μ := by
  rcases eq_or_ne r ∞ with rfl | hr_top
  · simp only [ENNReal.toReal_top, inv_zero, sub_zero, ENNReal.rpow_one]
    calc ∑ i ∈ s, eLpNorm ((J i).indicator g) ∞ μ ≤ ∑ _i ∈ s, eLpNorm g ∞ μ :=
          Finset.sum_le_sum fun i hi => eLpNorm_indicator_le g (hJ i hi).nullMeasurableSet
      _ = _ := by simp
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  by_cases hg : eLpNorm g r μ = ∞
  · rw [hg, ENNReal.mul_top (by simp [hs.ne_empty])]
    exact le_top
  have hgm := aestronglyMeasurable_of_eLpNorm_ne_top hg
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  set r₀ := r.toReal
  have hr₀ : 1 ≤ r₀ := by
    simpa using ENNReal.toReal_mono hr_top hr
  have hr₀0 : 0 < r₀ := zero_lt_one.trans_le hr₀
  have hnorm (K : Set α) (hK : MeasurableSet K) :
      eLpNorm (K.indicator g) r μ = (∫⁻ x in K, ‖g x‖ₑ ^ r₀ ∂μ) ^ (1 / r₀) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hK.nullMeasurableSet,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top hgm.restrict]
  have hg_eq : eLpNorm g r μ = (∫⁻ x, ‖g x‖ₑ ^ r₀ ∂μ) ^ (1 / r₀) :=
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top hgm
  rw [Finset.sum_congr rfl fun i hi => hnorm _ (hJ i hi), hg_eq]
  set x : ι → ℝ≥0∞ := fun i => (∫⁻ y in J i, ‖g y‖ₑ ^ r₀ ∂μ) ^ (1 / r₀)
  -- The `r₀`-th power of the sum is controlled by the sum of the `r₀`-th powers.
  have hpow : (∑ i ∈ s, x i) ^ r₀ ≤ (s.card : ℝ≥0∞) ^ (r₀ - 1) * ∫⁻ y, ‖g y‖ₑ ^ r₀ ∂μ := by
    refine (ENNReal.rpow_sum_le_const_mul_sum_rpow s x hr₀).trans ?_
    gcongr
    calc ∑ i ∈ s, x i ^ r₀ = ∑ i ∈ s, ∫⁻ y in J i, ‖g y‖ₑ ^ r₀ ∂μ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hr₀0.ne', ENNReal.rpow_one]
      _ = ∫⁻ y in ⋃ i ∈ s, J i, ‖g y‖ₑ ^ r₀ ∂μ :=
          (lintegral_biUnion_finset hd hJ _).symm
      _ ≤ _ := setLIntegral_le_lintegral _ _
  calc ∑ i ∈ s, x i = ((∑ i ∈ s, x i) ^ r₀) ^ (1 / r₀) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hr₀0.ne', ENNReal.rpow_one]
    _ ≤ ((s.card : ℝ≥0∞) ^ (r₀ - 1) * ∫⁻ y, ‖g y‖ₑ ^ r₀ ∂μ) ^ (1 / r₀) := by gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
        congr 2
        field_simp

/-- **Almost disjoint supports.** For `0 < p < ∞`, the `p`-th powers of `Lᵖ` seminorms add over
two functions whose supports intersect in a null set. -/
theorem _root_.MeasureTheory.AEDisjoint.eLpNorm_add_rpow {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace E] [ESeminormedAddMonoid E] [ContinuousAdd E] {μ : Measure α} {p : ℝ≥0∞}
    {f g : α → E} (hfg : AEDisjoint μ (Function.support f) (Function.support g)) (hp0 : p ≠ 0)
    (hp : p ≠ ∞) (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (f + g) p μ ^ p.toReal = eLpNorm f p μ ^ p.toReal + eLpNorm g p μ ^ p.toReal := by
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  simp only [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp, hf, hg, hf.add hg, ← ENNReal.rpow_mul,
    one_div, inv_mul_cancel₀ hp'.ne', ENNReal.rpow_one]
  rw [← lintegral_add_left' (hf.eNorm.pow_const _)]
  refine lintegral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hfg.eq] with x hx
  by_cases hfx : f x = 0
  · simp [hfx, ENNReal.zero_rpow_of_pos hp']
  · simp [Function.notMem_support.1 fun hgx ↦ hx ⟨hfx, hgx⟩, ENNReal.zero_rpow_of_pos hp']

/-- A function in `Lᵖ(t ∩ s)`, extended by zero off the measurable set `s`, lies in `Lᵖ(t)`. -/
theorem memLp_indicator_of_memLp_restrict_inter {α ε : Type*} [MeasurableSpace α]
    [TopologicalSpace ε] [ESeminormedAddMonoid ε] {μ : Measure α} {p : ℝ≥0∞} {s t : Set α}
    {f : α → ε} (hs : MeasurableSet s) (hf : MemLp f p (μ.restrict (t ∩ s))) :
    MemLp (s.indicator f) p (μ.restrict t) := by
  rwa [memLp_indicator_iff_restrict hs.nullMeasurableSet, Measure.restrict_restrict hs,
    Set.inter_comm]

/-- A function vanishing off `s` has the same `Lᵖ` seminorm as its indicator of `s`. -/
theorem eLpNorm_eq_eLpNorm_indicator_of_forall_notMem {α ε : Type*} [MeasurableSpace α]
    [TopologicalSpace ε] [Zero ε] [ENorm ε] {μ : Measure α} {f : α → ε} {s : Set α}
    (h : ∀ x ∉ s, f x = 0) (p : ℝ≥0∞) : eLpNorm f p μ = eLpNorm (s.indicator f) p μ := by
  rw [Set.indicator_eq_self.2 (Function.support_subset_iff'.2 h)]

/-- **Exhaustion.** If the restrictions of `f` to measurable sets `A k` have `Lᵖ` seminorm at
most `M`, and almost every point where `f` does not vanish lies in `A k` for all large `k`, then
`‖f‖_p ≤ M`. -/
theorem eLpNorm_le_of_forall_eLpNorm_indicator_le {α E : Type*} [MeasurableSpace α]
    [SeminormedAddGroup E] {μ : Measure α} {p : ℝ≥0∞} {f : α → E}
    (hf : AEStronglyMeasurable f μ) {A : ℕ → Set α} (hA : ∀ k, MeasurableSet (A k)) {M : ℝ≥0∞}
    (hM : ∀ k, eLpNorm ((A k).indicator f) p μ ≤ M)
    (hmem : ∀ᵐ x ∂μ, f x ≠ 0 → ∀ᶠ k in atTop, x ∈ A k) : eLpNorm f p μ ≤ M := by
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun k ↦ (A k).indicator f)
    (Eventually.of_forall hM) (fun k ↦ hf.indicator (hA k)) hf ?_
  filter_upwards [hmem] with x hx
  refine tendsto_const_nhds.congr' ?_
  by_cases h0 : f x = 0
  · exact Eventually.of_forall fun k ↦
      ((Set.indicator_apply_eq_self (s := A k) (f := f)).2 fun _ ↦ h0).symm
  · filter_upwards [hx h0] with k hk
    rw [Set.indicator_of_mem hk]

end TauCeti
