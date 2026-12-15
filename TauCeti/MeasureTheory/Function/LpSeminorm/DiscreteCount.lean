/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.MetricSpace.MetricSeparated

/-!
# `ℓᵖ` and `Lᵖ` of the counting measure on an arbitrary index type

Let `α` carry the discrete σ-algebra and the counting measure. On a countable `α`, a function
`f : α → E` lies in Mathlib's sequence space `ℓᵖ` exactly when it lies in the Bochner space
`Lᵖ(count; E)`. Without countability this fails at the infinity endpoint: the Bochner space only
contains strongly measurable functions, and a function on a discrete measurable space is strongly
measurable exactly when its range is separable, which bounded families over an uncountable index
type need not be.

Only the empty set is null for the counting measure, so almost-everywhere strong measurability is
strong measurability (`MeasureTheory.aestronglyMeasurable_count_iff`). On a discrete measurable
space every function is measurable, so this is separability of the range
(`MeasureTheory.aestronglyMeasurable_count_iff_isSeparable_range`). A function lies in
`Lᵖ(count; E)` exactly when it lies in `ℓᵖ` and has separable range
(`MeasureTheory.memLp_count_iff`). For finite `p` a sequence in `ℓᵖ` vanishes outside a countable
set, so its range is separable and the two spaces have the same members
(`MeasureTheory.memLp_count_iff_memℓp`). For `p = ∞` and uncountable `α` they differ, whatever
the σ-algebra: the coordinate vectors `i ↦ lp.single ∞ i x` of `ℓ^∞(α; F)`, for a fixed `x ≠ 0`,
have norm `‖x‖` and are pairwise at distance at least `‖x‖`, so they form a bounded family whose
range is not separable (`MeasureTheory.exists_memℓp_top_not_memLp_count`).

## Main results

* `MeasureTheory.aestronglyMeasurable_count_iff`: for the counting measure, a.e. strong
  measurability is strong measurability.
* `MeasureTheory.aestronglyMeasurable_count_iff_isSeparable_range`: on a discrete measurable space,
  it is separability of the range.
* `MeasureTheory.memLp_count_iff`: `MemLp f p count ↔ Memℓp f p ∧ IsSeparable (range f)`.
* `MeasureTheory.memLp_count_iff_memℓp`: `MemLp f p count ↔ Memℓp f p` for `p < ∞`.
* `MeasureTheory.exists_memℓp_top_not_memLp_count`: over an uncountable index type, `ℓ^∞` contains
  a function that is not in Bochner `L^∞` of the counting measure.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces*, Vol. I, Springer,
  2016, Section 1.1 (strong measurability and separable range) and the discussion of atomic
  measure spaces preceding Proposition 1.3.3.
-/

public section

open Set TopologicalSpace
open scoped ENNReal NNReal

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {p : ℝ≥0∞}

/-- Only the empty set is null for the counting measure, so a function is a.e. strongly measurable
for it exactly when it is strongly measurable. No measurability of singletons is needed. -/
theorem aestronglyMeasurable_count_iff {β : Type*} [TopologicalSpace β] {f : α → β} :
    AEStronglyMeasurable f Measure.count ↔ StronglyMeasurable f := by
  refine ⟨fun ⟨g, hg, hfg⟩ ↦ ?_, fun hf ↦ hf.aestronglyMeasurable⟩
  obtain rfl : f = g := funext (Measure.ae_count_iff.1 hfg)
  exact hg

/-- On a discrete measurable space, a function into a pseudo-metrizable space is a.e. strongly
measurable for the counting measure exactly when its range is separable. -/
theorem aestronglyMeasurable_count_iff_isSeparable_range [DiscreteMeasurableSpace α] {β : Type*}
    [TopologicalSpace β] [PseudoMetrizableSpace β] {f : α → β} :
    AEStronglyMeasurable f Measure.count ↔ IsSeparable (range f) := by
  borelize β
  rw [aestronglyMeasurable_count_iff, stronglyMeasurable_iff_measurable_separable]
  exact and_iff_right .of_discrete

/-- On a discrete measurable space, a function lies in `Lᵖ` of the counting measure exactly when it
lies in `ℓᵖ` and has separable range. For finite `p` the second condition follows from the first
(`MeasureTheory.memLp_count_iff_memℓp`); for `p = ∞` it does not
(`MeasureTheory.exists_memℓp_top_not_memLp_count`). -/
theorem memLp_count_iff [DiscreteMeasurableSpace α] {f : α → E} :
    MemLp f p Measure.count ↔ Memℓp f p ∧ IsSeparable (range f) := by
  -- Once `f` is a.e. strongly measurable, the `Lᵖ` seminorm is the `ℓᵖ` norm.
  have key (hf : AEStronglyMeasurable f Measure.count) : MemLp f p Measure.count ↔ Memℓp f p := by
    rcases eq_or_ne p 0 with rfl | hp
    · rw [memLp_exponent_zero hf, Measure.count_apply_lt_top, memℓp_zero_iff]
      rfl
    rw [memLp_iff_eLpNorm_of_ne_zero hp]
    rcases eq_or_ne p ∞ with rfl | hp_top
    · simp only [memℓp_infty_iff, eLpNorm_exponent_top hf, eLpNormEssSup_count, ← ofReal_norm,
        ← coe_nnNorm, ENNReal.ofReal_coe_nnreal, ENNReal.iSup_coe_lt_top]
      rw [← NNReal.bddAbove_coe, ← range_comp]
      rfl
    have hp' : 0 < p.toReal := ENNReal.toReal_pos hp hp_top
    have hterm (i : α) : ‖f i‖ₑ ^ p.toReal = ((‖f i‖₊ ^ p.toReal : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_rpow_of_nonneg _ hp'.le, eNorm_eq_nnNorm]
    rw [memℓp_gen_iff hp', eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp_top hf, lintegral_count,
      ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hp'), lt_top_iff_ne_top]
    simp only [hterm, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe,
      NNReal.coe_rpow, coe_nnNorm]
  refine ⟨fun h ↦ ?_, fun ⟨hℓ, hsep⟩ ↦ ?_⟩
  · have hf := h.aestronglyMeasurable
    exact ⟨(key hf).1 h, aestronglyMeasurable_count_iff_isSeparable_range.1 hf⟩
  · exact (key (aestronglyMeasurable_count_iff_isSeparable_range.2 hsep)).2 hℓ

/-- On a discrete measurable space, for finite `p`, a function lies in `Lᵖ` of the counting measure
exactly when it lies in `ℓᵖ`, with no countability assumption on the index type: a sequence in
`ℓᵖ` vanishes outside a countable set, so its range is separable. -/
theorem memLp_count_iff_memℓp [DiscreteMeasurableSpace α] {f : α → E} (hp : p ≠ ∞) :
    MemLp f p Measure.count ↔ Memℓp f p := by
  rw [memLp_count_iff, and_iff_left_iff_imp]
  intro hf
  refine (((hf.countable_dsupport hp).image f).insert 0).isSeparable.mono ?_
  rintro _ ⟨i, rfl⟩
  by_cases hi : f i = 0
  · exact .inl hi
  · exact .inr ⟨i, hi, rfl⟩

/-- **The sequence-space infinity endpoint is not Bochner `L^∞`.** Over an uncountable index type
`α`, with any σ-algebra, and for any nonzero normed group `F`, there is a bounded function
`f : α → ℓ^∞(α; F)` that is not in `L^∞` of the counting measure. One can take
`f i = lp.single ∞ i x` for any `x ≠ 0`: these vectors have norm `‖x‖` and are pairwise at
distance at least `‖x‖`, so the range of `f` is not separable. -/
theorem exists_memℓp_top_not_memLp_count [Uncountable α]
    (F : Type*) [NormedAddCommGroup F] [Nontrivial F] :
    ∃ f : α → lp (fun _ : α ↦ F) ∞, Memℓp f ∞ ∧ ¬ MemLp f ∞ Measure.count := by
  classical
  obtain ⟨x, hx⟩ := exists_ne (0 : F)
  set f : α → lp (fun _ : α ↦ F) ∞ := fun i ↦ lp.single ∞ i x
  have hnorm (i : α) : ‖f i‖ = ‖x‖ := lp.norm_single (E := fun _ : α ↦ F) ENNReal.zero_lt_top i x
  have hdist {i j : α} (hij : i ≠ j) : ‖x‖ ≤ dist (f i) (f j) := by
    have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (f i - f j) i
    rwa [lp.coeFn_sub, Pi.sub_apply, lp.single_apply_self,
      lp.single_apply_ne (E := fun _ : α ↦ F) ∞ j x hij, sub_zero, ← dist_eq_norm] at h
  refine ⟨f, memℓp_infty_iff.2 ⟨‖x‖, ?_⟩, fun h ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (hnorm i).le
  have hsep : IsSeparable (range f) :=
    (aestronglyMeasurable_count_iff.1 h.aestronglyMeasurable).isSeparable_range
  -- The range of `f` is `‖x‖ / 2`-separated, so separability makes it countable.
  have hx' : (0 : ℝ) < ‖x‖ / 2 := half_pos (norm_pos_iff.2 hx)
  have hsepd : Metric.IsSeparated (ENNReal.ofReal (‖x‖ / 2)) (range f) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    have hij : i ≠ j := fun h ↦ hne (h ▸ rfl)
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff']
    constructor <;> linarith [hdist hij]
  have hcount := hsepd.countable_of_isSeparable (ENNReal.ofReal_pos.2 hx').ne' hsep
  have hinj : Function.Injective f := fun i j hfij ↦ by
    by_contra hij
    have := hdist hij
    rw [hfij, dist_self] at this
    exact (norm_pos_iff.2 hx).not_ge this
  exact not_countable (α := α) <| countable_univ_iff.1 <|
    MapsTo.countable_of_injOn (fun i _ ↦ mem_range_self i) hinj.injOn hcount

end MeasureTheory
