/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.OuterMeasure.FastSubsequence

/-!
# Families which are Cauchy in measure

A family of functions `f i : α → E` with values in a pseudo-extended-metric space is Cauchy in
measure along a filter `l` if `μ {x | ε ≤ edist (f i x) (f j x)}` tends to `0` for every `ε > 0`,
as `i` and `j` tend to `l`. A family which converges in measure is Cauchy in measure, and
conversely a family which is Cauchy in measure converges in measure to every almost everywhere
limit of one of its subsequences. A sequence which is Cauchy in measure, with values in a complete
space, has such a subsequence.

No measurability is assumed: neither of the functions, nor of the events
`{x | ε ≤ edist (f i x) (f j x)}`. This allows functions with values in a space of paths with the
uniform distance, which is not separable, and whose distances are suprema over uncountable sets.
The proof rests on the continuity from below of the outer measure, which holds for all sets.

## Main statements

* `MeasureTheory.TendstoInMeasure.tendsto_measure_edist_ge_prod`: a family converging in measure is
  Cauchy in measure; `MeasureTheory.TendstoInMeasure.tendsto_measure_dist_ge_prod` is the version
  for the real-valued distance.
* `MeasureTheory.tendstoInMeasure_of_cauchy_of_ae_tendsto`: a family which is Cauchy in measure
  converges in measure to the almost everywhere limit of a subsequence.
* `MeasureTheory.tendstoInMeasure_of_cauchy_of_ae_edist_le_liminf`: the same conclusion when the
  distance to the limit is only at most the lower limit of the distances to the subsequence. It
  applies to functions with values in a space of paths with the uniform distance, when the paths
  converge pointwise.

* `MeasureTheory.exists_strictMono_ae_exists_tendsto_of_cauchy`: a sequence which is Cauchy in
  measure, with values in a complete space, has an almost everywhere convergent subsequence.

## Provenance

The proof of `MeasureTheory.tendstoInMeasure_of_cauchy_of_ae_edist_le_liminf` is adapted from
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne, file
`BrownianMotion/SemimartingaleIntegral/EmeryCompleteness.lean` by Rémy Degenne, where the argument
is part of the proof of `exists_tendstoUcp_of_cauchy`.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {α ι E : Type*} {m : MeasurableSpace α} {μ : Measure α} {l : Filter ι} {f : ι → α → E}
  {g : α → E}

/-- A family converging in measure is Cauchy in measure: for every `ε > 0`, the measure of the set
where two of its members are at least `ε` apart tends to `0` as both indices tend along `l`. No
measurability or finiteness assumption is needed. -/
theorem TendstoInMeasure.tendsto_measure_edist_ge_prod [PseudoEMetricSpace E]
    (h : TendstoInMeasure μ f l g) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun p : ι × ι ↦ μ {x | ε ≤ edist (f p.1 x) (f p.2 x)}) (l ×ˢ l) (𝓝 0) := by
  have h2 := h (ε / 2) (ENNReal.half_pos hε.ne')
  have h_add := (h2.comp tendsto_fst).add (h2.comp (tendsto_snd (f := l)))
  rw [add_zero] at h_add
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_add (fun _ ↦ zero_le)
    fun p ↦ (measure_mono fun x hx ↦ ?_).trans (measure_union_le _ _)
  by_contra hlt
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hx hlt
  refine hx.not_gt ((edist_triangle_right _ _ (g x)).trans_lt ?_)
  simpa only [ENNReal.add_halves] using ENNReal.add_lt_add hlt.1 hlt.2

/-- A family converging in measure is Cauchy in measure, for the real-valued distance of a
pseudometric space. -/
theorem TendstoInMeasure.tendsto_measure_dist_ge_prod [PseudoMetricSpace E]
    (h : TendstoInMeasure μ f l g) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun p : ι × ι ↦ μ {x | ε ≤ dist (f p.1 x) (f p.2 x)}) (l ×ˢ l) (𝓝 0) := by
  simpa only [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] using
    h.tendsto_measure_edist_ge_prod (ENNReal.ofReal_pos.2 hε)

/-- A family which is Cauchy in measure converges in measure to `g` if, for almost every `x`, the
distance to `g x` is at most the lower limit of the distances to `f (φ k) x` along a sequence of
indices `φ`. This holds when `f (φ k) x` tends to `g x`, see
`MeasureTheory.tendstoInMeasure_of_cauchy_of_ae_tendsto`, but also for a uniform distance between
functions when `f (φ k) x` tends to `g x` pointwise. No measurability is assumed. -/
theorem tendstoInMeasure_of_cauchy_of_ae_edist_le_liminf [PseudoEMetricSpace E]
    (hf : ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun p : ι × ι ↦ μ {x | ε ≤ edist (f p.1 x) (f p.2 x)}) (l ×ˢ l) (𝓝 0))
    {φ : ℕ → ι} (hφ : Tendsto φ atTop l)
    (hg : ∀ᵐ x ∂μ, ∀ y, edist y (g x) ≤ liminf (fun k ↦ edist y (f (φ k) x)) atTop) :
    TendstoInMeasure μ f l g := by
  refine tendstoInMeasure_of_ne_top fun ε hε hε_top ↦ ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
  filter_upwards [((hf (ε / 2) (ENNReal.half_pos hε.ne')).eventually (ge_mem_nhds hδ)).curry]
    with i hi
  -- the event for `i` is almost everywhere contained in the increasing union over `N` of the events
  -- `{x | ∀ k ≥ N, ε / 2 ≤ edist (f i x) (f (φ k) x)}`, whose measures are at most `δ`
  let B (N : ℕ) : Set α := {x | ∀ k ≥ N, ε / 2 ≤ edist (f i x) (f (φ k) x)}
  have hB_mono : Monotone B := fun N N' hN x hx k hk ↦ hx k (hN.trans hk)
  have hB (N : ℕ) : μ (B N) ≤ δ := by
    obtain ⟨k, hk, hkN⟩ := ((hφ.eventually hi).and (eventually_ge_atTop N)).exists
    exact (measure_mono fun x (hx : x ∈ B N) ↦ hx k hkN).trans hk
  have h_sub : {x | ε ≤ edist (f i x) (g x)} ≤ᵐ[μ] ⋃ N, B N := by
    filter_upwards [hg] with x hx hxε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf
      ((ENNReal.half_lt_self hε.ne' hε_top).trans_le (hxε.trans (hx (f i x)))))
    exact mem_iUnion.2 ⟨N, fun k hk ↦ (hN k hk).le⟩
  calc μ {x | ε ≤ edist (f i x) (g x)} ≤ μ (⋃ N, B N) := measure_mono_ae h_sub
    _ = ⨆ N, μ (B N) := hB_mono.measure_iUnion
    _ ≤ δ := iSup_le hB

/-- A family which is Cauchy in measure and has a subsequence converging almost everywhere to `g`
converges to `g` in measure. No measurability is assumed. -/
theorem tendstoInMeasure_of_cauchy_of_ae_tendsto [PseudoEMetricSpace E]
    (hf : ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun p : ι × ι ↦ μ {x | ε ≤ edist (f p.1 x) (f p.2 x)}) (l ×ˢ l) (𝓝 0))
    {φ : ℕ → ι} (hφ : Tendsto φ atTop l)
    (hg : ∀ᵐ x ∂μ, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x))) :
    TendstoInMeasure μ f l g :=
  tendstoInMeasure_of_cauchy_of_ae_edist_le_liminf hf hφ <|
    hg.mono fun _ hx _ ↦ (tendsto_const_nhds.edist hx).liminf_eq.ge

section OuterMeasure

variable {F : Type*} [FunLike F (Set α) ℝ≥0∞] [OuterMeasureClass F α] {ν : F}

/-- A sequence of functions with values in a complete space which is Cauchy in measure has a
subsequence which converges almost everywhere. This holds for every outer measure, and no
measurability is assumed. -/
theorem exists_strictMono_ae_exists_tendsto_of_cauchy [PseudoEMetricSpace E] [CompleteSpace E]
    {f : ℕ → α → E} (hf : ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun p : ℕ × ℕ ↦ ν {x | ε ≤ edist (f p.1 x) (f p.2 x)}) (atTop ×ˢ atTop) (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂ν, ∃ y, Tendsto (fun n ↦ f (φ n) x) atTop (𝓝 y) := by
  -- a fast subsequence, whose increments are eventually at most `2⁻¹ ^ j`
  obtain ⟨φ, hφ, h_lt⟩ := TauCeti.MeasureTheory.exists_strictMono_ae_eventually_lt (μ := ν)
    (Q := fun _ n m x ↦ edist (f n x) (f m x)) (e := fun j ↦ 2⁻¹ ^ j) fun j ↦ by
      rw [← prod_atTop_atTop_eq]
      exact hf _ (ENNReal.pow_pos (by simp) j)
  refine ⟨φ, hφ, h_lt.mono fun x hx ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hx
  have h_cauchy : CauchySeq fun n ↦ f (φ (n + N)) x := by
    refine cauchySeq_of_edist_le_of_tsum_ne_top (fun n ↦ 2⁻¹ ^ (n + N)) (fun n ↦ ?_)
      (ne_top_of_le_ne_top (b := ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n) (by simp)
        (tsum_comp_le_tsum_of_injective (add_left_injective N) _))
    rw [edist_comm, Nat.succ_add]
    exact (hN (n + N) le_add_self).le
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete h_cauchy
  exact ⟨y, (tendsto_add_atTop_iff_nat N).1 hy⟩

end OuterMeasure

end MeasureTheory
