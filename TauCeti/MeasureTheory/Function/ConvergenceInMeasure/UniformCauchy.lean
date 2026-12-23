/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Families of functions uniformly Cauchy in measure

Let `X n t : Ω → E` be functions with values in a pseudometric space, indexed by `n : ℕ` and by a
parameter `t`. The sequence is uniformly Cauchy in measure on a set `s` of parameters if, for every
`ε > 0`, the outer measure of `{ω | ∃ t ∈ s, ε < dist (X n t ω) (X m t ω)}` tends to `0` as `n` and
`m` tend to infinity. The following facts reduce the convergence of such a sequence to that of a
subsequence.

* If the sequence is uniformly Cauchy in measure on each of the sets `s 0, s 1, …`, one subsequence
  has `k`-th consecutive error, uniform on `s k`, which exceeds `2⁻ᵏ` with measure at most `2⁻ᵏ`,
  for every `k` (`TauCeti.MeasureTheory.exists_strictMono_measure_lt_dist_le_of_cauchy`). If the
  measure is finite and the sets are nondecreasing, the measures of the errors exceeding `2⁻ᵏ`,
  uniform on a fixed set contained in some `s j`, are summable
  (`TauCeti.MeasureTheory.exists_strictMono_measure_lt_dist_le_and_tsum_ne_top_of_cauchy`).
* If the parameters form a directed preorder in which `atTop` is countably generated, and the
  sequence is uniformly Cauchy in measure on every interval `(-∞, T]`, one subsequence has
  consecutive errors, uniform on `(-∞, T]`, which exceed `2⁻ᵏ` with measure at most `2⁻ᵏ`, for `k`
  large depending on `T`
  (`TauCeti.MeasureTheory.exists_strictMono_eventually_measure_lt_dist_le_of_cauchy`). For a finite
  measure, these error measures are summable for every `T`
  (`TauCeti.MeasureTheory.exists_strictMono_tsum_measure_lt_dist_ne_top_of_cauchy`).
* If a subsequence converges almost everywhere, at every parameter in `s`, then the whole sequence
  converges to the same limit, uniformly on `s` in measure
  (`TauCeti.MeasureTheory.tendsto_measure_exists_lt_dist_of_cauchy_of_subseq_tendsto_ae`).

No measurability is assumed, of the functions or of the events, which are measured by outer
measure. Stochastic processes, with time as the parameter, are the main example: the events are
then deviations of the paths up to a finite horizon.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace TauCeti.MeasureTheory

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [PseudoMetricSpace E]
  {X : ℕ → ι → Ω → E}

section Subsequence

/-- Let `s k` be sets of parameters, on each of which a sequence is uniformly Cauchy in measure.
There is one subsequence whose `k`-th consecutive error, uniform on `s k`, exceeds `2⁻ᵏ` with outer
measure at most `2⁻ᵏ`, for every `k`. The measure need not be finite. -/
theorem exists_strictMono_measure_lt_dist_le_of_cauchy {s : ℕ → Set ι}
    (hC : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, μ {ω | ∃ t ∈ s k, ε < dist (X n t ω) (X m t ω)} ≤ δ) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ k,
      μ {ω | ∃ t ∈ s k, (2 : ℝ)⁻¹ ^ k < dist (X (ns (k + 1)) t ω) (X (ns k) t ω)} ≤
        (2 : ℝ≥0∞)⁻¹ ^ k := by
  -- Diagonalize both the sets and the error sizes, then make the selected indices increasing.
  choose N hN using fun k : ℕ ↦ hC k ((2 : ℝ)⁻¹ ^ k) (by positivity) ((2 : ℝ≥0∞)⁻¹ ^ k)
    (ENNReal.pow_pos (by simp) k)
  obtain ⟨ns, hns, hnsN⟩ := extraction_forall_of_eventually fun k ↦ eventually_ge_atTop (N k)
  exact ⟨ns, hns, fun k ↦
    hN k (ns (k + 1)) ((hnsN k).trans (hns.monotone k.le_succ)) (ns k) (hnsN k)⟩

/-- Let `s k` be a nondecreasing sequence of sets of parameters, on each of which a sequence is
uniformly Cauchy in measure, for a finite measure. There is one subsequence whose `k`-th consecutive
error, uniform on `s k`, exceeds `2⁻ᵏ` with outer measure at most `2⁻ᵏ`, for every `k`, and whose
consecutive errors, uniform on any set `a` contained in some `s j`, exceed `2⁻ᵏ` with summable outer
measures. -/
theorem exists_strictMono_measure_lt_dist_le_and_tsum_ne_top_of_cauchy [IsFiniteMeasure μ]
    {s : ℕ → Set ι} (hs : Monotone s)
    (hC : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, μ {ω | ∃ t ∈ s k, ε < dist (X n t ω) (X m t ω)} ≤ δ) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      (∀ k, μ {ω | ∃ t ∈ s k, (2 : ℝ)⁻¹ ^ k < dist (X (ns (k + 1)) t ω) (X (ns k) t ω)} ≤
        (2 : ℝ≥0∞)⁻¹ ^ k) ∧
      ∀ (a : Set ι) (j : ℕ), a ⊆ s j →
        (∑' k, μ {ω | ∃ t ∈ a, (2 : ℝ)⁻¹ ^ k < dist (X (ns (k + 1)) t ω) (X (ns k) t ω)}) ≠ ∞ := by
  obtain ⟨ns, hns, h⟩ := exists_strictMono_measure_lt_dist_le_of_cauchy hC
  refine ⟨ns, hns, h, fun a j ha ↦ (Filter.EventuallyLE.ennreal_tsum_lt_top
    (b := fun k ↦ (2 : ℝ≥0∞)⁻¹ ^ k) ?_ (fun _ ↦ measure_ne_top _ _) (by simp)).ne⟩
  -- On `a`, only the finitely many indices before `j` escape the bound.
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop j] with k hk
  refine (measure_mono ?_).trans (h k)
  exact fun ω ⟨t, ht, he⟩ ↦ ⟨t, hs hk (ha ht), he⟩

variable [Preorder ι] [IsDirectedOrder ι] [(atTop : Filter ι).IsCountablyGenerated]

/-- Let the parameters form a directed preorder in which `atTop` is countably generated. A sequence
uniformly Cauchy in measure on every interval `(-∞, T]` has one subsequence whose consecutive
errors, uniform on `(-∞, T]`, exceed `2⁻ᵏ` with outer measure at most `2⁻ᵏ`, for all large `k`
depending on `T`. The measure need not be finite. -/
theorem exists_strictMono_eventually_measure_lt_dist_le_of_cauchy
    (hC : ∀ (T : ι) (ε : ℝ), 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, μ {ω | ∃ t ≤ T, ε < dist (X n t ω) (X m t ω)} ≤ δ) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ T, ∀ᶠ k in atTop,
      μ {ω | ∃ t ≤ T, (2 : ℝ)⁻¹ ^ k < dist (X (ns (k + 1)) t ω) (X (ns k) t ω)} ≤
        (2 : ℝ≥0∞)⁻¹ ^ k := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨id, strictMono_id, isEmptyElim⟩
  obtain ⟨S, -, hS⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  obtain ⟨ns, hns, h⟩ :=
    exists_strictMono_measure_lt_dist_le_of_cauchy (s := fun k ↦ Iic (S k)) fun k ↦ hC (S k)
  refine ⟨ns, hns, fun T ↦ ?_⟩
  filter_upwards [hS.eventually_ge_atTop T] with k hk
  refine (measure_mono ?_).trans (h k)
  exact fun ω ⟨t, ht, he⟩ ↦ ⟨t, ht.trans hk, he⟩

/-- Let the parameters form a directed preorder in which `atTop` is countably generated. On a finite
measure space, a sequence uniformly Cauchy in measure on every interval `(-∞, T]` has one
subsequence whose consecutive errors, uniform on `(-∞, T]`, exceed `2⁻ᵏ` with summable outer
measures, for every `T`. -/
theorem exists_strictMono_tsum_measure_lt_dist_ne_top_of_cauchy [IsFiniteMeasure μ]
    (hC : ∀ (T : ι) (ε : ℝ), 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, μ {ω | ∃ t ≤ T, ε < dist (X n t ω) (X m t ω)} ≤ δ) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ T,
      (∑' k, μ {ω | ∃ t ≤ T, (2 : ℝ)⁻¹ ^ k < dist (X (ns (k + 1)) t ω) (X (ns k) t ω)}) ≠ ∞ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨id, strictMono_id, isEmptyElim⟩
  obtain ⟨S, hSmono, hS⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  obtain ⟨ns, hns, -, h⟩ := exists_strictMono_measure_lt_dist_le_and_tsum_ne_top_of_cauchy
    (s := fun k ↦ Iic (S k)) (fun _ _ hij ↦ Iic_subset_Iic.2 (hSmono hij)) fun k ↦ hC (S k)
  refine ⟨ns, hns, fun T ↦ ?_⟩
  obtain ⟨j, hj⟩ := (hS.eventually_ge_atTop T).exists
  exact h (Iic T) j (Iic_subset_Iic.2 hj)

end Subsequence

/-- If a sequence is uniformly Cauchy in measure on a set `s` of parameters, and one of its
subsequences converges almost everywhere to `Y` at every parameter in `s`, then the whole sequence
converges to `Y` in measure, uniformly on `s`. -/
theorem tendsto_measure_exists_lt_dist_of_cauchy_of_subseq_tendsto_ae
    {Y : ι → Ω → E} {ns : ℕ → ℕ} {s : Set ι}
    (hC : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, μ {ω | ∃ t ∈ s, ε < dist (X n t ω) (X m t ω)} ≤ δ)
    (hns : Tendsto ns atTop atTop)
    (hlim : ∀ᵐ ω ∂μ, ∀ t ∈ s, Tendsto (fun k ↦ X (ns k) t ω) atTop (𝓝 (Y t ω)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ μ {ω | ∃ t ∈ s, ε < dist (X n t ω) (Y t ω)}) atTop (𝓝 0) := by
  -- Pass the Cauchy bound to the limit using continuity from below of outer measure.
  apply ENNReal.tendsto_atTop_zero.mpr
  intro δ hδ
  obtain ⟨K, hK⟩ := hC (ε / 2) (by positivity) δ hδ
  refine ⟨K, fun n hn ↦ ?_⟩
  let A (k : ℕ) := {ω | ∃ t ∈ s, ε / 2 < dist (X n t ω) (X (ns k) t ω)}
  let B (j : ℕ) := ⋂ k ≥ j, A k
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hns.eventually_ge_atTop K)
  have hB : ∀ j, μ (B j) ≤ δ := by
    intro j
    exact (measure_mono (iInter_subset_of_subset (max j J)
      (iInter_subset_of_subset (le_max_left _ _) Subset.rfl))).trans
      (hK n hn (ns (max j J)) (hJ _ (le_max_right _ _)))
  have hmono : Monotone B := by
    intro i j hij ω hω
    exact mem_iInter₂.mpr fun k hk ↦ mem_iInter₂.mp hω k (hij.trans hk)
  have hsub : {ω | ∃ t ∈ s, ε < dist (X n t ω) (Y t ω)} ≤ᵐ[μ] ⋃ j, B j := by
    filter_upwards [hlim] with ω hω hbad
    obtain ⟨t, ht, herr⟩ := hbad
    have he : ∀ᶠ k in atTop, ε / 2 < dist (X n t ω) (X (ns k) t ω) :=
      (tendsto_const_nhds.dist (hω t ht)).eventually_const_lt ((half_lt_self hε).trans herr)
    obtain ⟨j, hj⟩ := eventually_atTop.1 he
    exact mem_iUnion.mpr ⟨j, mem_iInter₂.mpr fun k hk ↦ ⟨t, ht, hj k hk⟩⟩
  exact (measure_mono_ae hsub).trans (by rw [hmono.measure_iUnion]; exact iSup_le hB)

end TauCeti.MeasureTheory
