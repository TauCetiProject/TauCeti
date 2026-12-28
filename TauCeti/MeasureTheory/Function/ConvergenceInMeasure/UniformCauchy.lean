/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Cauchy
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

These events describe convergence in measure of the functions `ω ↦ (X n t ω)_{t ∈ s}`, with values
in the space `s →ᵤ E` of uniform convergence
(`TauCeti.MeasureTheory.tendsto_measure_le_edist_ofFun_iff`). A family of functions with values in
`β →ᵤ E` which is Cauchy in measure converges in measure to the almost everywhere *pointwise* limit
of one of its subsequences
(`TauCeti.MeasureTheory.tendstoInMeasure_uniformFun_of_cauchy_of_ae_tendsto`).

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

section UniformFun

/-- Uniform deviations on a set `s` of parameters tend to `0` in measure for the extended distance
of the space `s →ᵤ E` of uniform convergence if and only if the outer measures of the events
`{ω | ∃ t ∈ s, ε < dist (F i t ω) (G i t ω)}` tend to `0` for all real `ε > 0`. -/
theorem tendsto_measure_le_edist_ofFun_iff {κ : Type*} {l : Filter κ} {F G : κ → ι → Ω → E}
    {s : Set ι} :
    (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun i ↦ μ {ω | ε ≤ edist (UniformFun.ofFun fun t : s ↦ F i t ω)
        (UniformFun.ofFun fun t : s ↦ G i t ω)}) l (𝓝 0)) ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun i ↦ μ {ω | ∃ t ∈ s, ε < dist (F i t ω) (G i t ω)}) l (𝓝 0) := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)) (fun _ ↦ zero_le)
      fun i ↦ measure_mono fun ω ⟨t, ht, hlt⟩ ↦ ?_
    refine le_trans ?_ (UniformFun.edist_eval_le (x := (⟨t, ht⟩ : s)))
    simpa only [UniformFun.toFun_ofFun, edist_dist] using ENNReal.ofReal_le_ofReal hlt.le
  · obtain ⟨r, hr0, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h r (ENNReal.ofReal_pos.1 hr)) (fun _ ↦ zero_le) fun i ↦ measure_mono fun ω hω ↦ ?_
    have hlt := hrε.trans_le hω
    simp only [UniformFun.edist_def, UniformFun.toFun_ofFun, lt_iSup_iff, edist_dist,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0] at hlt
    obtain ⟨t, ht⟩ := hlt
    exact ⟨t, t.property, ht⟩

/-- A family of functions with values in the space `β →ᵤ E` of uniform convergence which is Cauchy
in measure converges in measure to `G` if one of its subsequences converges to `G` pointwise on `β`,
almost everywhere. No measurability is assumed. -/
theorem tendstoInMeasure_uniformFun_of_cauchy_of_ae_tendsto {κ β E : Type*} [PseudoEMetricSpace E]
    {l : Filter κ} {F : κ → Ω → UniformFun β E} {G : Ω → UniformFun β E}
    (hF : ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun p : κ × κ ↦ μ {ω | ε ≤ edist (F p.1 ω) (F p.2 ω)}) (l ×ˢ l) (𝓝 0))
    {φ : ℕ → κ} (hφ : Tendsto φ atTop l)
    (hG : ∀ᵐ ω ∂μ, ∀ b, Tendsto (fun k ↦ UniformFun.toFun (F (φ k) ω) b) atTop
      (𝓝 (UniformFun.toFun (G ω) b))) :
    TendstoInMeasure μ F l G := by
  refine tendstoInMeasure_of_cauchy_of_ae_edist_le_liminf hF hφ ?_
  -- The uniform distance is lower semicontinuous for the pointwise convergence.
  filter_upwards [hG] with ω hω y
  refine UniformFun.edist_le.2 fun b ↦ ?_
  rw [← (tendsto_const_nhds.edist (hω b)).liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun k ↦ UniformFun.edist_eval_le)

end UniformFun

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
  have h := tendstoInMeasure_uniformFun_of_cauchy_of_ae_tendsto (μ := μ)
    (F := fun n ω ↦ UniformFun.ofFun fun t : s ↦ X n t ω)
    (G := fun ω ↦ UniformFun.ofFun fun t : s ↦ Y t ω) (by
      rw [prod_atTop_atTop_eq]
      refine tendsto_measure_le_edist_ofFun_iff.2 fun ε hε ↦
        ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
      obtain ⟨N, hN⟩ := hC ε hε δ hδ
      exact eventually_atTop_prod_self.2 ⟨N, fun n m hn hm ↦ hN n hn m hm⟩)
    hns (hlim.mono fun ω hω t ↦ hω t t.property)
  exact tendsto_measure_le_edist_ofFun_iff.1 h ε hε

end TauCeti.MeasureTheory
