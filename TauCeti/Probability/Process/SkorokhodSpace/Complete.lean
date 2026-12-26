/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Separable

import TauCeti.Probability.Process.SkorokhodSpace.LogConvergence
import TauCeti.Probability.Process.SkorokhodSpace.LogSlope.Limit
import TauCeti.Probability.Process.SkorokhodSpace.J1EDist.Bounds
import TauCeti.Probability.Process.SkorokhodSpace.Map.Basic
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.Cadlag.UniformLimit
import TauCeti.Topology.UniformSpace.Complete
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Completeness of the Ethier–Kurtz J1 distance, and Polishness

The main declarations are `IsClosed.isComplete_j1PseudoEMetricSpace`, for closed
sets of paths whose values on bounded horizons stay in complete sets, its special case
`TauCeti.Cadlag.completeSpace_j1PseudoEMetricSpace` for a complete state space,
`TauCeti.Cadlag.exists_tendsto_j1EDist_of_cauchy`, the complete-metrizability instance on
`TauCeti.Cadlag`, and `TauCeti.Cadlag.polishSpace`: the half-line J1 space is Polish for a Polish
state space. Since the J1 topology depends only on the topology of the state space
(`Homeomorph.cadlagMap`), these two need only some complete compatible distance on it, and not that
its given distance is complete.

A fast controlled sequence supplies clocks with geometrically decaying log-slope and aligned-state
errors. Their forward composites give clocks `μ k` satisfying the recurrence and tail bounds of
`OrderIso.exists_eq_trans_of_tsum_logSlope_ne_top`, with log-slopes tending to zero. The paths
realigned by `(μ k).symm` converge locally uniformly to a càdlàg limit, which is also the J1 limit.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 3, Theorem 5.6, (5.23)–(5.28), pp. 121–122.
* I. Kortchemski, *random-trees-lean* v1.0.1,
  github.com/igor-kortchemski/random-trees-lean,
  `BGW/Skorokhod/CompleteMetricLimits.lean` (`isCadlag_comp_timeChange`);
  `BGW/Skorokhod/CompleteMetricCompleteness.lean` (`controlled_sequence_converges`).
* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999,
  Theorem 16.3, p. 170 (the Polish statement for real-valued paths).
-/
public section

open Filter MeasureTheory Set TopologicalSpace Uniform
open scoped ENNReal NNReal Topology Uniformity SetRel

namespace TauCeti.Cadlag

variable {E : Type*}

/-- A time change of log-slope at most `1` moves `t` to a time at most `⌈e⌉ t`. -/
private theorem apply_le_ceil_exp_mul {l : ℝ≥0 ≃o ℝ≥0} (hl : l.logSlope ≤ 1) (t : ℝ≥0) :
    l t ≤ (⌈Real.exp 1⌉₊ : ℝ≥0) * t := by
  have h := OrderIso.coe_le_exp_mul_of_logSlope_le ENNReal.one_ne_top hl t
  rw [ENNReal.toReal_one] at h
  exact_mod_cast h.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) t.coe_nonneg)

/-- The first-factor equation transfers the adjacent aligned-state bound to the realigned paths. -/
-- This is the state-error estimate in EK (5.27).
private theorem realigned_step_le [PseudoEMetricSpace E] (x : ℕ → Cadlag E)
    (l μ : ℕ → ℝ≥0 ≃o ℝ≥0)
    (hμ : ∀ k, μ k = (l k).trans (μ (k + 1)))
    (hμlog : ∀ k, (μ k).logSlope ≤ 1)
    (hstate : ∀ k : ℕ,
      (⨆ t ∈ Iic ((⌈Real.exp 1⌉₊ * k : ℕ) : ℝ≥0), edist (x (k + 1) (l k t)) (x k t)) ≤
        (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) (k : ℕ) :
    (⨆ t ∈ Iic (k : ℝ≥0),
      edist (x k ((μ k).symm t)) (x (k + 1) ((μ (k + 1)).symm t))) ≤
        (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
  have hlog : (μ k).symm.logSlope ≤ 1 := by
    simpa only [OrderIso.logSlope_symm] using hμlog k
  refine iSup_le fun t ↦ iSup_le fun ht ↦ ?_
  have hfac : (μ (k + 1)).symm t = l k ((μ k).symm t) := (μ (k + 1)).symm_apply_eq.2 <| by
    calc
      t = μ k ((μ k).symm t) := ((μ k).apply_symm_apply t).symm
      _ = μ (k + 1) (l k ((μ k).symm t)) := by rw [hμ k, OrderIso.trans_apply]
  have htime : (μ k).symm t ≤ ((⌈Real.exp 1⌉₊ * k : ℕ) : ℝ≥0) := by
    rw [Nat.cast_mul]
    exact (apply_le_ceil_exp_mul hlog t).trans (mul_le_mul_right (mem_Iic.1 ht) _)
  rw [hfac, edist_comm]
  exact (le_iSup₂_of_le ((μ k).symm t) (mem_Iic.2 htime) le_rfl).trans (hstate k)

/-- Locally uniform convergence of realigned paths supplies a J1 limit, if the values of the limit
function on bounded horizons lie in complete sets. -/
-- This completes EK (5.28), using `tendsto_iff_exists_logSlope`.
private theorem exists_tendsto_of_realigned [PseudoEMetricSpace E]
    (x : ℕ → Cadlag E) (μ : ℕ → ℝ≥0 ≃o ℝ≥0)
    (hμlog : Tendsto (fun k ↦ (μ k).logSlope) atTop (𝓝 0))
    (y : ℝ≥0 → E)
    (hy : TendstoLocallyUniformly (fun k t ↦ x k ((μ k).symm t)) y atTop)
    (hyC : ∀ T, ∃ C : Set E, IsComplete C ∧ ∀ t ≤ T, y t ∈ C) :
    ∃ z : Cadlag E, Tendsto x atTop (𝓝 z) := by
  have hz : IsCadlag y := hy.isCadlag_of_forall_eventually_mem (Frequently.of_forall fun k ↦
    (x k).isCadlag.comp_strictMono (μ k).symm.strictMono (μ k).symm.continuous) fun t ↦ by
    obtain ⟨C, hC, hCy⟩ := hyC t
    exact ⟨C, hC, eventually_mem_nhdsWithin.mono fun s hs ↦ hCy s (le_of_lt hs)⟩
  let z := Cadlag.ofFun y
  have hzval : ⇑z = y := Cadlag.coe_ofFun hz
  refine ⟨z, tendsto_iff_exists_logSlope.2 ⟨fun k ↦ (μ k).symm,
    by simpa only [OrderIso.logSlope_symm] using hμlog, fun T ↦ ?_⟩⟩
  have hcompact : IsCompact (Iic T) := by
    simpa only [← bot_eq_zero', ← Icc_bot] using
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := T))
  have hu := tendstoLocallyUniformly_iff_forall_isCompact.1 hy (Iic T) hcompact
  rw [EMetric.tendstoUniformlyOn_iff] at hu
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [hu ε hε] with k hk
  refine iSup_le fun t ↦ iSup_le fun ht ↦ ?_
  rw [hzval, edist_comm]
  exact (hk t ht).le

/-- The controlled-sequence form of the completeness argument produces a topological J1 limit, for
paths whose values before each time stay in a fixed complete set. -/
-- This adapts EK Theorem 5.6 and random-trees-lean's `controlled_sequence_converges`.
private theorem exists_tendsto_of_controlled [PseudoEMetricSpace E]
    {C : ℝ≥0 → Set E} (hC : ∀ T, IsComplete (C T))
    (x : ℕ → Cadlag E) (hxC : ∀ k T, ∀ t ≤ T, x k t ∈ C T)
    (hmatch : ∀ k : ℕ, ∃ l : ℝ≥0 ≃o ℝ≥0,
      l.logSlope < (2 : ℝ≥0∞)⁻¹ ^ (k + 1) ∧
      (⨆ t ∈ Iic ((⌈Real.exp 1⌉₊ * k : ℕ) : ℝ≥0), edist (x (k + 1) (l t)) (x k t)) ≤
        (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) :
    ∃ y, Tendsto x atTop (𝓝 y) := by
  choose l hlog hstate using hmatch
  have hle (n : ℕ) : (l n).logSlope ≤ (2 : ℝ≥0∞)⁻¹ ^ (n + 1) :=
    (hlog n).le
  have hgeo : ∑' n, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) = 1 := by
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hsum : ∑' n, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) ≠ ∞ := by rw [hgeo]; exact ENNReal.one_ne_top
  have hl : ∑' n, (l n).logSlope ≠ ∞ := ne_top_of_le_ne_top hsum (tsum_le_tsum hle)
  obtain ⟨μ, hμ, hμtail, hμzero⟩ := OrderIso.exists_eq_trans_of_tsum_logSlope_ne_top l hl
  have htail (k : ℕ) : (∑' n, (l (k + n)).logSlope) ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
    calc
      (∑' n, (l (k + n)).logSlope) ≤ ∑' n, (2 : ℝ≥0∞)⁻¹ ^ (k + n + 1) :=
        tsum_le_tsum fun n ↦ hle (k + n)
      _ = (2 : ℝ≥0∞)⁻¹ ^ k * ∑' n, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun n ↦ by rw [← pow_add, Nat.add_assoc]
      _ = (2 : ℝ≥0∞)⁻¹ ^ k := by rw [hgeo, mul_one]
  have hμlog (k : ℕ) : (μ k).logSlope ≤ (2 : ℝ≥0∞)⁻¹ ^ k := (hμtail k).trans (htail k)
  have hμone (k : ℕ) : (μ k).logSlope ≤ 1 := (hμlog k).trans
    (pow_le_one₀ (by norm_num) (by norm_num))
  let z : ℕ → ℝ≥0 → E := fun k t ↦ x k ((μ k).symm t)
  have hz : ∀ k : ℕ, (⨆ t ∈ Iic (k : ℝ≥0), edist (z k t) (z (k + 1) t)) ≤
      (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := realigned_step_le x l μ hμ hμone hstate
  -- For `t ≤ T`, the realigned paths read the original ones before the time `⌈e⌉ T`.
  have hzC (T : ℝ≥0) (k : ℕ) (t : ℝ≥0) (ht : t ≤ T) : z k t ∈ C (⌈Real.exp 1⌉₊ * T) :=
    hxC k _ _ <| (apply_le_ceil_exp_mul ((OrderIso.logSlope_symm (μ k)).trans_le (hμone k)) t).trans
      (mul_le_mul_right ht _)
  -- The adjacent errors are summable, uniformly on bounded horizons. This is EK (5.27), following
  -- random-trees-lean's `controlled_sequence_converges`.
  obtain ⟨y, -, hy⟩ := exists_tendstoLocallyUniformly_of_edist_le_of_tsum_ne_top
    (fun t ↦ hC (⌈Real.exp 1⌉₊ * t)) (fun k t ↦ hzC t k t le_rfl) hsum fun T ↦
      ⟨Iic (T + 1), Iic_mem_nhds (lt_add_one T), by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (T + 1)] with k hk t ht
        exact (le_iSup₂ (f := fun s (_ : s ∈ Iic (k : ℝ≥0)) ↦ edist (z k s) (z (k + 1) s)) t
          (ht.trans hk)).trans (hz k)⟩
  exact exists_tendsto_of_realigned x μ hμzero y hy fun T ↦
    ⟨_, (hC (⌈Real.exp 1⌉₊ * T)).closure, fun t ht ↦ mem_closure_of_tendsto
      (hy.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t))
      (Eventually.of_forall fun k ↦ hzC T k t ht)⟩

/-- **Completeness of closed sets of paths.** A J1-closed set of paths whose values on each
`[0, T]` stay in a complete subset of the state space is complete for the extended pseudometric
`j1EDist`. The state space itself need not be complete. -/
theorem _root_.IsClosed.isComplete_j1PseudoEMetricSpace [PseudoEMetricSpace E]
    {S : Set (Cadlag E)} (hS : IsClosed S)
    (h : ∀ T, ∃ C : Set E, IsComplete C ∧ ∀ x ∈ S, ∀ t ≤ T, x t ∈ C) :
    @IsComplete (Cadlag E) (j1PseudoEMetricSpace (E := E)).toUniformSpace S := by
  let := j1PseudoEMetricSpace (E := E)
  choose C hC hSC using h
  choose δ hδ hmatch using fun k ↦
    exists_pos_forall_j1EDist_lt_exists_logSlope_lt_iSup_edist_le (E := E)
    ((⌈Real.exp 1⌉₊ * k : ℕ) : ℝ≥0)
    (ε := (2 : ℝ≥0∞)⁻¹ ^ (k + 1))
    (ENNReal.pow_pos (ENNReal.inv_pos.2 (by norm_num)) _)
  rw [← completeSpace_coe_iff_isComplete]
  apply EMetric.complete_of_convergent_controlled_sequences δ hδ
  intro x hx
  obtain ⟨y, hy⟩ := exists_tendsto_of_controlled hC (fun k ↦ (x k : Cadlag E))
    (fun k T ↦ hSC T _ (x k).property) fun k ↦ hmatch k (x (k + 1)) (x k) (by
      simpa only [Subtype.edist_eq, edist_j1PseudoEMetricSpace] using
        hx k (k + 1) k (Nat.le_succ k) le_rfl)
  exact ⟨⟨y, hS.mem_of_tendsto hy (Eventually.of_forall fun k ↦ (x k).property)⟩,
    tendsto_subtype_rng.2 hy⟩

/-- The J1 extended pseudometric `j1EDist` is complete when the state space is complete. -/
theorem completeSpace_j1PseudoEMetricSpace [PseudoEMetricSpace E] [CompleteSpace E] :
    @CompleteSpace (Cadlag E) (j1PseudoEMetricSpace (E := E)).toUniformSpace := by
  let := j1PseudoEMetricSpace (E := E)
  exact completeSpace_of_isComplete_univ <| isClosed_univ.isComplete_j1PseudoEMetricSpace
    fun _ ↦ ⟨univ, completeSpace_iff_isComplete_univ.1 inferInstance, by simp⟩

/-- Every `j1EDist`-Cauchy sequence of càdlàg paths in a complete state space converges for
`j1EDist`. -/
-- EK, Theorem 5.6, p. 121.
theorem exists_tendsto_j1EDist_of_cauchy [PseudoEMetricSpace E] [CompleteSpace E]
    {x : ℕ → Cadlag E}
    (hx : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, j1EDist (x m) (x n) < ε) :
    ∃ y, Tendsto (fun n ↦ j1EDist (x n) y) atTop (𝓝 0) := by
  let := j1PseudoEMetricSpace (E := E)
  let := completeSpace_j1PseudoEMetricSpace (E := E)
  have hc : CauchySeq x := EMetric.cauchySeq_iff.2 (by
    simpa only [edist_j1PseudoEMetricSpace] using hx)
  obtain ⟨y, hy⟩ := CompleteSpace.complete hc
  exact ⟨y, tendsto_iff_j1EDist_tendsto_zero.1 hy⟩

/-- For a completely metrizable state space, the J1 topology on half-line càdlàg paths is completely
metrizable. The extended distance of the state space need not be complete. -/
instance isCompletelyMetrizableSpace [PseudoEMetricSpace E] [IsCompletelyMetrizableSpace E] :
    IsCompletelyMetrizableSpace (Cadlag E) := by
  -- Replace the distance of `E` by a complete one; this does not change the J1 topology.
  have key {F : Type _} [EMetricSpace F] [CompleteSpace F] (e : E ≃ₜ F) :
      IsCompletelyMetrizableSpace (Cadlag E) := by
    have : IsCompletelyMetrizableSpace (Cadlag F) :=
      @IsCompletelyMetrizableSpace.of_completeSpace_metrizable
        (Cadlag F) (j1PseudoEMetricSpace (E := F)).toUniformSpace
        completeSpace_j1PseudoEMetricSpace _ _
    exact e.cadlagMap.isClosedEmbedding.IsCompletelyMetrizableSpace
  let m := upgradeIsCompletelyMetrizable E
  exact @key E m.toMetricSpace.toEMetricSpace m.toCompleteSpace (Homeomorph.refl E)

/-- The half-line J1 space is Polish for a Polish state space
(Ethier–Kurtz, Theorem 5.6, p. 121, for a complete separable metric space; Billingsley,
Theorem 16.3, p. 170, for real-valued paths). The extended distance of the state space need not be
complete.

Instance search finds `PolishSpace (Cadlag E)` under these assumptions, so this theorem need not
be applied by hand. -/
theorem polishSpace [PseudoEMetricSpace E] [PolishSpace E] : PolishSpace (Cadlag E) := by
  infer_instance

end TauCeti.Cadlag
