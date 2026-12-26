/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.Topology.EMetricSpace.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Basic.ENNReal.Inv

/-!
# Almost everywhere uniform Cauchy sequences from maximal tail estimates

Let `f n i x` be a sequence (or, more generally, a net indexed by a preorder) of families of
functions with values in a pseudo-extended-metric space. If, for every `δ > 0`, the outer measure
of the set of points where the maximal tail `⨆ n ≥ m, ⨆ i ∈ s, edist (f n i x) (f m i x)` exceeds
`δ` tends to `0` as `m → ∞`, then for almost every `x` the sequence `n ↦ f n · x` is uniformly
Cauchy on `s` (`TauCeti.MeasureTheory.ae_uniformCauchySeqOn_of_tendsto_measure`).

The point is that the maximal tail controls all later oscillations at once, so the set of points
where the maximal tail never drops to `δ` or below lies inside every exceedance set and is
therefore null. No subsequence, Borel–Cantelli argument or measurability is needed: the statement
is about outer measures. This is how a maximal inequality for an approximating sequence, such as
Doob's inequality for a sequence of martingales, is turned into almost sure uniform convergence of
the whole sequence; with `i` the time variable it gives uniform convergence of processes on a time
set `s`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology Uniformity

namespace TauCeti.MeasureTheory

variable {α ι κ E F : Type*} [FunLike F (Set α) ℝ≥0∞] [OuterMeasureClass F α] {μ : F}
  [PseudoEMetricSpace E]

/-- **Almost everywhere uniform Cauchy sequences from maximal tail estimates.** If for every finite
`δ > 0` the outer measure of the set where the maximal tail
`⨆ n ≥ m, ⨆ i ∈ s, edist (f n i x) (f m i x)` exceeds `δ` tends to `0` as `m → ∞`, then for almost
every `x` the sequence `n ↦ f n · x` is uniformly Cauchy on `s`. The index `n` ranges over any
preorder `κ` whose filter `atTop` is nontrivial. -/
theorem ae_uniformCauchySeqOn_of_tendsto_measure [Preorder κ] [(atTop : Filter κ).NeBot]
    {f : κ → ι → α → E} {s : Set ι}
    (h : ∀ δ : ℝ≥0∞, 0 < δ → δ ≠ ∞ → Tendsto (fun m ↦
      μ {x | δ < ⨆ n ≥ m, ⨆ i ∈ s, edist (f n i x) (f m i x)}) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, UniformCauchySeqOn (fun n i ↦ f n i x) atTop s := by
  -- For each `k`, the points whose maximal tails never drop to `(k + 1)⁻¹` lie in every
  -- exceedance set, so they form a null set.
  have hnull (k : ℕ) : ∀ᵐ x ∂μ, ∃ m,
      ⨆ n ≥ m, ⨆ i ∈ s, edist (f n i x) (f m i x) ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    have hδ := h ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _))
      (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 k.succ_ne_zero))
    have hB : μ {x | ∀ m, ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ <
        ⨆ n ≥ m, ⨆ i ∈ s, edist (f n i x) (f m i x)} = 0 :=
      nonpos_iff_eq_zero.1 <| ge_of_tendsto' hδ fun m ↦ measure_mono fun x hx ↦ hx m
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hB] with x hx
    simpa only [mem_ofPred_eq, not_forall, not_lt] using hx
  filter_upwards [ae_all_iff.2 hnull] with x hx u hu
  obtain ⟨ε, hε, hεu⟩ := mem_uniformity_edist.1 hu
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (ENNReal.half_pos hε.ne').ne'
  obtain ⟨m, hm⟩ := hx k
  -- Beyond `m`, every value is within `ε / 2` of the value at `m`, uniformly on `s`.
  have hclose {n : κ} (hn : m ≤ n) {i : ι} (hi : i ∈ s) : edist (f n i x) (f m i x) < ε / 2 :=
    ((le_iSup₂_of_le (f := fun n (_ : n ≥ m) ↦ ⨆ i ∈ s, edist (f n i x) (f m i x)) n hn
      (le_iSup₂ (f := fun i (_ : i ∈ s) ↦ edist (f n i x) (f m i x)) i hi)).trans hm).trans_lt <|
      (ENNReal.inv_le_inv.2 (Nat.cast_le.2 k.le_succ)).trans_lt hk
  filter_upwards [(eventually_ge_atTop m).prod_mk (eventually_ge_atTop m)] with p hp i hi
  refine hεu ?_
  calc edist (f p.1 i x) (f p.2 i x) ≤ edist (f p.1 i x) (f m i x) + edist (f m i x) (f p.2 i x) :=
        edist_triangle _ _ _
    _ < ε / 2 + ε / 2 :=
        ENNReal.add_lt_add (hclose hp.1 hi) (by rw [edist_comm]; exact hclose hp.2 hi)
    _ = ε := ENNReal.add_halves ε

end TauCeti.MeasureTheory
