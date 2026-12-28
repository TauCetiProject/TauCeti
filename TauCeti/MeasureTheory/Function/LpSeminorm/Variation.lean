/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Topology.Algebra.InfiniteSum.Cumulative

/-!
# Sequences of functions whose variation lies in `Lᵖ`

The variation of a sequence `f` of functions with values in a normed group is the function
`V = ∑ₙ ‖f (n + 1) - f n‖` with values in `[0, ∞]`. If the values are in a complete space and `V`
has finite `Lᵖ` seminorm for one exponent `0 < p < ∞`, then `f n` converges almost everywhere,
because almost every path has finite length, and also in `Lᵖ`, because the distance from `f n` to
the limit is dominated by `V`. For `1 ≤ p` the assumption on `V` is implied by summability of the
`Lᵖ` seminorms of the increments, the hypothesis of the Riesz–Fischer theorem. At `p = ∞`
convergence in norm can fail: the partial sums of the indicators of infinitely many disjoint sets
of positive measure have variation at most `1`, and any two of them are at distance one.

For a sequence indexed by `ℤ`, the variation over all of `ℤ` is controlled by the variations up
to each time `n`. This is monotone convergence, stated here for the `Lᵖ` seminorm of a monotone
family over a directed order and for series over the integers.

## Main results

* `TauCeti.eLpNorm_iSup_eq_iSup_eLpNorm_of_monotone`: monotone convergence for the `Lᵖ` seminorm of
  a monotone family of functions with values in `[0, ∞]`, indexed by a directed order.
* `TauCeti.eLpNorm_add_tsum_int_eq_iSup`: the `Lᵖ` seminorm of `a + ∑_{j ∈ ℤ} d j` is the supremum
  over `n` of those of `a + ∑_{j ≤ n} d j`.
* `TauCeti.exists_ae_tendsto_and_tendsto_eLpNorm_of_eLpNorm_tsum_ne_top`: a sequence whose
  variation lies in `Lᵖ`, `0 < p < ∞`, converges almost everywhere and in `Lᵖ`.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TauCeti

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}

/-- **Monotone convergence for the `Lᵖ` seminorm along a directed order.** For a monotone family of
almost everywhere measurable functions with values in `[0, ∞]`, indexed by a directed order whose
filter `atTop` is countably generated, the `Lᵖ` seminorm of the supremum is the supremum of the
`Lᵖ` seminorms. The index need not be countable. -/
theorem eLpNorm_iSup_eq_iSup_eLpNorm_of_monotone {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [(atTop : Filter ι).IsCountablyGenerated] {f : ι → α → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) μ)
    (hmono : ∀ x, Monotone fun i ↦ f i x) :
    eLpNorm (fun x ↦ ⨆ i, f i x) p μ = ⨆ i, eLpNorm (f i) p μ := by
  have h (i : ι) (x : α) : ⨆ j ≤ i, f j x = f i x :=
    le_antisymm (iSup₂_le fun _ hj ↦ hmono x hj) (le_iSup₂ (f := fun j _ ↦ f j x) i le_rfl)
  rw [eLpNorm_iSup_eq_iSup_eLpNorm_biSup_le fun i ↦ by simpa only [h] using hf i]
  simp only [h]

/-- **Monotone convergence for a series over the integers.** For almost everywhere measurable
functions with values in `[0, ∞]`, the `Lᵖ` seminorm of `a + ∑_{j ∈ ℤ} d j` is the supremum over
`n` of the `Lᵖ` seminorms of `a + ∑_{j ≤ n} d j`. The sum over `j ≤ n` is written with
`j = n - k`, `k : ℕ`. -/
theorem eLpNorm_add_tsum_int_eq_iSup {a : α → ℝ≥0∞} {d : ℤ → α → ℝ≥0∞} (ha : AEMeasurable a μ)
    (hd : ∀ j, AEMeasurable (d j) μ) :
    eLpNorm (fun x ↦ a x + ∑' j, d j x) p μ =
      ⨆ n : ℤ, eLpNorm (fun x ↦ a x + ∑' k : ℕ, d (n - k) x) p μ := by
  have hsum (n : ℤ) (x : α) : ∑' k : ℕ, d (n - k) x = ∑' j : Set.Iic n, d j x :=
    (tsum_subtype_int_le (fun j ↦ d j x) n).symm
  have htot (x : α) : ∑' j, d j x = ⨆ n : ℤ, ∑' k : ℕ, d (n - k) x := by
    rw [← tsum_univ fun j ↦ d j x, isLowerSet_univ.tsum_eq_iSup_tsum_Iic fun j ↦ d j x]
    simp only [Set.mem_univ, iSup_pos, hsum]
  simp only [htot, ENNReal.add_iSup]
  refine eLpNorm_iSup_eq_iSup_eLpNorm_of_monotone (f := fun n x ↦ a x + ∑' k : ℕ, d (n - k) x)
    (fun n ↦ ha.add (AEMeasurable.tsum fun k ↦ hd (n - k))) fun x i j hij ↦ ?_
  simp only [hsum]
  gcongr
  exact tsum_mono_subtype (fun j ↦ d j x) (Set.Iic_subset_Iic.2 hij)

/-- **Sequences whose variation lies in `Lᵖ` converge.** Let `f n` be almost everywhere strongly
measurable functions with values in a complete normed group, and let `0 < p < ∞`. If the variation
`∑ₙ ‖f (n + 1) - f n‖` has finite `Lᵖ` seminorm, then `f n` converges to a function `g` almost
everywhere and in `Lᵖ`. The functions `f n` need not lie in `Lᵖ`; the differences `f n - g` do. -/
theorem exists_ae_tendsto_and_tendsto_eLpNorm_of_eLpNorm_tsum_ne_top {E : Type*}
    [SeminormedAddCommGroup E] [CompleteSpace E] {f : ℕ → α → E} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hV : eLpNorm (fun x ↦ ∑' n, ‖f (n + 1) x - f n x‖ₑ) p μ ≠ ∞) :
    ∃ g : α → E, (∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) ∧
      (∀ n, MemLp (f n - g) p μ) ∧ Tendsto (fun n ↦ eLpNorm (f n - g) p μ) atTop (𝓝 0) := by
  have hedist (x : α) (n : ℕ) : edist (f n x) (f n.succ x) ≤ ‖f (n + 1) x - f n x‖ₑ := by
    rw [edist_comm, eDist_eq_eNorm_sub]
  -- Almost every path has finite length, hence a limit.
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (limUnder atTop fun n ↦ f n x)) := by
    filter_upwards [ae_lt_top_of_eLpNorm_ne_top hp0 hV] with x hx
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
      (cauchySeq_of_edist_le_of_tsum_ne_top _ (hedist x) hx.ne))
  -- The distance to the limit is dominated by the variation.
  have hle : ∀ᵐ x ∂μ, ∀ n, ‖f n x - limUnder atTop fun n ↦ f n x‖ₑ ≤
      ∑' n, ‖f (n + 1) x - f n x‖ₑ := by
    filter_upwards [hlim] with x hx n
    rw [← eDist_eq_eNorm_sub]
    exact (edist_le_tsum_of_edist_le_of_tendsto _ (hedist x) hx n).trans
      (tsum_comp_le_tsum_of_injective (add_right_injective n) fun k ↦ ‖f (k + 1) x - f k x‖ₑ)
  have hVp : MemLp (fun x ↦ ∑' n, ‖f (n + 1) x - f n x‖ₑ) p μ :=
    (memLp_iff_eLpNorm_of_ne_zero hp0).2 hV.lt_top
  refine ⟨_, hlim, fun n ↦ hVp.mono'_eNorm
    ((hf n).sub (aestronglyMeasurable_of_tendsto_ae atTop hf hlim)) (hle.mono fun x hx ↦ hx n),
    tendsto_eLpNorm_sub_of_ae_tendsto hp (.of_forall hf) hVp (C := 1)
      (.of_forall fun n ↦ hle.mono fun x hx ↦ by simpa using hx n) hlim⟩

end TauCeti
