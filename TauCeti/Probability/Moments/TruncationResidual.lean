/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.CenteredTruncation
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import TauCeti.Analysis.SpecificLimits.NormalizedSum

/-!
# Partial sums of truncation residuals

Let `X k` be identically distributed random vectors with a finite second moment, and
truncate the `k`-th of them at a level `r k` by `TauCeti.Probability.centeredTruncation`. The
residual `X k - E[X k] - centeredTruncation (X k) P (r k)` is the recentred part of `X k` above
the level. This file shows that, almost surely, the partial sums of the residuals are
negligible against a scale `d n`, provided that the reciprocal scale is controlled by the
growth of the levels: `(d (k + 1))⁻¹ ≤ A * (r (k + 1) - r k)` from some index on.

The argument needs no independence. By that hypothesis the series
`∑ k, (d k)⁻¹ * E[‖X 0‖; ‖X 0‖ > r k]` is at most `E[‖X 0‖ * (C + A * ‖X 0‖)]`, which is
finite. Since the residual's mean norm is at most twice the tail integral, the series
`∑ k, ‖residual k‖ / d k` converges almost surely, and the partial sums are then `o(d n)` by
the absolutely convergent case of Kronecker's lemma,
`TauCeti.tendsto_inv_smul_sum_range_of_summable_norm_div`.

In the Hartman–Wintner law of the iterated logarithm, with levels `η * √(k / log (log k))` and
scale `√(n * log (log n))`, this disposes of the unbounded parts of the summands, leaving
bounded truncated variables.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th ed. (2019), §2.5 (truncation and
  Kronecker's lemma in the strong law) and §8.5.
* P. Hartman and A. Wintner, *On the law of the iterated logarithm*, American Journal of
  Mathematics 63 (1941).
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal ENNReal

namespace TauCeti.Probability

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E]

/-- If `(d (k + 1))⁻¹ ≤ A * (r (k + 1) - r k)` from the index `N` on, with `A ≥ 0` and `d ≥ 0`,
then the tail integrals `E[‖Y‖; ‖Y‖ > r k]` of a square-integrable `Y`, weighted by
`(d k)⁻¹`, are summable. -/
private theorem summable_inv_mul_integral_indicator_norm {Y : Ω → E} (hY : MemLp Y 2 P)
    {r : ℕ → ℝ≥0} {d : ℕ → ℝ} (hd0 : ∀ k, 0 ≤ d k) {A : ℝ} {N : ℕ} (hA : 0 ≤ A)
    (hrd : ∀ k ≥ N, (d (k + 1))⁻¹ ≤ A * (r (k + 1) - r k)) :
    Summable fun k ↦ (d k)⁻¹ * ∫ ω, {y | (r k : ℝ) < ‖Y y‖}.indicator (fun y ↦ ‖Y y‖) ω ∂P := by
  set g : ℕ → Ω → ℝ := fun k ↦ {y | (r k : ℝ) < ‖Y y‖}.indicator fun y ↦ ‖Y y‖
  have hY1 : Integrable Y P := hY.integrable one_le_two
  have hg0 (k : ℕ) (ω : Ω) : 0 ≤ g k ω := Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) ω
  have hgint (k : ℕ) : Integrable (g k) P := hY1.norm.indicator₀
    (nullMeasurableSet_lt aemeasurable_const hY1.norm.aemeasurable)
  have hginv (k : ℕ) (ω : Ω) : (d k)⁻¹ * g k ω =
      ‖Y ω‖ * {k | (r k : ℝ) < ‖Y ω‖}.indicator (fun k ↦ (d k)⁻¹) k := by
    simp only [g, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> ring
  set H : ℝ := ∑ k ∈ range (N + 1), |(d k)⁻¹|
  have hbound : Integrable (fun ω ↦ ‖Y ω‖ * (H + A * ‖Y ω‖)) P := by
    have h2 : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P := hY.integrable_norm_pow two_ne_zero
    refine ((hY1.norm.mul_const H).add (h2.const_mul A)).congr (.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply]
    ring
  refine summable_of_sum_range_le (c := ∫ ω, ‖Y ω‖ * (H + A * ‖Y ω‖) ∂P)
    (fun k ↦ mul_nonneg (inv_nonneg.mpr (hd0 k)) (integral_nonneg (hg0 k))) fun n ↦ ?_
  calc ∑ k ∈ range n, (d k)⁻¹ * ∫ ω, g k ω ∂P
      = ∫ ω, ∑ k ∈ range n, (d k)⁻¹ * g k ω ∂P := by
        rw [integral_finsetSum _ fun k _ ↦ (hgint k).const_mul _]
        simp only [integral_const_mul]
    _ ≤ ∫ ω, ‖Y ω‖ * (H + A * ‖Y ω‖) ∂P := by
        refine integral_mono_of_nonneg (.of_forall fun ω ↦ sum_nonneg fun k _ ↦
          mul_nonneg (inv_nonneg.mpr (hd0 k)) (hg0 k ω)) hbound (.of_forall fun ω ↦ ?_)
        simp only [hginv, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (TauCeti.sum_range_indicator_lt_le hA hrd
          (r N).coe_nonneg (norm_nonneg _) n) (norm_nonneg _)

variable [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The case of a nonnegative scale, which the general statement reduces to. -/
private theorem ae_tendsto_inv_smul_sum_residual_of_nonneg {X : ℕ → Ω → E}
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX : MemLp (X 0) 2 P) {r : ℕ → ℝ≥0}
    {d : ℕ → ℝ} (hd0 : ∀ k, 0 ≤ d k) (hd : Monotone d) (hd_top : Tendsto d atTop atTop)
    {A : ℝ} {N : ℕ} (hA : 0 ≤ A) (hrd : ∀ k ≥ N, (d (k + 1))⁻¹ ≤ A * (r (k + 1) - r k)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (d n)⁻¹ • ∑ k ∈ range n,
      (X k ω - ∫ y, X k y ∂P - centeredTruncation (X k) P (r k) ω)) atTop (𝓝 0) := by
  set D : ℕ → Ω → E := fun k ω ↦ X k ω - ∫ y, X k y ∂P - centeredTruncation (X k) P (r k) ω
  have hint (k : ℕ) : Integrable (X k) P :=
    (hident k).integrable_iff.mpr (hX.integrable one_le_two)
  have hDint (k : ℕ) : Integrable (D k) P := ((hint k).sub (integrable_const _)).sub
    (((hint k).aestronglyMeasurable.memLp_centeredTruncation (r k)).integrable one_le_two)
  -- The mean size of each residual is at most twice the tail integral of `X 0`.
  have hDg (k : ℕ) : ∫ ω, ‖D k ω‖ ∂P ≤
      2 * ∫ ω, {y | (r k : ℝ) < ‖X 0 y‖}.indicator (fun y ↦ ‖X 0 y‖) ω ∂P := by
    have hφ : Measurable fun x : E ↦ {x : E | (r k : ℝ) < ‖x‖}.indicator (fun x ↦ ‖x‖) x :=
      measurable_norm.indicator (measurableSet_lt measurable_const measurable_norm)
    refine ((hint k).integral_norm_sub_integral_sub_centeredTruncation_le (r k)).trans_eq ?_
    exact congrArg (2 * ·) ((hident k).comp hφ).integral_eq
  -- Hence the weighted residuals have summable `L¹` norms, so they are almost surely summable.
  have hL1 : Summable fun k ↦ ∫ ω, ‖(d k)⁻¹ • D k ω‖ ∂P := by
    refine ((summable_inv_mul_integral_indicator_norm hX hd0 hA hrd).mul_left 2).of_nonneg_of_le
      (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hd0 k)), integral_const_mul]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hDg k) (inv_nonneg.mpr (hd0 k))
  have htsum : ∑' k, eLpNorm (fun ω ↦ (d k)⁻¹ • D k ω) 1 P ≠ ∞ := by
    have he (k : ℕ) : eLpNorm (fun ω ↦ (d k)⁻¹ • D k ω) 1 P =
        ENNReal.ofReal (∫ ω, ‖(d k)⁻¹ • D k ω‖ ∂P) := by
      have hk : Integrable (fun ω ↦ (d k)⁻¹ • D k ω) P := (hDint k).smul (d k)⁻¹
      rw [eLpNorm_one_eq_lintegral_eNorm hk.aestronglyMeasurable]
      exact (ofReal_integral_norm_eq_lintegral_eNorm hk).symm
    simp only [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hL1]
    exact ENNReal.ofReal_ne_top
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl htsum] with ω hω
  refine TauCeti.tendsto_inv_smul_sum_range_of_summable_norm_div hd hd_top (hω.congr fun k ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hd0 k)), inv_mul_eq_div]

/-- **Truncation residuals are negligible.** Let `X k` be identically distributed with
`E[‖X 0‖ ^ 2] < ∞`, and truncate `X k` at the level `r k`. If the scale `d` is monotone and
tends to infinity, and from some index on `(d (k + 1))⁻¹ ≤ A * (r (k + 1) - r k)` with `A ≥ 0`,
then almost surely
`(d n)⁻¹ • ∑ k < n, (X k - E[X k] - centeredTruncation (X k) P (r k)) → 0`.
No independence is assumed. -/
theorem ae_tendsto_inv_smul_sum_sub_integral_sub_centeredTruncation {X : ℕ → Ω → E}
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX : MemLp (X 0) 2 P) {r : ℕ → ℝ≥0}
    {d : ℕ → ℝ} (hd : Monotone d) (hd_top : Tendsto d atTop atTop) {A : ℝ} {N : ℕ}
    (hA : 0 ≤ A) (hrd : ∀ k ≥ N, (d (k + 1))⁻¹ ≤ A * (r (k + 1) - r k)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (d n)⁻¹ • ∑ k ∈ range n,
      (X k ω - ∫ y, X k y ∂P - centeredTruncation (X k) P (r k) ω)) atTop (𝓝 0) := by
  -- Replace `d` by `max d 0`, which agrees with `d` from the index `M` on.
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hd_top.eventually_gt_atTop 0)
  have hd' : ∀ k ≥ M, max (d k) 0 = d k := fun k hk ↦ max_eq_left (hM k hk).le
  have hmain := ae_tendsto_inv_smul_sum_residual_of_nonneg hident hX
    (d := fun k ↦ max (d k) 0) (fun _ ↦ le_max_right _ _) (hd.sup monotone_const)
    (tendsto_atTop_mono (fun _ ↦ le_max_left _ _) hd_top) (N := max N M) hA
    fun k hk ↦ by
      rw [hd' (k + 1) (by omega)]
      exact hrd k (le_of_max_le_left hk)
  filter_upwards [hmain] with ω hω
  refine hω.congr' ?_
  filter_upwards [eventually_ge_atTop M] with n hn
  rw [hd' n hn]

end TauCeti.Probability
