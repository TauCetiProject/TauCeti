/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.BoundedCoefficients
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Dominated random multipliers of unconditionally convergent series

If `∑ i, v i` converges unconditionally in a real or complex Banach space, and scalar
functions `a i` are dominated in absolute value by a common `Lᵖ` function, then
`∑ i, a i • v i` converges unconditionally in Bochner `Lᵖ`, for `1 ≤ p ≤ ∞`.
Here multiplication by a fixed vector uses Mathlib's rank-one operator and `compLp`.

The finite-tail estimate is uniform over all scalar coefficients under the same majorant.
Consequently no independence of the multipliers, countability of the index set, or
finiteness of the measure is required. In particular this applies to random signs on a
probability space and to the randomized series of an unconditional projection decomposition.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Section 4.1, pp. 277–280.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Finset

variable {ι Ω 𝕜 E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
  [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A bound on every deterministic subsum and a common `Lᵖ` majorant bound a finite sum of
random scalar multiples. -/
theorem norm_sum_compLp_toSpanSingleton_le (s : Finset ι) (v : ι → E) (a : ι → Lp 𝕜 p μ)
    (G : Lp ℝ p μ) {C : ℝ} (hC : ∀ t ⊆ s, ‖∑ i ∈ t, v i‖ ≤ C)
    (ha : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖a i ω‖ ≤ ‖G ω‖) :
    ‖∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton 𝕜 (v i)).compLp (a i)‖ ≤ 4 * C * ‖G‖ := by
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := G) (c := 4 * C) ?_).trans_eq (by ring)
  filter_upwards [Lp.coeFn_fun_finsetSum s fun i ↦
    (ContinuousLinearMap.toSpanSingleton 𝕜 (v i)).compLp (a i),
    (eventually_all_finset s).2 fun i _ ↦
      (ContinuousLinearMap.toSpanSingleton 𝕜 (v i)).coeFn_compLp (a i),
    (eventually_all_finset s).2 ha] with ω hsum hterm hbound
  rw [hsum]
  have heq : (∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton 𝕜 (v i)).compLp (a i) ω) =
      ∑ i ∈ s, a i ω • v i :=
    Finset.sum_congr rfl fun i hi ↦ by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply] using hterm i hi
  rw [heq]
  exact (TauCeti.norm_sum_smul_le_four_mul hC (norm_nonneg (G ω)) hbound).trans_eq (by ring)

end Finset

/-- Uniform domination of scalar functions by an `Lᵖ` function preserves Cauchy finite
partial sums when the scalars multiply a deterministic vector family. -/
theorem CauchySeq.finset_sum_compLp_toSpanSingleton_of_dominated
    {ι Ω 𝕜 E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fact (1 ≤ p)]
    {v : ι → E} (hv : CauchySeq fun s : Finset ι ↦ ∑ i ∈ s, v i)
    (a : ι → Lp 𝕜 p μ) {G : Lp ℝ p μ}
    (ha : ∀ i, ∀ᵐ ω ∂μ, ‖a i ω‖ ≤ ‖G ω‖) :
    CauchySeq fun s : Finset ι ↦
      ∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton 𝕜 (v i)).compLp (a i) := by
  refine cauchySeq_finset_iff_vanishing_norm.2 fun ε hε ↦ ?_
  obtain ⟨s, hs⟩ := cauchySeq_finset_iff_vanishing_norm.1 hv
    (ε / (4 * (‖G‖ + 1))) (by positivity)
  refine ⟨s, fun t ht ↦ ?_⟩
  calc
    ‖∑ i ∈ t, (ContinuousLinearMap.toSpanSingleton 𝕜 (v i)).compLp (a i)‖ ≤
        4 * (ε / (4 * (‖G‖ + 1))) * ‖G‖ :=
      t.norm_sum_compLp_toSpanSingleton_le v a G
        (fun u hu ↦ (hs u (ht.mono_left hu)).le) (fun i _ ↦ ha i)
    _ = ε * (‖G‖ / (‖G‖ + 1)) := by field_simp
    _ < ε * 1 := by
      gcongr
      exact (div_lt_one (by positivity)).2 (lt_add_one _)
    _ = ε := mul_one ε

/-- Dominated random scalar multipliers preserve unconditional convergence in Bochner `Lᵖ`.
This includes `p = ∞` and arbitrary index and measure spaces. -/
theorem Summable.compLp_toSpanSingleton_of_dominated
    {ι Ω 𝕜 E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [Fact (1 ≤ p)]
    {v : ι → E} (hv : Summable v) (a : ι → Lp 𝕜 p μ) {G : Lp ℝ p μ}
    (ha : ∀ i, ∀ᵐ ω ∂μ, ‖a i ω‖ ≤ ‖G ω‖) :
    Summable fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (v i)).compLp (a i) :=
  summable_iff_cauchySeq_finset.2
    ((summable_iff_cauchySeq_finset.1 hv).finset_sum_compLp_toSpanSingleton_of_dominated a ha)
