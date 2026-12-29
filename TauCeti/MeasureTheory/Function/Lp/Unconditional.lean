/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpHolder
public import TauCeti.Analysis.Normed.Module.BoundedCoefficients
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.Normed.Operator.Mul
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Unconditionally convergent series with random scalar multipliers

If `∑ i, v i` converges unconditionally in a real or complex Banach space, and scalar
functions `a i` are dominated in absolute value by a common `Lᵖ` function, then
`∑ i, a i • v i` converges unconditionally in Bochner `Lᵖ`, for `1 ≤ p ≤ ∞`.
Here multiplication by a fixed vector uses Mathlib's rank-one operator and `compLp`.

The finite-tail estimate is uniform over all scalar coefficients under the same majorant.
Consequently no independence of the multipliers, countability of the index set, or
finiteness of the measure is required. In particular this applies to random signs on a
probability space and to the randomized series of an unconditional projection decomposition.

For absolutely summable vector coefficients, a uniform bound on the scalar `Lᵖ` norms alone
suffices. The resulting synthesis operator on vector-valued `ℓ¹` has norm at most this bound
(`TauCeti.exists_lpOne_synthesis`).

An existing unconditional expansion in nonzero scalar coordinates has countable vector
coefficient support, over any nontrivially normed field.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Section 4.1, pp. 277–280.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.3, pp. 26–28.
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
  filter_upwards [Lp.coeFn_sum_toSpanSingleton_compLp s a v,
    (eventually_all_finset s).2 ha] with ω hsum hbound
  rw [hsum]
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

namespace TauCeti

variable {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure Ω}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ι → Lp 𝕜 p μ}

/-- An unconditional expansion in nonzero scalar coordinates has only countably many nonzero
vector coefficients. Independence and centering are not required for this assertion. -/
theorem countable_support_of_summable_compLp_toSpanSingleton
    (ha : ∀ i, a i ≠ 0) {x : ι → E}
    (h : Summable fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)) :
    (Function.support x).Countable := by
  have hs := h.countable_support
  apply hs.mono
  intro i hi hzero
  have hn := congrArg norm hzero
  simp [ha i, Function.mem_support.mp hi] at hn

/-- A uniformly bounded family of scalar `Lᵖ` classes synthesizes absolutely summable
vector coefficients into Bochner `Lᵖ`. The operator norm is at most the uniform bound.
The measure and index set are arbitrary, and the exponent may be infinity. -/
theorem exists_lpOne_synthesis [CompleteSpace E] {D : ℝ≥0} (ha : ∀ i, ‖a i‖₊ ≤ D) :
    ∃ S : lp (fun _ : ι ↦ E) 1 →L[𝕜] Lp E p μ, ‖S‖₊ ≤ D ∧
      ∀ x, HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)) (S x) := by
  let T (i : ι) : E →L[𝕜] Lp E p μ :=
    ((ContinuousLinearMap.lsmul 𝕜 𝕜).flip.compLpL₂ p μ).flip (a i)
  have hbound (i : ι) : ‖T i‖ ≤ D := by
    refine (T i).opNorm_le_bound D.coe_nonneg fun v ↦ ?_
    simp only [T, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compLpL₂_apply_apply,
      ContinuousLinearMap.lsmul_flip_apply, Lp.norm_toSpanSingleton_compLp]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha i) (norm_nonneg v)
  let A := lp.mapCLM 1 T D.coe_nonneg hbound
  refine ⟨(lp.tsumCLM 𝕜 ι (Lp E p μ)).comp A, ?_, fun x ↦ ?_⟩
  · rw [← NNReal.coe_le_coe, coe_nnNorm]
    refine (ContinuousLinearMap.opNorm_comp_le ..).trans ?_
    exact (mul_le_mul lp.norm_tsumCLM_le (lp.norm_mapCLM_le 1 T D.coe_nonneg hbound)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [ContinuousLinearMap.comp_apply, lp.tsumCLM_apply]
    refine (A x).memℓp.summable_of_one.hasSum.congr_fun fun i ↦ ?_
    simp [A, T]

end TauCeti
