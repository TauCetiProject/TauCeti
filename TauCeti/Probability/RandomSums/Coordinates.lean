/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Independence.Centered
public import TauCeti.MeasureTheory.Function.Lp.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Uniqueness of independent centered coefficient expansions

An unconditional expansion in independent centered scalar `Lᵖ` coordinates has contractive
finite truncations. The norms of these truncations increase to the norm of the sum, and each
vector coefficient satisfies `‖a i‖ * ‖x i‖ ≤ ‖F‖`. When the scalar coordinates are nonzero,
the vector coefficients are unique and have countable support, even for an arbitrary index set.

These are the uniqueness and norm estimates for coordinate extraction in closed spans of
independent random sums. The exponent includes infinity, no symmetry is assumed, and the
vector space need not be complete when the sum is specified in advance.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.1, pp. 26–27.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure Ω}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ι → Lp 𝕜 p μ}

/-- Finite truncation norms of independent centered coefficient sums are monotone under
inclusion. Coordinates may vanish and the vector space may be incomplete. -/
theorem monotone_norm_sum_compLp_toSpanSingleton
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (hmean : ∀ i, ∫ ω, a i ω ∂μ = 0)
    (x : ι → E) :
    Monotone fun s : Finset ι ↦
      ‖∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)‖ := by
  classical
  have := hi.isProbabilityMeasure
  intro s t hst
  simp only [Lp.norm_def,
    eLpNorm_congr_ae (Lp.coeFn_sum_toSpanSingleton_compLp s a x),
    eLpNorm_congr_ae (Lp.coeFn_sum_toSpanSingleton_compLp t a x)]
  apply ENNReal.toReal_mono
  · exact (eLpNorm_congr_ae (Lp.coeFn_sum_toSpanSingleton_compLp t a x) ▸
      Lp.eLpNorm_ne_top (∑ i ∈ t, (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)))
  · exact (hi.restrict t).eLpNorm_finsetSum_smul_le_eLpNorm_finsetSum_smul_of_integral_eq_zero
      (fun i _ ↦ (Lp.memLp (a i)).integrable Fact.out) x (fun i _ _ ↦ hmean i) hst Fact.out

/-- Every finite truncation of an unconditional independent centered coefficient expansion
has norm at most the norm of its sum. -/
theorem norm_sum_compLp_toSpanSingleton_le_of_hasSum
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (hmean : ∀ i, ∫ ω, a i ω ∂μ = 0)
    {x : ι → E} {F : Lp E p μ}
    (hF : HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)) F)
    (s : Finset ι) :
    ‖∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)‖ ≤ ‖F‖ :=
  (hi.monotone_norm_sum_compLp_toSpanSingleton hmean x).ge_of_tendsto hF.norm s

/-- The norm of an unconditional independent centered coefficient expansion is the supremum
of its finite truncation norms. -/
theorem norm_eq_iSup_norm_sum_compLp_toSpanSingleton
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (hmean : ∀ i, ∫ ω, a i ω ∂μ = 0)
    {x : ι → E} {F : Lp E p μ}
    (hF : HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)) F) :
    ‖F‖ = ⨆ s : Finset ι,
      ‖∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)‖ := by
  exact (isLUB_of_tendsto_atTop
    (hi.monotone_norm_sum_compLp_toSpanSingleton hmean x) hF.norm).iSup_eq.symm

/-- Each coefficient in an unconditional independent centered expansion is bounded by the
norm of the sum, weighted by the norm of its scalar coordinate. -/
theorem norm_mul_norm_le_of_hasSum_compLp_toSpanSingleton
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (hmean : ∀ i, ∫ ω, a i ω ∂μ = 0)
    {x : ι → E} {F : Lp E p μ}
    (hF : HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)) F)
    (i : ι) : ‖a i‖ * ‖x i‖ ≤ ‖F‖ := by
  simpa using hi.norm_sum_compLp_toSpanSingleton_le_of_hasSum hmean hF {i}

/-- The coefficient difference between two unconditional independent centered expansions is
controlled by the distance between their sums, with weight equal to the scalar coordinate norm.
Thus coordinate extraction has operator norm at most `1 / ‖a i‖` when `a i ≠ 0`. -/
theorem norm_mul_norm_sub_le_of_hasSum_compLp_toSpanSingleton
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (hmean : ∀ i, ∫ ω, a i ω ∂μ = 0)
    {x y : ι → E} {F G : Lp E p μ}
    (hx : HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)) F)
    (hy : HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (y i)).compLp (a i)) G)
    (i : ι) : ‖a i‖ * ‖x i - y i‖ ≤ ‖F - G‖ := by
  have hsub (j : ι) : (ContinuousLinearMap.toSpanSingleton 𝕜 (x j - y j)).compLp (a j) =
      (ContinuousLinearMap.toSpanSingleton 𝕜 (x j)).compLp (a j) -
        (ContinuousLinearMap.toSpanSingleton 𝕜 (y j)).compLp (a j) := by
    rw [ContinuousLinearMap.toSpanSingleton_sub, sub_eq_add_neg,
      ← neg_one_smul 𝕜 (ContinuousLinearMap.toSpanSingleton 𝕜 (y j)),
      ContinuousLinearMap.add_compLp, ContinuousLinearMap.smul_compLp, neg_one_smul,
      sub_eq_add_neg]
  apply hi.norm_mul_norm_le_of_hasSum_compLp_toSpanSingleton hmean (x := fun j ↦ x j - y j)
  simpa only [hsub] using hx.sub hy

/-- Nonzero independent centered scalar coordinates give unique vector coefficients in an
unconditional `Lᵖ` expansion. The index set is arbitrary and completeness is unnecessary. -/
theorem eq_of_hasSum_compLp_toSpanSingleton
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (hmean : ∀ i, ∫ ω, a i ω ∂μ = 0)
    (ha : ∀ i, a i ≠ 0) {x y : ι → E} {F : Lp E p μ}
    (hx : HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)) F)
    (hy : HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (y i)).compLp (a i)) F) :
    x = y := by
  funext i
  have h := hi.norm_mul_norm_sub_le_of_hasSum_compLp_toSpanSingleton hmean hx hy i
  rw [sub_self, norm_zero] at h
  have hz : ‖x i - y i‖ = 0 := by
    nlinarith [norm_pos_iff.mpr (ha i), norm_nonneg (x i - y i)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

end ProbabilityTheory.iIndepFun

namespace TauCeti

variable {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure Ω}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ι → Lp 𝕜 p μ}

/-- An unconditional expansion in nonzero scalar coordinates has only countably many nonzero
vector coefficients. Independence and centering are not required for this assertion. -/
theorem countable_support_of_hasSum_compLp_toSpanSingleton
    (ha : ∀ i, a i ≠ 0) {x : ι → E} {F : Lp E p μ}
    (hF : HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)) F) :
    (Function.support x).Countable := by
  have hs := hF.summable.countable_support
  apply hs.mono
  intro i hi hzero
  have hn := congrArg norm hzero
  simp [ha i, Function.mem_support.mp hi] at hn

end TauCeti
