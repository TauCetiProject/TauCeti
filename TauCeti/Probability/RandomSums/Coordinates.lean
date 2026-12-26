/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Independence.Centered
public import TauCeti.MeasureTheory.Function.Lp.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Uniqueness of independent centered coefficient expansions

An unconditional expansion in independent centered scalar `Lᵖ` coordinates has contractive
finite truncations. The norms of these truncations increase to the norm of the sum, and each
vector coefficient satisfies `‖a i‖ * ‖x i‖ ≤ ‖F‖`. When the scalar coordinates are nonzero,
the vector coefficients are unique, even for an arbitrary index set.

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

/-- Deleting terms from a finite independent coefficient sum contracts its `Lᵖ` norm
when the deleted coordinates are centered. Only the coordinates in the larger finset
need be independent, and the vector space may be incomplete. -/
theorem norm_sum_compLp_toSpanSingleton_le_of_subset
    {s t : Finset ι} (hi : iIndepFun (t.restrict (fun i ↦ ⇑(a i))) μ) (x : ι → E)
    (hst : s ⊆ t) (hmean : ∀ i ∈ t, i ∉ s → ∫ ω, a i ω ∂μ = 0) :
    ‖∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)‖ ≤
      ‖∑ i ∈ t, (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)‖ := by
  classical
  have := hi.isProbabilityMeasure
  rw [← eNorm_le_iff_norm_le]
  simp only [Lp.eNorm_def,
    eLpNorm_congr_ae (Lp.coeFn_sum_toSpanSingleton_compLp s a x),
    eLpNorm_congr_ae (Lp.coeFn_sum_toSpanSingleton_compLp t a x)]
  exact hi.eLpNorm_finsetSum_smul_le_eLpNorm_finsetSum_smul_of_integral_eq_zero
    (fun i _ ↦ (Lp.memLp (a i)).integrable Fact.out) x hmean hst Fact.out

/-- Finite truncation norms of independent centered coefficient sums are monotone under
inclusion. Coordinates may vanish and the vector space may be incomplete. -/
theorem monotone_norm_sum_compLp_toSpanSingleton
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (hmean : ∀ i, ∫ ω, a i ω ∂μ = 0)
    (x : ι → E) :
    Monotone fun s : Finset ι ↦
      ‖∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)‖ :=
  fun _ t hst ↦ (hi.restrict t).norm_sum_compLp_toSpanSingleton_le_of_subset x hst
    (fun i _ _ ↦ hmean i)

/-- Every finite truncation of an unconditional independent coefficient expansion has norm
at most the norm of its sum when the deleted coordinates are centered. -/
theorem norm_sum_compLp_toSpanSingleton_le_of_hasSum
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) {x : ι → E} {F : Lp E p μ}
    (hF : HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)) F)
    (s : Finset ι) (hmean : ∀ j ∉ s, ∫ ω, a j ω ∂μ = 0) :
    ‖∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)‖ ≤ ‖F‖ := by
  apply ge_of_tendsto hF.norm
  filter_upwards [eventually_ge_atTop s] with t hst
  exact (hi.restrict t).norm_sum_compLp_toSpanSingleton_le_of_subset x hst
    (fun i _ his ↦ hmean i his)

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

/-- Each coefficient in an unconditional independent expansion is bounded by the norm of
the sum, weighted by the norm of its scalar coordinate. Only the other coordinates must
be centered. -/
theorem norm_mul_norm_le_of_hasSum_compLp_toSpanSingleton
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) {x : ι → E} {F : Lp E p μ}
    (hF : HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)) F)
    (i : ι) (hmean : ∀ j ≠ i, ∫ ω, a j ω ∂μ = 0) : ‖a i‖ * ‖x i‖ ≤ ‖F‖ := by
  simpa using hi.norm_sum_compLp_toSpanSingleton_le_of_hasSum hF {i} (by simpa using hmean)

/-- The coefficient difference between two unconditional independent expansions is controlled
by the distance between their sums, with weight equal to the scalar coordinate norm.
Only the other coordinates must be centered. Thus coordinate extraction has operator norm
at most `1 / ‖a i‖` when `a i ≠ 0`. -/
theorem norm_mul_norm_sub_le_of_hasSum_compLp_toSpanSingleton
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) {x y : ι → E} {F G : Lp E p μ}
    (hx : HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)) F)
    (hy : HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (y i)).compLp (a i)) G)
    (i : ι) (hmean : ∀ j ≠ i, ∫ ω, a j ω ∂μ = 0) :
    ‖a i‖ * ‖x i - y i‖ ≤ ‖F - G‖ := by
  have hsub (j : ι) : (ContinuousLinearMap.toSpanSingleton 𝕜 (x j - y j)).compLp (a j) =
      (ContinuousLinearMap.toSpanSingleton 𝕜 (x j)).compLp (a j) -
        (ContinuousLinearMap.toSpanSingleton 𝕜 (y j)).compLp (a j) := by
    simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compLpL₂_apply_apply,
      ContinuousLinearMap.lsmul_flip_apply] using
      ((((ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] E →L[𝕜] E).flip.compLpL₂ p μ).flip
        (a j)).map_sub (x j) (y j))
  apply hi.norm_mul_norm_le_of_hasSum_compLp_toSpanSingleton (x := fun j ↦ x j - y j)
    (i := i) (hmean := hmean)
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
  have h := hi.norm_mul_norm_sub_le_of_hasSum_compLp_toSpanSingleton hx hy i (fun j _ ↦ hmean j)
  rw [sub_self, norm_zero] at h
  exact eq_of_norm_sub_le_zero (nonpos_of_mul_nonpos_right h (norm_pos_iff.mpr (ha i)))

end ProbabilityTheory.iIndepFun
