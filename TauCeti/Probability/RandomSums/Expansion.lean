/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Independence.Centered
import TauCeti.Analysis.Normed.Operator.RangeClosure.Synthesis
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Existence of independent coefficient expansions

For an arbitrary independent family of centered scalar `Lᵖ` coordinates, every
element of the closed span of their finite vector-valued sums has an unconditional
coefficient expansion. The coefficients take values in a Banach space, and the exponent
may be infinity. The coordinate laws need not agree or be symmetric. Conversely, every such
expansion lies in the closed span for arbitrary coordinates
(`MeasureTheory.Lp.mem_closure_range_compLp_toSpanSingleton_of_hasSum`).

Finite-subsum contraction bounds the finite truncations, and each nonzero coordinate synthesis
`x ↦ a i ⊗ x` is bounded below, hence has complete range. The general bounded-synthesis
principle extends coordinate synthesis continuously and then passes convergence
of finite truncations from the dense finite sums to their closure. The result uses
Mathlib's elementary tensors and `HasSum`, without choosing representatives of an
uncountable family on one common conull set.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.1, pp. 26–27.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

variable {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ι → Lp 𝕜 p μ}

/-- An unconditional expansion with scalar `Lᵖ` coordinates lies in the closed span of the finite
sums with those coordinates, for an arbitrary family of coordinates. -/
theorem MeasureTheory.Lp.mem_closure_range_compLp_toSpanSingleton_of_hasSum
    {x : ι → E} {F : Lp E p μ}
    (h : HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)) F) :
    F ∈ closure (Set.range (fun b : ι →₀ E ↦
      b.sum fun i x ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp (a i))) := by
  classical
  refine mem_closure_of_tendsto h (.of_forall fun s ↦ ⟨∑ i ∈ s, Finsupp.single i (x i), ?_⟩)
  beta_reduce
  rw [← Finsupp.sum_finsetSum_index (by simp) (by
    simp [ContinuousLinearMap.toSpanSingleton_add, ContinuousLinearMap.add_compLp])]
  simp

namespace ProbabilityTheory.iIndepFun

variable [CompleteSpace E]

/-- Membership in the closed span of finite sums with independent centered scalar coordinates
is equivalent to an unconditional expansion with coefficients in the Banach space `E`.
The index set is arbitrary, coordinates may vanish, and the exponent includes infinity. -/
theorem mem_closure_range_compLp_toSpanSingleton_iff
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (hmean : ∀ i, ∫ ω, a i ω ∂μ = 0)
    {F : Lp E p μ} :
    F ∈ closure (Set.range (fun b : ι →₀ E ↦
      b.sum fun i x ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp (a i))) ↔
      ∃ x : ι → E,
        HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)) F := by
  classical
  refine ⟨fun hF ↦ ?_, fun ⟨x, hx⟩ ↦ Lp.mem_closure_range_compLp_toSpanSingleton_of_hasSum hx⟩
  let T (i : ι) : E →L[𝕜] Lp E p μ :=
    ((ContinuousLinearMap.lsmul 𝕜 𝕜).flip.compLpL₂ p μ).flip (a i)
  have hT (i : ι) (x : E) :
      T i x = (ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp (a i) := by
    dsimp only [T]
    rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compLpL₂_apply_apply,
      ContinuousLinearMap.lsmul_flip_apply]
  let R := Finsupp.lsum 𝕜 (fun i ↦ (T i).toLinearMap)
  have hR : (fun b : ι →₀ E ↦
      b.sum fun i x ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp (a i)) = R := by
    funext b
    simp only [R, Finsupp.lsum_apply, ContinuousLinearMap.coe_coe, Finsupp.sum, hT]
  rw [hR] at hF
  have := hi.isProbabilityMeasure
  have htrunc (s : Finset ι) (b : ι →₀ E) : ‖∑ i ∈ s, T i (b i)‖ ≤ ‖R b‖ := by
    have hRb : R b = ∑ i ∈ s ∪ b.support, T i (b i) := by
      simp only [R, Finsupp.lsum_apply, ContinuousLinearMap.coe_coe]
      exact b.sum_of_support_subset Finset.subset_union_right _ fun i _ ↦ map_zero (T i)
    rw [hRb, ← eNorm_le_iff_norm_le]
    simp only [hT, Lp.eNorm_def,
      eLpNorm_congr_ae (Lp.coeFn_sum_toSpanSingleton_compLp s a b),
      eLpNorm_congr_ae (Lp.coeFn_sum_toSpanSingleton_compLp (s ∪ b.support) a b)]
    exact eLpNorm_finsetSum_smul_le_eLpNorm_finsetSum_smul_of_integral_eq_zero
      (hi.restrict (s ∪ b.support)) (fun i _ ↦ (Lp.memLp (a i)).integrable Fact.out)
      b (fun i _ _ ↦ hmean i)
      Finset.subset_union_left Fact.out
  have hcoord (i : ι) : IsComplete (Set.range (T i)) := by
    by_cases hai : a i = 0
    · have hTi : T i = 0 := by
        ext x
        simp [hT, hai]
      simpa [hTi] using (isCompact_singleton (x := (0 : Lp E p μ))).isComplete
    refine ((T i).antilipschitz_of_bound (K := ‖a i‖₊⁻¹) fun x ↦ ?_).isComplete_range
      (T i).uniformContinuous
    rw [hT, Lp.norm_toSpanSingleton_compLp, NNReal.coe_inv, coe_nnNorm,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.2 hai)]
  simpa only [hT] using
    (ContinuousLinearMap.mem_closure_range_lsum_iff T hcoord zero_le_one
      (by simpa only [one_mul] using htrunc) (y := F)).1 hF

end ProbabilityTheory.iIndepFun
