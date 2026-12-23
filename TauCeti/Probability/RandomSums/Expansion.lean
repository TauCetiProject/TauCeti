/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Independence.Centered
import TauCeti.Analysis.Normed.Module.ProjectionFamily.Synthesis
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Existence of independent coefficient expansions

For an arbitrary independent family of centered scalar `Lᵖ` coordinates, every
element of the closed span of their finite vector-valued sums has an unconditional
coefficient expansion. The coefficients take values in a Banach space, and the exponent
may be infinity. The coordinate laws need not agree or be symmetric.

Finite-subsum contraction bounds coordinate extraction on finite sums. The general
bounded-synthesis principle extends extraction continuously and then passes convergence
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

namespace ProbabilityTheory.iIndepFun

variable {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ι → Lp 𝕜 p μ}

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
  rw [hR]
  have := hi.isProbabilityMeasure
  have hsum (s : Finset ι) (b : ι →₀ E) (hs : b.support ⊆ s) :
      ∑ i ∈ s, T i (b i) = R b := by
    simp only [R, Finsupp.lsum_apply, ContinuousLinearMap.coe_coe, Finsupp.sum]
    exact (Finset.sum_subset hs fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]).symm
  have htrunc (s : Finset ι) (b : ι →₀ E) : ‖∑ i ∈ s, T i (b i)‖ ≤ ‖R b‖ := by
    rw [← hsum (s ∪ b.support) b Finset.subset_union_right, ← eNorm_le_iff_norm_le]
    simp only [hT, Lp.eNorm_def,
      eLpNorm_congr_ae (Lp.coeFn_sum_toSpanSingleton_compLp s a b),
      eLpNorm_congr_ae (Lp.coeFn_sum_toSpanSingleton_compLp (s ∪ b.support) a b)]
    exact eLpNorm_finsetSum_smul_le_eLpNorm_finsetSum_smul_of_integral_eq_zero
      (hi.restrict (s ∪ b.support)) (fun i _ ↦ (Lp.memLp (a i)).integrable Fact.out)
      b (fun i _ _ ↦ hmean i)
      Finset.subset_union_left Fact.out
  have hcoord (i : ι) : T i = 0 ∨ ∃ C : ℝ, ∀ b : ι →₀ E, ‖b i‖ ≤ C * ‖R b‖ := by
    by_cases hai : a i = 0
    · left
      ext x
      simp [hT, hai]
    refine Or.inr ⟨‖a i‖⁻¹, fun b ↦ ?_⟩
    have hb := htrunc {i} b
    simp only [Finset.sum_singleton, hT, Lp.norm_toSpanSingleton_compLp] at hb
    rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.mpr hai)]
    simpa only [mul_comm] using hb
  simpa only [hT] using
    (ContinuousLinearMap.mem_closure_range_lsum_iff T hcoord zero_le_one
      (by simpa only [one_mul] using htrunc) (y := F))

end ProbabilityTheory.iIndepFun
