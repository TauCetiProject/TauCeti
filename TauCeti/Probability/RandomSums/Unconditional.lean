/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Independence.Centered
import TauCeti.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Unconditional expansions with independent centered coordinates

For independent centered scalar coordinates in `Lᵖ`, ordered convergence of their vector
coefficient sums to a specified `Lᵖ` function is equivalent to unconditional convergence.
The exponent may be infinity, the vector space may be incomplete, and coordinates may
vanish. The summation uses Mathlib's elementary tensors
`ContinuousLinearMap.toSpanSingleton` and `ContinuousLinearMap.compLp`.

Finite-subsum contraction makes the norms of finite sums monotone under inclusion.
Consequently, a small ordered tail controls every finite subsum of that tail. This is the
step that allows ordered random series to be treated as unconditional coefficient expansions.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.1 and (6.11), pp. 26–27.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure Ω}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For independent centered scalar `Lᵖ` coordinates, ordered convergence to a specified
limit is equivalent to unconditional convergence of their vector coefficient sums.
This includes the exponent infinity and incomplete target spaces. -/
theorem hasSum_compLp_toSpanSingleton_iff
    {a : ℕ → Lp 𝕜 p μ} (hi : iIndepFun (fun i ↦ ⇑(a i)) μ)
    (hmean : ∀ i, ∫ ω, a i ω ∂μ = 0) (x : ℕ → E) (F : Lp E p μ) :
    HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)) F ↔
      Tendsto (fun n ↦ eLpNorm
        (fun ω ↦ (∑ i ∈ Finset.range n, a i ω • x i) - F ω) p μ) atTop (𝓝 0) := by
  classical
  have := hi.isProbabilityMeasure
  let f (i : ℕ) := (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)
  have hrep (s : Finset ℕ) :
      ⇑(∑ i ∈ s, f i) =ᵐ[μ] fun ω ↦ ∑ i ∈ s, a i ω • x i := by
    refine (Lp.coeFn_finsetSum s f).trans ?_
    simpa only [Finset.sum_fn, ContinuousLinearMap.toSpanSingleton_apply] using
      (eventuallyEq_sum (s := s) fun i _ ↦
        (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).coeFn_compLp (a i))
  have hmono : Monotone fun s : Finset ℕ ↦ ‖∑ i ∈ s, f i‖ := by
    intro s t hst
    simp only [Lp.norm_def, eLpNorm_congr_ae (hrep s), eLpNorm_congr_ae (hrep t)]
    apply ENNReal.toReal_mono
    · exact (eLpNorm_congr_ae (hrep t) ▸ Lp.eLpNorm_ne_top (∑ i ∈ t, f i))
    · exact (hi.restrict t).eLpNorm_finsetSum_smul_le_eLpNorm_finsetSum_smul_of_integral_eq_zero
        (fun i _ ↦ (Lp.memLp (a i)).integrable Fact.out) x (fun i _ _ ↦ hmean i) hst Fact.out
  have hbound (s : Finset ℕ) (M N : ℕ) (_ : M ≤ N) (hs : s ⊆ Finset.Ico M N) :
      ‖∑ i ∈ s, f i‖ ≤ (1 : ℝ) * ‖∑ i ∈ Finset.Ico M N, f i‖ := by
    simpa only [one_mul] using hmono hs
  rw [TauCeti.hasSum_iff_tendsto_nat_of_norm_sum_Ico_le hbound,
    Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  exact iff_of_eq (congrArg (fun g ↦ Tendsto g atTop (𝓝 0))
    (funext fun n ↦ eLpNorm_congr_ae ((hrep (Finset.range n)).sub .rfl)))

end ProbabilityTheory.iIndepFun
