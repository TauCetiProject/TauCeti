/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Mean-square convergence of pairwise independent sums

For centered Hilbert-valued summands, Bienaymé's identity
`TauCeti.integral_norm_sum_sq_of_pairwise_indepFun` turns summability of the second
moments into the Cauchy criterion in `L²`. This gives a limit over finite subsets
without choosing an enumeration or assuming joint independence.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

/-- A family of centered, pairwise independent Hilbert-valued random vectors with
summable second moments converges unconditionally in mean square. -/
theorem Pairwise.exists_tendsto_eLpNorm_finsetSum_sub_of_summable_integral_norm_sq
    {Ω ι H : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] {X : ι → Ω → H}
    (hi : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hm : ∀ i, MemLp (X i) 2 μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hsum₂ : Summable fun i ↦ ∫ ω, ‖X i ω‖ ^ 2 ∂μ) :
    ∃ S : Ω → H, MemLp S 2 μ ∧ Tendsto
      (fun s : Finset ι ↦ eLpNorm ((fun ω ↦ ∑ i ∈ s, X i ω) - S) 2 μ) atTop (𝓝 0) := by
  have hs (s : Finset ι) : MemLp (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ :=
    memLp_finsetSum s fun i _ ↦ hm i
  have hsum : Summable fun i ↦ (hm i).toLp (X i) := by
    refine summable_iff_vanishing_norm.2 fun δ hδ ↦ ?_
    obtain ⟨s, h⟩ := summable_iff_vanishing_norm.1 hsum₂ (δ ^ 2) (by positivity)
    refine ⟨s, fun t ht ↦ (sq_lt_sq₀ (norm_nonneg _) hδ.le).1 ?_⟩
    rw [← (hs t).toLp_finsetSum hm, (hs t).norm_toLp_sq]
    rw [TauCeti.integral_norm_sum_sq_of_pairwise_indepFun
      (fun i _ ↦ hm i) (fun i _ ↦ hmean i) (fun _ _ _ _ hij ↦ hi hij)]
    exact (Real.le_norm_self _).trans_lt (h t ht)
  obtain ⟨S, hS⟩ := hsum
  refine ⟨S, Lp.memLp S, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hs S (Lp.memLp S)).1 ?_⟩
  simp only [fun s ↦ (hs s).toLp_finsetSum hm, Lp.toLp_coeFn]
  exact hS
