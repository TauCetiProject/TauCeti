/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Mean-square convergence of orthogonal series of functions

For square-integrable functions with values in a Hilbert space whose pairwise inner products
integrate to zero, summability of the second moments gives a limit in mean square over finite
subsets. This is the criterion `TauCeti.summable_iff_summable_norm_sq_of_pairwise_inner_eq_zero`
for orthogonal families, applied in `L²` and stated for functions instead of their classes.
The measure is arbitrary and no enumeration of the index set is chosen. Centered, pairwise
independent random vectors are an example.
-/

public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

/-- A family of pairwise orthogonal square-integrable functions with values in a Hilbert space
and summable second moments converges unconditionally in mean square. -/
theorem Pairwise.exists_tendsto_eLpNorm_finsetSum_sub_of_summable_integral_norm_sq
    {α ι 𝕜 H : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {X : ι → α → H}
    (horth : Pairwise fun i j ↦ ∫ a, ⟪X i a, X j a⟫_𝕜 ∂μ = 0)
    (hm : ∀ i, MemLp (X i) 2 μ) (hsum₂ : Summable fun i ↦ ∫ a, ‖X i a‖ ^ 2 ∂μ) :
    ∃ S : α → H, MemLp S 2 μ ∧ Tendsto
      (fun s : Finset ι ↦ eLpNorm ((fun a ↦ ∑ i ∈ s, X i a) - S) 2 μ) atTop (𝓝 0) := by
  have hs (s : Finset ι) : MemLp (fun a ↦ ∑ i ∈ s, X i a) 2 μ :=
    memLp_finsetSum s fun i _ ↦ hm i
  have hinner : Pairwise fun i j ↦ ⟪(hm i).toLp (X i), (hm j).toLp (X j)⟫_𝕜 = 0 := by
    intro i j hij
    rw [L2.inner_def, ← horth hij]
    refine integral_congr_ae ?_
    filter_upwards [(hm i).coeFn_toLp, (hm j).coeFn_toLp] with a hi hj
    rw [hi, hj]
  obtain ⟨S, hS⟩ := (TauCeti.summable_iff_summable_norm_sq_of_pairwise_inner_eq_zero hinner).2
    (hsum₂.congr fun i ↦ (hm i).norm_toLp_sq.symm)
  refine ⟨S, Lp.memLp S, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hs S (Lp.memLp S)).1 ?_⟩
  simp only [fun s ↦ (hs s).toLp_finsetSum hm, Lp.toLp_coeFn]
  exact hS
