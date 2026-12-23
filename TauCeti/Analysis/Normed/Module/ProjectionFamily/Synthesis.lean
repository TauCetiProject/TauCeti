/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LSum
public import TauCeti.Analysis.Normed.Operator.RangeClosure
import TauCeti.Analysis.Normed.Operator.Dense

/-!
# Unconditional expansions from bounded finite truncations

Let `T i : E →L[𝕜] F` synthesize one coordinate. Suppose each coordinate of a finite
synthesis is bounded by its norm whenever `T i ≠ 0`, with a bound depending on the coordinate,
and all finite truncations are bounded by one common multiple of that norm. Then every vector in the
closure of the finite syntheses has an unconditional expansion `∑ i, T i (x i)`.

Only the coefficient space `E` needs to be complete. In particular, this principle applies
to closed spans of independent centered scalar coordinates with Banach-valued coefficients.
Coordinate extraction extends continuously from finite syntheses; uniform boundedness of
the truncations transfers convergence from their dense range to its closure.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.1, pp. 26–27.
-/

public section

open Filter Topology

namespace ContinuousLinearMap

variable {ι 𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Coordinate bounds and uniformly bounded finite truncations give unconditional expansions
throughout the closure of finite synthesis. Coordinate bounds may depend on the index, and
the index set is arbitrary. Completeness is required only of the coefficient space. -/
theorem mem_closure_range_lsum_iff (T : ι → E →L[𝕜] F)
    (hcoord : ∀ i, T i = 0 ∨ ∃ C : ℝ, ∀ b : ι →₀ E,
      ‖b i‖ ≤ C * ‖Finsupp.lsum 𝕜 (fun j ↦ (T j).toLinearMap) b‖)
    {K : ℝ} (hK : 0 ≤ K)
    (htrunc : ∀ (s : Finset ι) (b : ι →₀ E),
      ‖∑ i ∈ s, T i (b i)‖ ≤ K * ‖Finsupp.lsum 𝕜 (fun j ↦ (T j).toLinearMap) b‖)
    {y : F} : y ∈ closure (Set.range (Finsupp.lsum 𝕜 (fun j ↦ (T j).toLinearMap))) ↔
      ∃ x : ι → E, HasSum (fun i ↦ T i (x i)) y := by
  classical
  let R := Finsupp.lsum 𝕜 (fun j ↦ (T j).toLinearMap)
  constructor
  · intro hy
    have hex (i : ι) : ∃ c : R.rangeClosure →L[𝕜] E,
        ∀ b : ι →₀ E, T i (c (R.toRangeClosure b)) = T i (b i) := by
      rcases hcoord i with hzero | ⟨C, hC⟩
      · exact ⟨0, fun _ ↦ by simp [hzero]⟩
      · refine ⟨(FunLike.evalLinearMap 𝕜 (ι →₀ E) i).extendOfNorm R.toRangeClosure, fun b ↦ ?_⟩
        rw [LinearMap.extendOfNorm_eq R.denseRange_toRangeClosure
          ⟨C, fun b ↦ by simpa only [FunLike.evalLinearMap_apply,
            R.norm_toRangeClosure] using hC b⟩]
        rfl
    choose c hc using hex
    let P (s : Finset ι) : R.rangeClosure →L[𝕜] F := ∑ i ∈ s, (T i).comp (c i)
    have hP (s : Finset ι) : ‖P s‖ ≤ K := by
      refine opNorm_le_bound _ hK fun z ↦ ?_
      refine R.denseRange_toRangeClosure.induction_on z
        (isClosed_le (by fun_prop) (by fun_prop)) fun b ↦ ?_
      simpa only [P, sum_apply, comp_apply, hc, R.norm_toRangeClosure] using htrunc s b
    have hlim (b : ι →₀ E) :
        Tendsto (fun s ↦ P s (R.toRangeClosure b)) atTop (𝓝 (R b)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop b.support] with s hs
      simp only [P, sum_apply, comp_apply, hc, R, Finsupp.lsum_apply,
        ContinuousLinearMap.coe_coe, Finsupp.sum]
      exact Finset.sum_subset hs fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]
    let z : R.rangeClosure := ⟨y, R.mem_rangeClosure_iff.2 hy⟩
    refine ⟨fun i ↦ c i z, ?_⟩
    have h := tendsto_apply_of_dense R.denseRange_toRangeClosure
      (g := R.rangeClosure.subtypeL) (.of_forall hP)
      (fun w hw ↦ by
        obtain ⟨b, hb⟩ := hw
        rw [← hb]
        simpa only [Submodule.subtypeL_apply, R.coe_toRangeClosure] using hlim b) z
    simpa only [HasSum, SummationFilter.unconditional_filter, P, sum_apply, comp_apply,
      Submodule.subtypeL_apply] using h
  · rintro ⟨x, hx⟩
    apply mem_closure_of_tendsto hx
    refine .of_forall fun s ↦ ⟨∑ i ∈ s, Finsupp.single i (x i), ?_⟩
    simp only [map_sum, Finsupp.lsum_single, ContinuousLinearMap.coe_coe]

end ContinuousLinearMap
