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

Let `T i : E →L[𝕜] F` synthesize one coordinate, each with complete range. Suppose all finite
truncations of a finite synthesis are bounded by one common multiple of its norm. Then every
vector in the closure of the finite syntheses has an unconditional expansion `∑ i, T i (x i)`.
Conversely, every such expansion lies in that closure, with no hypothesis on `T`
(`Finsupp.mem_closure_range_lsum_of_hasSum`).

Neither `E` nor `F` needs to be complete. In particular, this principle applies to closed spans
of independent centered scalar coordinates with Banach-valued coefficients. Each coordinate
synthesis extends continuously from finite syntheses into the complete range of `T i`; uniform
boundedness of the truncations transfers convergence from their dense range to its closure.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.1, pp. 26–27.
-/

public section

open Filter Topology

namespace Finsupp

variable {ι R E F : Type*} [CommSemiring R] [AddCommMonoid E] [Module R E]
  [AddCommMonoid F] [Module R F] [TopologicalSpace F]

/-- A vector with an unconditional expansion `∑ i, T i (x i)` lies in the closure of the finite
syntheses, for an arbitrary family of linear maps `T`. -/
theorem mem_closure_range_lsum_of_hasSum (T : ι → E →ₗ[R] F) {x : ι → E} {y : F}
    (h : HasSum (fun i ↦ T i (x i)) y) : y ∈ closure (Set.range (Finsupp.lsum R T)) := by
  classical
  refine mem_closure_of_tendsto h (.of_forall fun s ↦ ⟨∑ i ∈ s, Finsupp.single i (x i), ?_⟩)
  simp only [map_sum, Finsupp.lsum_single]

end Finsupp

namespace ContinuousLinearMap

variable {ι 𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Coordinate maps with complete ranges and uniformly bounded finite truncations give
unconditional expansions throughout the closure of finite synthesis. The index set is
arbitrary, and neither `E` nor `F` needs to be complete. -/
theorem mem_closure_range_lsum_iff (T : ι → E →L[𝕜] F)
    (hcoord : ∀ i, IsComplete (Set.range (T i)))
    {K : ℝ} (hK : 0 ≤ K)
    (htrunc : ∀ (s : Finset ι) (b : ι →₀ E),
      ‖∑ i ∈ s, T i (b i)‖ ≤ K * ‖Finsupp.lsum 𝕜 (fun j ↦ (T j).toLinearMap) b‖)
    {y : F} : y ∈ closure (Set.range (Finsupp.lsum 𝕜 (fun j ↦ (T j).toLinearMap))) ↔
      ∃ x : ι → E, HasSum (fun i ↦ T i (x i)) y := by
  classical
  let R := Finsupp.lsum 𝕜 (fun j ↦ (T j).toLinearMap)
  refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ Finsupp.mem_closure_range_lsum_of_hasSum _ hx⟩
  have hex (i : ι) : ∃ c : R.rangeClosure →L[𝕜] F, (∀ z, c z ∈ Set.range (T i)) ∧
      ∀ b : ι →₀ E, c (R.toRangeClosure b) = T i (b i) := by
    have : CompleteSpace (LinearMap.range (T i).toLinearMap) := (hcoord i).completeSpace_coe
    let L := (T i).toLinearMap.rangeRestrict.comp (FunLike.evalLinearMap 𝕜 (ι →₀ E) i)
    have hL (b : ι →₀ E) : (L b : F) = T i (b i) := by
      simp [L, FunLike.evalLinearMap_apply]
    refine ⟨(LinearMap.range (T i).toLinearMap).subtypeL.comp (L.extendOfNorm R.toRangeClosure),
      fun z ↦ (L.extendOfNorm R.toRangeClosure z).property, fun b ↦ ?_⟩
    rw [comp_apply, LinearMap.extendOfNorm_eq R.denseRange_toRangeClosure
      ⟨K, fun b ↦ (congrArg norm (hL b)).trans_le <| by
        simpa only [R.norm_toRangeClosure, Finset.sum_singleton] using htrunc {i} b⟩]
    exact hL b
  choose c hcT hc using hex
  let P (s : Finset ι) : R.rangeClosure →L[𝕜] F := ∑ i ∈ s, c i
  have hP (s : Finset ι) : ‖P s‖ ≤ K := by
    refine opNorm_le_bound _ hK fun z ↦ ?_
    refine R.denseRange_toRangeClosure.induction_on z
      (isClosed_le (by fun_prop) (by fun_prop)) fun b ↦ ?_
    simpa only [P, sum_apply, hc, R.norm_toRangeClosure] using htrunc s b
  have hlim (b : ι →₀ E) :
      Tendsto (fun s ↦ P s (R.toRangeClosure b)) atTop (𝓝 (R b)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop b.support] with s hs
    simp only [P, sum_apply, hc, R, Finsupp.lsum_apply, ContinuousLinearMap.coe_coe]
    exact b.sum_of_support_subset hs _ fun i _ ↦ map_zero (T i)
  let z : R.rangeClosure := ⟨y, R.mem_rangeClosure_iff.2 hy⟩
  choose x hx using fun i ↦ hcT i z
  refine ⟨x, ?_⟩
  have h := tendsto_apply_of_dense R.denseRange_toRangeClosure
    (g := R.rangeClosure.subtypeL) (.of_forall hP)
    (fun w hw ↦ by
      obtain ⟨b, hb⟩ := hw
      rw [← hb]
      simpa only [Submodule.subtypeL_apply, R.coe_toRangeClosure] using hlim b) z
  simpa only [HasSum, SummationFilter.unconditional_filter, P, sum_apply, hx,
    Submodule.subtypeL_apply] using h

end ContinuousLinearMap
