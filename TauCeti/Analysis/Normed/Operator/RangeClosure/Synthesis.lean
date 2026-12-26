/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LSum
public import TauCeti.Analysis.Normed.Operator.RangeClosure
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.Topology.Algebra.InfiniteSum.Finsupp

/-!
# Closed spans of finite syntheses

A family of continuous linear maps corestricts to the closed span of its images, where the
finite sums of the corestrictions are dense
(`ContinuousLinearMap.exists_denseRange_lsum_codRestrict`). This allows one to extend maps from
finite sums to the closed span, even when the family is linearly dependent. The statement is
purely topological and involves no norms.

## Unconditional expansions from bounded finite truncations

Let `T i : E →ₗ[𝕜] F` synthesize one coordinate, each with complete range. Suppose all finite
truncations of a finite synthesis are bounded by one common multiple of its norm. Then every
vector in the closure of the finite syntheses has an unconditional expansion `∑ i, T i (x i)`.
Conversely, every such expansion lies in that closure, with no hypothesis on `T`
(`Finsupp.mem_closure_range_lsum_of_hasSum`).

The coefficient space `E` carries no topology, and `F` need not be complete. In particular,
this principle applies to closed spans of independent centered scalar coordinates with
Banach-valued coefficients. Each coordinate synthesis extends continuously from finite syntheses
into the complete range of `T i`; uniform boundedness of the truncations transfers convergence
from their dense range to its closure.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.1, pp. 26–27.
-/

public section

open Filter Topology

namespace LinearMap

variable {ι 𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Coordinate maps with complete ranges and uniformly bounded finite truncations give
unconditional expansions throughout the closure of finite synthesis. The index set is
arbitrary, the coefficient space `E` carries no topology, and `F` need not be complete. -/
theorem mem_closure_range_lsum_iff (T : ι → E →ₗ[𝕜] F)
    (hcoord : ∀ i, IsComplete (Set.range (T i)))
    {K : ℝ}
    (htrunc : ∀ (s : Finset ι) (b : ι →₀ E),
      ‖∑ i ∈ s, T i (b i)‖ ≤ K * ‖Finsupp.lsum 𝕜 T b‖)
    {y : F} : y ∈ closure (Set.range (Finsupp.lsum 𝕜 T)) ↔
      ∃ x : ι → E, HasSum (fun i ↦ T i (x i)) y := by
  classical
  let R := Finsupp.lsum 𝕜 T
  refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ Finsupp.mem_closure_range_lsum_of_hasSum _ hx⟩
  have hex (i : ι) : ∃ c : R.rangeClosure →L[𝕜] F, (∀ z, c z ∈ Set.range (T i)) ∧
      ∀ b : ι →₀ E, c (R.toRangeClosure b) = T i (b i) := by
    have : CompleteSpace (range (T i)) := (hcoord i).completeSpace_coe
    let L := (T i).rangeRestrict.comp (FunLike.evalLinearMap 𝕜 (ι →₀ E) i)
    have hL (b : ι →₀ E) : (L b : F) = T i (b i) := by
      simp [L, FunLike.evalLinearMap_apply]
    refine ⟨(range (T i)).subtypeL.comp (L.extendOfNorm R.toRangeClosure),
      fun z ↦ (L.extendOfNorm R.toRangeClosure z).property, fun b ↦ ?_⟩
    rw [ContinuousLinearMap.comp_apply, extendOfNorm_eq R.denseRange_toRangeClosure
      ⟨K, fun b ↦ (congrArg norm (hL b)).trans_le <| by
        simpa only [R.norm_toRangeClosure, Finset.sum_singleton] using htrunc {i} b⟩]
    exact hL b
  choose c hcT hc using hex
  let P (s : Finset ι) : R.rangeClosure →L[𝕜] F := ∑ i ∈ s, c i
  have hP (s : Finset ι) : ‖P s‖ ≤ |K| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg K) fun z ↦ ?_
    refine R.denseRange_toRangeClosure.induction_on z
      (isClosed_le (by fun_prop) (by fun_prop)) fun b ↦ ?_
    simpa only [P, sum_apply, hc, R.norm_toRangeClosure] using
      (htrunc s b).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _))
  have hlim (b : ι →₀ E) :
      Tendsto (fun s ↦ P s (R.toRangeClosure b)) atTop (𝓝 (R b)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop b.support] with s hs
    simp only [P, sum_apply, hc, R, Finsupp.lsum_apply]
    exact b.sum_of_support_subset hs _ fun i _ ↦ map_zero (T i)
  let z : R.rangeClosure := ⟨y, R.mem_rangeClosure_iff.2 hy⟩
  choose x hx using fun i ↦ hcT i z
  refine ⟨x, ?_⟩
  have h := ContinuousLinearMap.tendsto_apply_of_dense R.denseRange_toRangeClosure
    (g := R.rangeClosure.subtypeL) (.of_forall hP)
    (fun w hw ↦ by
      obtain ⟨b, hb⟩ := hw
      rw [← hb]
      simpa only [Submodule.subtypeL_apply, R.coe_toRangeClosure] using hlim b) z
  simpa only [HasSum, SummationFilter.unconditional_filter, P, sum_apply, hx,
    Submodule.subtypeL_apply] using h

end LinearMap

/-- A family of continuous linear maps can be corestricted to the closed span of its
images. The finite sums of the resulting maps have dense range in that submodule. -/
theorem ContinuousLinearMap.exists_denseRange_lsum_codRestrict
    {ι 𝕜 E F : Type*} [CommSemiring 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F] (B : ι → E →L[𝕜] F)
    {C : Submodule 𝕜 F} (hC : (C : Set F) = closure (Set.range fun b : ι →₀ E ↦
      b.sum fun i x ↦ B i x)) :
    ∃ L : ι → E →L[𝕜] C, (∀ i x, (L i x : F) = B i x) ∧
      DenseRange (Finsupp.lsum 𝕜 fun i ↦ (L i).toLinearMap) := by
  have hmem (i : ι) (x : E) : B i x ∈ C := by
    rw [← SetLike.mem_coe, hC]
    exact subset_closure ⟨Finsupp.single i x, by simp [Finsupp.sum_single_index]⟩
  let L (i : ι) := (B i).codRestrict C (hmem i)
  have hL (i : ι) (x : E) : (L i x : F) = B i x :=
    ContinuousLinearMap.coe_codRestrict_apply _ _ _ _
  refine ⟨L, hL, ?_⟩
  rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
  refine hC.le.trans (closure_mono ?_)
  rintro _ ⟨b, rfl⟩
  exact ⟨b, by simp only [Function.comp_apply, Finsupp.lsum_apply, Finsupp.sum,
    ContinuousLinearMap.coe_coe, Submodule.coe_sum, hL]⟩
