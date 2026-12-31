/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Analysis.Normed.Group.InfiniteSum

/-!
# Uniform bounds for partial sums of operators

Let `T i` be bounded operators on a Banach space such that the series `∑ i, T i x` converges
unconditionally for every vector `x`. By the Banach–Steinhaus theorem the finite partial sums of the
operators `T i` are uniformly bounded in operator norm
(`ContinuousLinearMap.exists_norm_sum_le_of_forall_summable`). Equivalently, the norms of the
partial sums at each `x` are bounded by a common multiple of `‖x‖`
(`ContinuousLinearMap.exists_norm_sum_apply_le_of_forall_summable`).
-/

public section

namespace ContinuousLinearMap

variable {𝕜 𝕜' E F ι : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [SeminormedAddCommGroup F]
  [NormedSpace 𝕜' F] {σ : 𝕜 →+* 𝕜'} [RingHomIsometric σ]

/-- **Banach–Steinhaus for summable families of operators.** If the series `∑ i, T i x` converges
unconditionally for every vector `x` of a Banach space, then the finite partial sums of the
operators `T i` are uniformly bounded. -/
theorem exists_norm_sum_le_of_forall_summable {T : ι → E →SL[σ] F}
    (hT : ∀ x, Summable fun i ↦ T i x) : ∃ C, ∀ s : Finset ι, ‖∑ i ∈ s, T i‖ ≤ C :=
  banach_steinhaus (g := fun s : Finset ι ↦ ∑ i ∈ s, T i) fun x ↦ by
    classical
    have hx : CauchySeq fun s : Finset ι ↦ ∑ i ∈ s, T i x := (hT x).hasSum.cauchySeq
    simpa only [sum_apply] using hx.exists_norm_sum_le

/-- If the series `∑ i, T i x` converges for every `x`, its finite partial sums are bounded by
a constant times `‖x‖`, uniformly in both the finite set and the vector. -/
theorem exists_norm_sum_apply_le_of_forall_summable {T : ι → E →SL[σ] F}
    (hT : ∀ x, Summable fun i ↦ T i x) :
    ∃ C, ∀ (s : Finset ι) (x : E), ‖∑ i ∈ s, T i x‖ ≤ C * ‖x‖ :=
  (exists_norm_sum_le_of_forall_summable hT).imp fun _ hC s x ↦ by
    simpa only [sum_apply] using le_of_opNorm_le _ (hC s) x

end ContinuousLinearMap
