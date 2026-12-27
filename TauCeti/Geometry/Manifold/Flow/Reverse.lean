/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic

/-!
# Reversing time in the flow of a vector field

The integral curves of `-v` are the integral curves of `v` run backwards. So the maximal integral
curve of `-v` through `x` is defined at time `t` exactly when that of `v` is defined at time `-t`.
On a Hausdorff manifold, with or without boundary, and for a `C¹` field `v`, the two then have the
same value. The field need not be complete: outside the maximal intervals both values are `x` by
convention.

## Main results

* `TauCeti.mem_maximalIntegralCurveInterval_neg_iff`, `TauCeti.maximalIntegralCurve_neg`: the
  maximal integral curves of `-v` are those of `v` run backwards.
* `TauCeti.mem_flowDomain_neg_iff`, `TauCeti.flowOf_neg`: the same for the maximal flow.
-/

public section

open Function Manifold Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x} {t : ℝ} {x : M}

/-- One half of `mem_maximalIntegralCurveInterval_neg_iff`. -/
private theorem neg_mem_maximalIntegralCurveInterval_neg
    (ht : t ∈ maximalIntegralCurveInterval v x) : -t ∈ maximalIntegralCurveInterval (-v) x := by
  obtain ⟨γ, a, b, hγ, hx, h0, hab, -⟩ := exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
  have hrev : IsMIntegralCurveOn (fun s ↦ γ (-s)) (-v) (Ioo (-b) (-a)) := by
    simpa only [neg_Ioo] using hγ.comp_neg
  exact hrev.subset_maximalIntegralCurveInterval (by simpa [and_comm] using h0)
    (by rwa [neg_zero]) (by simpa [and_comm] using hab)

/-- **Reversing time, the domain**: the maximal integral curve of `-v` through `x` is defined at
time `t` if and only if that of `v` is defined at time `-t`. -/
@[simp]
theorem mem_maximalIntegralCurveInterval_neg_iff :
    t ∈ maximalIntegralCurveInterval (-v) x ↔ -t ∈ maximalIntegralCurveInterval v x :=
  ⟨fun h ↦ by simpa only [neg_neg] using neg_mem_maximalIntegralCurveInterval_neg h,
    fun h ↦ by simpa only [neg_neg] using neg_mem_maximalIntegralCurveInterval_neg h⟩

/-- The flow of `-v` is defined at time `t` where the flow of `v` is defined at time `-t`. -/
theorem mem_flowDomain_neg_iff :
    (t, x) ∈ flowDomain (-v) ↔ (-t, x) ∈ flowDomain v := by
  simp only [mem_flowDomain, mem_maximalIntegralCurveInterval_neg_iff]

variable [T2Space M] [IsManifold I 1 M]

/-- **Reversing time**: the maximal integral curve of `-v` through `x` is that of `v` run
backwards. Outside the maximal intervals both sides are `x`. -/
theorem maximalIntegralCurve_neg (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (x : M) (t : ℝ) : maximalIntegralCurve (-v) x t = maximalIntegralCurve v x (-t) := by
  by_cases ht : t ∈ maximalIntegralCurveInterval (-v) x
  · obtain ⟨γ, a, b, hγ, hx, h0, hab, heq⟩ := exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
    have hrev : IsMIntegralCurveOn (fun s ↦ γ (-s)) v (Ioo (-b) (-a)) := by
      simpa only [neg_Ioo, neg_neg] using hγ.comp_neg
    rw [heq, hrev.eqOn_maximalIntegralCurve (x := x) (fun _ _ ↦ hv _) (by simpa [and_comm] using h0)
      (by rwa [neg_zero]) (by simpa [and_comm] using hab : -t ∈ Ioo (-b) (-a))]
    exact congrArg γ (neg_neg t).symm
  · rw [maximalIntegralCurve_eq_of_not_mem ht,
      maximalIntegralCurve_eq_of_not_mem (mt mem_maximalIntegralCurveInterval_neg_iff.2 ht)]

/-- **The flow of `-v` is the flow of `v` run backwards.** -/
theorem flowOf_neg (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (t : ℝ) (x : M) :
    flowOf (-v) t x = flowOf v (-t) x := by
  simp only [flowOf_apply, maximalIntegralCurve_neg hv]

end TauCeti
