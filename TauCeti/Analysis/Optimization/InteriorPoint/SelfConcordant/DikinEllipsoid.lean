/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.LocalNorm
import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Bounds
import TauCeti.Topology.Frontier

/-!
# The Dikin ellipsoid of a self-concordant function

Let `f` be self-concordant on `U`, let `x ∈ U`, and let `|h|ₓ` be the local norm of `h` at `x`. If
`f` tends to infinity at every frontier point of `U`, then `U` contains the open unit ball of the
local norm at `x`: `x + h ∈ U` for every `h` with `|h|ₓ < 1`. This ball is the *Dikin ellipsoid* of
`f` at `x`. The Hessian may be degenerate, and the ball is then unbounded.

For `f = -log` on `(0, ∞)` the ball is `(0, 2x)`, so the radius `1` cannot be enlarged. The
behaviour at the frontier is needed: `-log` is self-concordant on `(0, 1)` too, and there the ball
is not contained in the domain when `1 / 2 < x`.

## Main results

* `TauCeti.SelfConcordantOn.add_mem_of_localNorm_lt_one`: if `f` tends to infinity at every frontier
  point of `U`, then `x + h ∈ U` for every `x ∈ U` and every `h` with `|h|ₓ < 1`.

## References

* A. Nemirovski, *Interior Point Polynomial Time Methods in Convex Programming*, lecture notes,
  1996, §2.2, item I, p. 20, with step 4° of the proof, p. 22.
* Yu. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer Optimization and Its
  Applications 137, Springer, 2018, Theorem 5.1.5, item 1, p. 337.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

/-- **The Dikin ellipsoid** (Nemirovski, §2.2, item I; Nesterov, Theorem 5.1.5). If `f` is
self-concordant on `U` and tends to infinity at every frontier point of `U`, then `x + h ∈ U` for
every `x ∈ U` and every `h` with `|h|ₓ < 1`. -/
theorem SelfConcordantOn.add_mem_of_localNorm_lt_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {U : Set E} {x h : E} (hf : SelfConcordantOn f U)
    (hbar : ∀ y ∈ frontier U, Tendsto f (𝓝[U] y) atTop) (hx : x ∈ U) (hr : localNorm f x h < 1) :
    x + h ∈ U := by
  have hL : Continuous fun s : ℝ ↦ x + s • h := by fun_prop
  set V := (fun s : ℝ ↦ x + s • h) ⁻¹' U
  have mem_V (s : ℝ) : s ∈ V ↔ x + s • h ∈ U := mem_preimage
  -- `V` contains `0`, so it is enough that no point of `[0, 1]` is in the frontier of `V`.
  suffices Disjoint (Icc 0 1) (frontier V) by
    simpa [mem_V] using isPreconnected_Icc.subset_of_disjoint_frontier this
      ⟨0, by simp, by simpa [mem_V] using hx⟩ (right_mem_Icc.2 zero_le_one)
  refine disjoint_left.2 fun s hs hsV ↦ ?_
  have := mem_closure_iff_nhdsWithin_neBot.1 (frontier_subset_closure hsV)
  have htop : Tendsto (fun u : ℝ ↦ f (x + u • h)) (𝓝[V] s) atTop :=
    (hbar _ (mem_preimage.1 (hL.frontier_preimage_subset U hsV))).comp
      (hL.continuousWithinAt.tendsto_nhdsWithin (mapsTo_preimage _ U))
  -- The upper bound for `f` along the segment is continuous at `s`, because `s |h|ₓ < 1`.
  have hs1 : |s| * localNorm f x h < 1 := by
    rw [abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (localNorm_nonneg f x h) hs.2).trans_lt hr
  have hB : ContinuousAt (fun u : ℝ ↦ f x + u * fderiv ℝ f x h +
      (-(|u| * localNorm f x h) - Real.log (1 - |u| * localNorm f x h))) s := by
    fun_prop (disch := linarith)
  have hrs : ContinuousAt (fun u : ℝ ↦ |u| * localNorm f x h) s := by fun_prop
  refine not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono' _ ?_ htop) _
    (hB.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (hrs.tendsto.eventually_lt_const hs1)] with u hu hu1
  simpa using (hf.bounds hx ((mem_V u).1 hu)).2 (by simpa using hu1)

end TauCeti
