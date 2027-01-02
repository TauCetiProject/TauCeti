/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.Convex.Gauge
import TauCeti.Analysis.Convex.Star

/-!
# Sublevel sets of the gauge as dilates

For a convex neighbourhood `s` of `0` in a real topological vector space, Mathlib's
`gauge_le_one_iff_mem_closure` identifies the sublevel set `{x | gauge s x ≤ 1}` with the closure
of `s`. This file records the dilated form: for `0 < t`, the sublevel set `{x | gauge s x ≤ t}` is
`t • closure s`, which is also the closure of the dilate `t • s`
(`TauCeti.setOfPred_gauge_le_eq_closure_smul_of_pos`); for a bounded `s` the identity extends to
`t = 0` (`TauCeti.setOfPred_gauge_le_eq_closure_smul`), via the zero-gauge characterization
`TauCeti.gauge_le_zero_iff_mem_closure_zero`. For a convex body,
which is closed, this turns bounds on the gauge into membership in a dilate of the body
(`ConvexBody.gauge_le_iff_mem_smul`), which is how successive minima are stated. For such a
body, the gauge is also positive away from `0` (`ConvexBody.gauge_pos_iff`). The gauge of the
preimage of a set under a linear map is the gauge of the set at the image point
(`LinearMap.gauge_preimage`). The gauge of an absorbent convex set is a convex function on the
whole space (`Convex.convexOn_gauge`). The gauge of a closed absorbent set star-shaped about zero
is lower semicontinuous (`IsClosed.lowerSemicontinuous_gauge`). For a closed set `T` star-shaped
about zero that absorbs `x`, and for `0 < t`, the bound `gauge T x ≤ t` is likewise membership of
`x` in `t • T` (`IsClosed.gauge_le_iff_mem_smul`).

## References

The statements of `TauCeti.setOfPred_gauge_le_eq_closure_smul_of_pos` and
`TauCeti.setOfPred_gauge_le_eq_closure_smul` follow `setOf_gauge_le_eq_closure_smul_of_pos` and
`setOf_gauge_le_eq_closure_smul` in the successive-minima proposal for Mathlib by Kevin H. Wilson,
`Mathlib/Analysis/Convex/Gauge.lean` at
<https://github.com/khwilson/mathlib4/blob/8423d1c878e50d8504a230ffd9b6ec76ce6a08eb/Mathlib/Analysis/Convex/Gauge.lean>
(Apache 2.0), renamed to Mathlib's current `setOfPred_gauge_*` prefix.
-/

public section

open scoped Pointwise Topology

open Metric Set

/-- If `t` is absorbent and `s` is star-shaped about every point of `t`, then the gauge of `s`
is subadditive with increments measured by the gauge of `t`.
Adapted from Mathlib's `gauge_add_le` in
`Mathlib.Analysis.Convex.Gauge` by Yaël Dillies and Bhavik Mehta. -/
theorem Absorbent.gauge_add_le_of_forall_starConvex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s t : Set E} (ht : Absorbent ℝ t) (h : ∀ z ∈ t, StarConvex ℝ z s) (x y : E) :
    gauge s (x + y) ≤ gauge s x + gauge t y := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [gauge_empty, gauge_nonneg]
  have ha := ht.mono (hs.subset_of_forall_starConvex h)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨a, ha, ha', u, hu, rfl⟩ :=
    exists_lt_of_gauge_lt ha (lt_add_of_pos_right (gauge s x) (half_pos hε))
  obtain ⟨b, hb, hb', v, hv, rfl⟩ :=
    exists_lt_of_gauge_lt ht (lt_add_of_pos_right (gauge t y) (half_pos hε))
  refine (gauge_le_of_mem (a := a + b) (by positivity) ?_).trans_lt (by linarith)
  rw [mem_smul_set_iff_inv_smul_mem₀ (by positivity : a + b ≠ 0), smul_add, add_comm,
    smul_smul, smul_smul]
  refine h v hv hu (by positivity) (by positivity) ?_
  rw [← mul_add, add_comm, inv_mul_cancel₀ (by positivity)]

/-- On an open star-shaped neighbourhood, the strict unit sublevel of the gauge
recovers the set itself. -/
theorem StarConvex.gauge_lt_one_iff_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] {s : Set E}
    (h : StarConvex ℝ 0 s) (hs : IsOpen s) (hne : s.Nonempty) {x : E} :
    gauge s x < 1 ↔ x ∈ s := by
  have ha := absorbent_nhds_zero (𝕜 := ℝ) (hs.mem_nhds (h.mem hne))
  exact ⟨fun hx ↦ by_contra fun hn ↦ hx.not_ge (one_le_gauge_of_notMem h (ha x) hn),
    gauge_lt_one_of_mem_of_isOpen hs⟩

/-- A bound on the outer radius of an absorbent set gives a lower bound on its gauge. -/
theorem Absorbent.norm_le_mul_gauge {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {R : ℝ} (hs : Absorbent ℝ s) (h : s ⊆ closedBall 0 R) (x : E) :
    ‖x‖ ≤ R * gauge s x := by
  rcases le_or_gt R 0 with hR | hR
  · obtain ⟨a, _, y, hy, rfl⟩ := hs.gauge_set_nonempty (x := x)
    have hyR := mem_closedBall_zero_iff.mp (h hy)
    have hz := le_antisymm hR ((norm_nonneg _).trans hyR)
    simp [hz, norm_smul, le_antisymm (hyR.trans hR) (norm_nonneg _)]
  rw [mul_comm, ← div_le_iff₀ hR, ← gauge_closedBall hR.le]
  exact gauge_mono hs h x

section TopologicalVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {s : Set E} {t : ℝ} {x : E}

/-- For a convex neighbourhood `s` of `0` and `0 < t`, the gauge of `x` is at most `t` exactly when
`x` lies in the dilate `t • closure s`. -/
theorem gauge_le_iff_mem_smul_closure (hc : Convex ℝ s) (hs₀ : s ∈ 𝓝 0) (ht : 0 < t) :
    gauge s x ≤ t ↔ x ∈ t • closure s := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', ← gauge_le_one_iff_mem_closure hc hs₀,
    gauge_smul_of_nonneg (inv_nonneg.2 ht.le), smul_eq_mul, inv_mul_le_iff₀ ht, mul_one]

namespace TauCeti

/-- For a convex neighbourhood `s` of `0` and `0 < t`, the sublevel set `{x | gauge s x ≤ t}` is
the closure of the dilate `t • s`. -/
theorem setOfPred_gauge_le_eq_closure_smul_of_pos (hc : Convex ℝ s) (hs₀ : s ∈ 𝓝 0)
    (ht : 0 < t) : {x | gauge s x ≤ t} = closure (t • s) := by
  ext x
  rw [Set.mem_ofPred_eq, closure_smul₀' ht.ne', gauge_le_iff_mem_smul_closure hc hs₀ ht]

/-- For a bounded neighbourhood `s` of `0`, the gauge of `x` is at most `0` exactly when `x` lies in
`closure {0}`. No separation axiom or convexity is needed. -/
theorem gauge_le_zero_iff_mem_closure_zero (hb : Bornology.IsVonNBounded ℝ s) (hs₀ : s ∈ 𝓝 0) :
    gauge s x ≤ 0 ↔ x ∈ closure ({0} : Set E) := by
  -- `gauge s x = 0` says `pure x` maps into `𝓝 0`; as `comap (gauge s) (𝓝 0) = 𝓝 0`, this is
  -- `x ⤳ 0`
  have h : gauge s x = 0 ↔ x ⤳ 0 := by
    rw [← pure_le_nhds_iff, ← Filter.map_pure (gauge s) x, Filter.map_le_iff_le_comap,
      comap_gauge_nhds_zero hb hs₀, ← specializes_iff_pure]
  rw [(gauge_nonneg x).ge_iff_eq', h, specializes_comm, specializes_iff_mem_closure]

/-- For a bounded convex neighbourhood `s` of `0` and `0 ≤ t`, the sublevel set
`{x | gauge s x ≤ t}` is the closure of the dilate `t • s`. At `t = 0` both sides are
`closure {0}`, which is `{0}` in a `T1` space. See
`TauCeti.setOfPred_gauge_le_eq_closure_smul_of_pos` for `0 < t`, which needs no boundedness. -/
theorem setOfPred_gauge_le_eq_closure_smul (hc : Convex ℝ s)
    (hb : Bornology.IsVonNBounded ℝ s) (hs₀ : s ∈ 𝓝 0) (ht : 0 ≤ t) :
    {x | gauge s x ≤ t} = closure (t • s) := by
  rcases ht.eq_or_lt with rfl | ht
  · ext x
    rw [Set.zero_smul_set (Set.nonempty_of_mem (mem_of_mem_nhds hs₀)), ← Set.singleton_zero,
      Set.mem_ofPred_eq]
    exact gauge_le_zero_iff_mem_closure_zero hb hs₀
  · exact setOfPred_gauge_le_eq_closure_smul_of_pos hc hs₀ ht

end TauCeti

end TopologicalVectorSpace

/-- The gauge of the preimage of `s` under a linear map `f` is the gauge of `s` at `f x`. -/
theorem LinearMap.gauge_preimage {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (f : E →ₗ[ℝ] F) (s : Set F) (x : E) : gauge (f ⁻¹' s) x = gauge s (f x) := by
  simp only [gauge_def', Set.mem_preimage, map_smul]

/-- The gauge of an absorbent convex set is a convex function on the whole space. -/
theorem Convex.convexOn_gauge {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}
    (hc : Convex ℝ s) (hs : Absorbent ℝ s) : ConvexOn ℝ Set.univ (gauge s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc gauge s (a • x + b • y) ≤ gauge s (a • x) + gauge s (b • y) := gauge_add_le hc hs _ _
    _ = a • gauge s x + b • gauge s y := by
      rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb]

/-- The gauge of a closed absorbent set `T` that is star-shaped about zero, in a real topological
vector space, is lower semicontinuous: for `r ≥ 0` the set `{x | gauge T x ≤ r}` is the
intersection of the closed sets `r' • T`, `r' > r`. -/
theorem IsClosed.lowerSemicontinuous_gauge {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousConstSMul ℝ E] {T : Set E} (hT : IsClosed T)
    (hc : StarConvex ℝ 0 T) (ha : Absorbent ℝ T) : LowerSemicontinuous (gauge T) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun r ↦ ?_
  rcases lt_or_ge r 0 with hr | hr
  · have : gauge T ⁻¹' Set.Iic r = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ hr.not_ge <| (gauge_nonneg x).trans hx
    rw [this]
    exact isClosed_empty
  · have : gauge T ⁻¹' Set.Iic r = ⋂ (r' : ℝ) (_ : r < r'), r' • T := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter]
      refine ⟨fun h r' hr' ↦ ?_, fun h ↦ le_of_forall_gt_imp_ge_of_dense fun r' hr' ↦
        gauge_le_of_mem (hr.trans hr'.le) (h r' hr')⟩
      by_contra hx
      exact (h.trans_lt hr').not_ge (le_gauge_of_notMem hc (ha x) hx)
    rw [this]
    exact isClosed_iInter fun r' ↦ isClosed_iInter fun hr' ↦
      hT.smul_of_ne_zero (hr.trans_lt hr').ne'

/-- For a closed set `T` star-shaped about zero that absorbs `x`, and for `0 < t`, the gauge of `x`
is at most `t` exactly when `x` lies in the dilate `t • T`. -/
theorem IsClosed.gauge_le_iff_mem_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] {T : Set E} {x : E} {t : ℝ} (hT : IsClosed T)
    (hs : StarConvex ℝ 0 T) (hx : Absorbs ℝ T {x}) (ht : 0 < t) :
    gauge T x ≤ t ↔ x ∈ t • T := by
  refine ⟨fun h ↦ ?_, gauge_le_of_mem ht.le⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  -- For `r > t` the vector `r⁻¹ • x` lies in `T`; let `r` decrease to `t`.
  have hlim : Filter.Tendsto (fun r : ℝ ↦ r⁻¹ • x) (𝓝[>] t) (𝓝 (t⁻¹ • x)) :=
    ((tendsto_inv₀ ht.ne').smul_const x).mono_left nhdsWithin_le_nhds
  refine hT.mem_of_tendsto hlim (eventually_nhdsWithin_of_forall fun r (hr : t < r) ↦ ?_)
  rw [← Set.mem_smul_set_iff_inv_smul_mem₀ (ht.trans hr).ne']
  exact by_contra fun hxr ↦ (h.trans_lt hr).not_ge (le_gauge_of_notMem hs hx hxr)

/-- For a convex body `K` with `0` in its interior and `0 < t`, the gauge of `x` is at most `t`
exactly when `x` lies in the dilate `t • K`. -/
theorem ConvexBody.gauge_le_iff_mem_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ConvexBody E} (hK : 0 ∈ interior (K : Set E)) {t : ℝ} (ht : 0 < t) {x : E} :
    gauge (K : Set E) x ≤ t ↔ x ∈ t • (K : Set E) := by
  rw [gauge_le_iff_mem_smul_closure K.convex (mem_interior_iff_mem_nhds.1 hK) ht,
    K.isClosed.closure_eq]

/-- For a convex body `K` with `0` in its interior, the gauge of `x` is positive exactly when
`x ≠ 0`. -/
theorem ConvexBody.gauge_pos_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ConvexBody E} (hK : 0 ∈ interior (K : Set E)) {x : E} :
    0 < gauge (K : Set E) x ↔ x ≠ 0 :=
  gauge_pos (absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 hK))
    ((NormedSpace.isVonNBounded_iff ℝ).2 K.isBounded)
