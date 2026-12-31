/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import TauCeti.Analysis.Convex.EffectiveDomain.Basic
public import TauCeti.Analysis.Convex.Intrinsic
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Convex.EffectiveDomain.Intrinsic
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Convex.Quasiconvex
import TauCeti.Analysis.Convex.Radial.Projection
import TauCeti.Analysis.Normed.Module.DiamFrontier
import TauCeti.Topology.Bornology.Basic
import TauCeti.Topology.MetricSpace.Equicontinuity
import TauCeti.Topology.MetricSpace.Holder

/-!
# Continuity of convex and strongly convex functions

A function `Φ : ℝ → ℝ` that is convex and monotone on `[a, ∞)` is continuous there, including at
the endpoint `a` (`ConvexOn.continuousOn_Ici_of_monotoneOn`). Convexity alone gives continuity on
`(a, ∞)`; monotonicity squeezes `Φ` at `a` between `Φ a` and the chord from `a` to `a + 1`.

A function that is strongly convex on an open subset of a finite-dimensional real inner product
space, with a modulus of either sign, is continuous there (`StrongConvexOn.continuousOn`): it
differs from a convex function by a multiple of `‖x‖ ^ 2`.

A function convex on a closed subset of a finite-dimensional real normed space is continuous there
as soon as it is continuous along the frontier and lower semicontinuous at the frontier points
(`ConvexOn.continuousOn_of_continuousOn_frontier`): near the frontier, convexity along the rays
from an interior point bounds it above.

For a function `u` convex on the closure of a bounded set and zero on the frontier, a modulus of
continuity at the frontier is a global one: extended by zero, `u` varies between two points at
distance `d` by at most `-u z`, for some point `z` within `d` of the complement
(`ConvexOn.exists_infDist_compl_le_abs_indicator_sub_le`).

A family of convex functions on an open subset of a real normed space, uniformly bounded near each
point, is equicontinuous there (`TauCeti.equicontinuousOn_of_convexOn`): the functions share a
Lipschitz constant on a smaller ball.

For an `EReal`-valued function with convex real epigraph on a finite-dimensional real normed
space, `TauCeti.continuousWithinAt_affineSpan_of_mem_intrinsicInterior` gives continuity on the
relative interior of its effective domain, relative to the affine span of that domain. Its proof
is adapted from B. Braams, `lean-CKMA`, `CKMA/Analysis/Convex/Duality/SumIntrinsic.lean`.
-/

public section

open Filter Metric Set

open scoped Topology

namespace ConvexOn

/-- A monotone function that is convex on `[a, ∞)` is continuous there, including at `a`. -/
theorem continuousOn_Ici_of_monotoneOn {a : ℝ} {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Ici a) Φ)
    (hΦm : MonotoneOn Φ (Ici a)) : ContinuousOn Φ (Ici a) := by
  refine hΦ.continuousOn_Ici ?_
  have hub : Tendsto (fun t : ℝ ↦ Φ a + (t - a) * (Φ (a + 1) - Φ a)) (𝓝[Ici a] a)
      (𝓝 (Φ a)) := by
    have hc : Continuous fun t : ℝ ↦ Φ a + (t - a) * (Φ (a + 1) - Φ a) := by fun_prop
    simpa using (hc.tendsto a).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hΦm (mem_Ici.2 le_rfl) ht ht
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iic_mem_nhds (lt_add_one a))] with t ht ht1
    have h := hΦ.2 (mem_Ici.2 le_rfl) (mem_Ici.2 (lt_add_one a).le)
      (sub_nonneg.2 (sub_le_iff_le_add'.2 (mem_Iic.1 ht1))) (sub_nonneg.2 (mem_Ici.1 ht))
      (by ring)
    have hpt : (1 - (t - a)) • a + (t - a) • (a + 1) = t := by
      simp only [smul_eq_mul]
      ring
    rw [hpt] at h
    simp only [smul_eq_mul] at h
    linarith

/-- **Continuity up to the frontier.** Let `f` be convex on a closed subset `K` of a
finite-dimensional real normed space. If the restriction of `f` to the frontier is continuous and
`f` is lower semicontinuous on `K` at each frontier point, then `f` is continuous on `K`.

Lower semicontinuity cannot be dropped: on `[0, 1]`, the indicator function of `{1}` is convex and
its restriction to the frontier is continuous. -/
theorem continuousOn_of_continuousOn_frontier {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} {f : E → ℝ} (hf : ConvexOn ℝ K f)
    (hK : IsClosed K) (hfr : ContinuousOn f (frontier K))
    (hlsc : ∀ z ∈ frontier K, LowerSemicontinuousWithinAt f K z) : ContinuousOn f K := by
  intro z hz
  by_cases hzi : z ∈ interior K
  · exact (hf.continuousOn_interior.continuousAt
      (isOpen_interior.mem_nhds hzi)).continuousWithinAt
  have hzf : z ∈ frontier K := ⟨subset_closure hz, hzi⟩
  obtain hint | ⟨p, hp⟩ := (interior K).eq_empty_or_nonempty
  · have hKf : frontier K = K := by rw [hK.frontier_eq, hint, sdiff_empty]
    simpa only [hKf] using hfr z hzf
  refine tendsto_order.2 ⟨hlsc z hzf, fun c hc ↦ ?_⟩
  have h := TauCeti.eventually_forall_convexOn_lt (M := f p) hf.1 (mem_interior_iff_mem_nhds.1 hp)
    hzf (hfr z hzf).upperSemicontinuousWithinAt hc
  rw [hK.closure_eq] at h
  exact h.mono fun x hx ↦ hx f hf le_rfl fun _ _ ↦ le_rfl

/-- **A modulus of continuity at the frontier is a global one.** Let `u` be convex on the closure of
a bounded set `Ω` and zero on the frontier, and extend `u` by zero off `Ω`. The oscillation between
two points at distance `d` is at most `-u z` for some point `z` at distance at most `d` from the
complement of `Ω`. -/
theorem exists_infDist_compl_le_abs_indicator_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {Ω : Set E} {u : E → ℝ} (hu : ConvexOn ℝ (closure Ω) u)
    (hb : Bornology.IsBounded Ω) (h0 : ∀ z ∈ frontier Ω, u z = 0) (x y : E) :
    ∃ z, infDist z Ωᶜ ≤ dist x y ∧ |Ω.indicator u x - Ω.indicator u y| ≤ -Ω.indicator u z := by
  have hle : ∀ z, Ω.indicator u z ≤ 0 := indicator_nonpos fun z hz ↦
    hu.quasiconvexOn.le_of_forall_frontier_le hb (fun z hz ↦ (h0 z hz).le) (subset_closure hz)
  -- By symmetry it suffices to bound the difference from above.
  suffices H : ∀ x y, ∃ z, infDist z Ωᶜ ≤ dist x y ∧
      Ω.indicator u x - Ω.indicator u y ≤ -Ω.indicator u z by
    rcases le_total (Ω.indicator u y) (Ω.indicator u x) with h | h
    · simpa only [abs_of_nonneg (sub_nonneg.2 h)] using H x y
    · simpa only [abs_of_nonpos (sub_nonpos.2 h), neg_sub, dist_comm x y] using H y x
  intro x y
  by_cases hx : x ∈ Ω
  swap
  · exact ⟨y, dist_comm x y ▸ infDist_le_dist_of_mem hx, by simp [indicator_of_notMem hx]⟩
  by_cases hy : y ∈ Ω
  swap
  · exact ⟨y, (infDist_zero_of_mem hy).trans_le dist_nonneg, by
      simpa [indicator_of_notMem hy] using hle x⟩
  rcases eq_or_ne x y with rfl | hxy
  · obtain ⟨z, hz⟩ := hb.nonempty_compl
    exact ⟨z, (infDist_zero_of_mem hz).trans_le dist_nonneg, by simp [indicator_of_notMem hz]⟩
  -- The ray from `y` through `x` meets the frontier at `a = x + s • (x - y)`. The points `x` and
  -- `z = y + s • (x - y)` are complementary points of the segment `[a, y]`, and `a - z = x - y`.
  obtain ⟨s, hs, ha⟩ := hb.exists_add_smul_mem_frontier hx (sub_ne_zero.2 hxy)
  set a := x + s • (x - y)
  set z := y + s • (x - y)
  have ht : (1 + s)⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  have hxa : AffineMap.lineMap y a (1 + s)⁻¹ = x := by
    rw [AffineMap.lineMap_apply_module']
    match_scalars <;> field_simp
    ring
  have hza : AffineMap.lineMap a y (1 + s)⁻¹ = z := by
    rw [AffineMap.lineMap_apply_module']
    match_scalars <;> field_simp <;> ring
  have key := hu.map_lineMap_add_map_lineMap_le (frontier_subset_closure ha) (subset_closure hy) ht
  have hzc := hu.1.lineMap_mem (frontier_subset_closure ha) (subset_closure hy) ht
  rw [hxa, h0 a ha, hza] at key
  rw [hza] at hzc
  refine ⟨z, ?_, ?_⟩
  · rw [frontier_eq_closure_inter_closure] at ha
    exact infDist_closure.symm.trans_le <| (infDist_le_dist_of_mem ha.2).trans_eq <| by
      rw [dist_add_right, dist_comm]
  · have hz : Ω.indicator u z = u z := indicator_apply_eq_self.2 fun hzΩ ↦
      h0 z ⟨hzc, fun h ↦ hzΩ (interior_subset h)⟩
    rw [indicator_of_mem hx, indicator_of_mem hy, hz]
    linarith

end ConvexOn

/-- A function that is `m`-strongly convex on an open subset of a finite-dimensional real inner
product space is continuous there, for a modulus `m` of either sign. -/
theorem StrongConvexOn.continuousOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} {m : ℝ} {f : E → ℝ} (hf : StrongConvexOn s m f)
    (hs : IsOpen s) : ContinuousOn f s := by
  have hg := (strongConvexOn_iff_convex.1 hf).continuousOn hs
  have hq : ContinuousOn (fun x : E ↦ m / 2 * ‖x‖ ^ 2) s := by fun_prop
  exact (hg.add hq).congr fun x _ ↦ by simp

namespace TauCeti

/-- A family of convex functions on an open subset of a real normed space that is uniformly bounded
near each point is equicontinuous there. -/
theorem equicontinuousOn_of_convexOn {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {F : ι → E → ℝ} (hΩ : IsOpen Ω) (hF : ∀ i, ConvexOn ℝ Ω (F i))
    (hbd : ∀ x ∈ Ω, ∃ M, ∀ᶠ y in 𝓝 x, ∀ i, |F i y| ≤ M) : EquicontinuousOn F Ω := by
  refine equicontinuousOn_of_forall_holderOnWith one_pos fun x hx ↦ ?_
  obtain ⟨M, hM⟩ := hbd x hx
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (hM.and (hΩ.mem_nhds hx))
  have hL (i : ι) :
      LipschitzOnWith (2 * M / (r / 2)).toNNReal (F i) (Metric.ball x (r - r / 2)) :=
    ((hF i).subset (fun y hy ↦ (h y hy).2) (convex_ball x r)).lipschitzOnWith_of_abs_le
      (half_pos hr) fun y hy ↦ (h y hy).1 i
  exact ⟨_, _, nhdsWithin_le_nhds (Metric.ball_mem_nhds x (by linarith)),
    fun i ↦ (hL i).holderOnWith⟩

section Continuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → EReal}

/-- **Continuity on the relative interior.** A function `f : E → EReal` with convex real epigraph
on a finite-dimensional real normed space is continuous, relative to the affine span of its
effective domain, at every point of the relative interior of that domain. -/
theorem continuousWithinAt_affineSpan_of_mem_intrinsicInterior
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) {x : E}
    (hx : x ∈ intrinsicInterior ℝ {x | f x ≠ ⊤}) :
    ContinuousWithinAt f (affineSpan ℝ {x | f x ≠ ⊤}) x := by
  set D := {x | f x ≠ ⊤}
  have hnhds := intrinsicInterior_mem_nhdsWithin_affineSpan hx
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hnhds
  by_cases hbot : ∀ y, f y ≠ ⊥
  · -- On the relative interior `f` is the real convex function `(f ·).toReal`, continuous there.
    exact (continuous_coe_real_ereal.continuousAt.comp_continuousWithinAt
      ((convexOn_toReal hf hbot).continuousOn_intrinsicInterior x hx)).congr
      (fun y hy ↦ (EReal.coe_toReal (intrinsicInterior_subset hy) (hbot y)).symm)
      (EReal.coe_toReal (intrinsicInterior_subset hx) (hbot x)).symm
  -- Otherwise `f z = ⊥` for some `z`, so `f` is `⊥` on the relative interior.
  obtain ⟨z, hz⟩ := not_forall_not.1 hbot
  have hri (y : E) (hy : y ∈ intrinsicInterior ℝ D) : f y = ⊥ :=
    hf.apply_eq_bot_of_mem_intrinsicInterior hz hy
  exact continuousWithinAt_const.congr hri (hri x hx)

end Continuity

end TauCeti
