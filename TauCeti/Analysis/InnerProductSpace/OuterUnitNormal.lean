/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Normed.Affine.Isometry.Basic
import TauCeti.Topology.Algebra.Module.AddSMul
import TauCeti.Topology.Frontier

/-!
# The pointwise outer unit normal of a set

A vector `n` of a real inner product space is an **outer unit normal** of a set `Ω` at a point `x`
(`Set.IsOuterUnitNormalAt`) if

* `‖n‖ = 1`;
* `n` points out of `Ω`: for small `t > 0` the point `x - t n` lies in `Ω` and `x + t n` lies
  outside the closure of `Ω`;
* `n` is orthogonal to the frontier of `Ω` at `x`: `⟪n, y - x⟫ / ‖y - x‖ → 0` as `y → x` along
  `frontier Ω`.

`Set.outerUnitNormal Ω x` chooses an outer unit normal at `x`, and is `0` where there is none.
This is the classical normal of a boundary, defined at every point. It is distinct from the
measure-theoretic outer normal `TauCeti.outerNormal` of a set of finite perimeter, which is
defined through the perimeter measure and only almost everywhere on the reduced boundary.

The direction condition singles out one of the two unit normals of a hypersurface: `n` and `-n`
are never both outer unit normals (`Set.IsOuterUnitNormalAt.not_isOuterUnitNormalAt_neg`). The
orthogonality condition makes an outer unit normal orthogonal to every tangent vector of the
frontier: if `c s` lies in `frontier Ω` and `(c s - x) / s → d` as `s → 0⁺`, then `⟪n, d⟫ = 0`
(`Set.IsOuterUnitNormalAt.inner_eq_zero_of_tendsto`). When the frontier is a hypersurface these
two facts pin the outer unit normal down. Outer unit normals are transported by affine isometries
(`AffineIsometryEquiv.isOuterUnitNormalAt_preimage_iff`), so they can be computed in boundary
charts. The outer unit normal of a ball at a point of its sphere is the radial unit vector
(`TauCeti.isOuterUnitNormalAt_ball`).

## Main declarations

* `Set.IsOuterUnitNormalAt`: `n` is an outer unit normal of `Ω` at `x`.
* `Set.outerUnitNormal`: the outer unit normal of `Ω` at `x`, and `0` where there is none.
* `Set.IsOuterUnitNormalAt.outerUnitNormal_eq`, `Set.outerUnitNormal_eq_of_iff`: an outer unit
  normal which is the only one is `Set.outerUnitNormal Ω x`.
* `Set.IsOuterUnitNormalAt.mem_frontier`: outer unit normals only exist on the frontier, so
  `Set.outerUnitNormal Ω x = 0` off it (`Set.outerUnitNormal_eq_zero_of_notMem_frontier`).
* `Set.IsOuterUnitNormalAt.inner_eq_zero_of_tendsto`: an outer unit normal is orthogonal to the
  tangent vectors of the frontier.
* `Set.IsOuterUnitNormalAt.eventually_sub_smul_mem_interior`: the points `x - t n` with `t > 0`
  small are interior points.
* `Set.IsOuterUnitNormalAt.compl_closure`: the outer unit normal of the exterior is the inner one.
* `Set.IsOuterUnitNormalAt.ball_subset`: where the frontier leaves its tangent plane at most
  quadratically, a set contains a ball touching the frontier.
* `Set.IsOuterUnitNormalAt.eq_one_of_smul`: an outer unit normal is the only outer unit normal in
  its own direction.
* `AffineIsometryEquiv.isOuterUnitNormalAt_preimage_iff`: transport by affine isometries.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, §2.5 (the normal of a `C²`
  boundary).
* S. A. Sauter and C. Schwab, *Boundary Element Methods*, Springer, 2011, §2.7 (the normal of a
  Lipschitz boundary).
-/

public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

namespace Set

/-- `n` is an **outer unit normal** of `Ω` at `x`: it is a unit vector, for small `t > 0` the
point `x - t n` lies in `Ω` and `x + t n` lies outside the closure of `Ω`, and `n` is orthogonal
to the frontier of `Ω` at `x`, in the sense that `⟪n, y - x⟫ / ‖y - x‖ → 0` as `y → x` along
`frontier Ω`. -/
def IsOuterUnitNormalAt (Ω : Set F) (x n : F) : Prop :=
  ‖n‖ = 1 ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), x - t • n ∈ Ω ∧ x + t • n ∉ closure Ω) ∧
    Tendsto (fun y ↦ ⟪n, y - x⟫ / ‖y - x‖) (𝓝[frontier Ω \ {x}] x) (𝓝 0)

/-- Unfolding `Set.IsOuterUnitNormalAt` into its three conditions. -/
theorem isOuterUnitNormalAt_iff {Ω : Set F} {x n : F} :
    Ω.IsOuterUnitNormalAt x n ↔
      ‖n‖ = 1 ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), x - t • n ∈ Ω ∧ x + t • n ∉ closure Ω) ∧
        Tendsto (fun y ↦ ⟪n, y - x⟫ / ‖y - x‖) (𝓝[frontier Ω \ {x}] x) (𝓝 0) :=
  Iff.rfl

open Classical in
/-- **The outer unit normal** of `Ω` at `x`: an outer unit normal at `x` when one exists
(`Set.IsOuterUnitNormalAt`), and `0` otherwise. Where the outer unit normal is unique, for
instance at every boundary point of a domain with `C¹` boundary charts, this is that normal
(`Set.IsOuterUnitNormalAt.outerUnitNormal_eq`). -/
def outerUnitNormal (Ω : Set F) (x : F) : F :=
  if h : ∃ n, Ω.IsOuterUnitNormalAt x n then h.choose else 0

variable {Ω : Set F} {x n : F}

/-- Where an outer unit normal exists, `Set.outerUnitNormal Ω x` is one. -/
theorem isOuterUnitNormalAt_outerUnitNormal (h : ∃ n, Ω.IsOuterUnitNormalAt x n) :
    Ω.IsOuterUnitNormalAt x (Ω.outerUnitNormal x) := by
  simp only [outerUnitNormal, h, ↓reduceDIte]
  exact h.choose_spec

/-- Where there is no outer unit normal, `Set.outerUnitNormal Ω x` takes the junk value `0`. -/
theorem outerUnitNormal_eq_zero (h : ¬∃ n, Ω.IsOuterUnitNormalAt x n) :
    Ω.outerUnitNormal x = 0 := by
  simp only [outerUnitNormal, h, ↓reduceDIte]

namespace IsOuterUnitNormalAt

/-- An outer unit normal has norm `1`. -/
theorem norm_eq_one (hn : Ω.IsOuterUnitNormalAt x n) : ‖n‖ = 1 :=
  hn.1

/-- For small `t > 0`, the point `x - t n` lies in `Ω`. -/
theorem eventually_sub_smul_mem (hn : Ω.IsOuterUnitNormalAt x n) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), x - t • n ∈ Ω :=
  hn.2.1.mono fun _ ht ↦ ht.1

/-- For small `t > 0`, the point `x + t n` lies outside the closure of `Ω`. -/
theorem eventually_add_smul_notMem_closure (hn : Ω.IsOuterUnitNormalAt x n) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • n ∉ closure Ω :=
  hn.2.1.mono fun _ ht ↦ ht.2

/-- An outer unit normal is orthogonal to the frontier: `⟪n, y - x⟫ / ‖y - x‖ → 0` as `y → x`
along `frontier Ω`. -/
theorem tendsto_inner_div_norm (hn : Ω.IsOuterUnitNormalAt x n) :
    Tendsto (fun y ↦ ⟪n, y - x⟫ / ‖y - x‖) (𝓝[frontier Ω \ {x}] x) (𝓝 0) :=
  hn.2.2

/-- **A point with an outer unit normal lies on the frontier**: the points `x - t n ∈ Ω` tend to
`x`, and the points `x + t n ∉ closure Ω` keep `x` out of the interior of `Ω`. -/
theorem mem_frontier (hn : Ω.IsOuterUnitNormalAt x n) : x ∈ frontier Ω := by
  have hsub : Tendsto (fun t : ℝ ↦ x - t • n) (𝓝[>] 0) (𝓝 x) :=
    (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
  have hadd : Tendsto (fun t : ℝ ↦ x + t • n) (𝓝[>] 0) (𝓝 x) :=
    (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
  refine ⟨mem_closure_of_tendsto hsub hn.eventually_sub_smul_mem, fun hx ↦ ?_⟩
  obtain ⟨t, hin, hout⟩ :=
    ((hadd.eventually_mem (isOpen_interior.mem_nhds hx)).and
      hn.eventually_add_smul_notMem_closure).exists
  exact hout (subset_closure (interior_subset hin))

/-- An outer unit normal which is the only one at `x` is `Set.outerUnitNormal Ω x`. -/
theorem outerUnitNormal_eq (hn : Ω.IsOuterUnitNormalAt x n)
    (h : ∀ m, Ω.IsOuterUnitNormalAt x m → m = n) : Ω.outerUnitNormal x = n :=
  h _ (isOuterUnitNormalAt_outerUnitNormal ⟨n, hn⟩)

/-- **The two unit normals are distinguished.** If `n` is an outer unit normal, then `-n` is not:
`x - t n` lies in `Ω` for small `t > 0`, while for `-n` it would lie outside the closure of `Ω`. -/
theorem not_isOuterUnitNormalAt_neg (hn : Ω.IsOuterUnitNormalAt x n) :
    ¬Ω.IsOuterUnitNormalAt x (-n) := fun hn' ↦ by
  obtain ⟨t, hin, hout⟩ :=
    (hn.eventually_sub_smul_mem.and hn'.eventually_add_smul_notMem_closure).exists
  rw [smul_neg, ← sub_eq_add_neg] at hout
  exact hout (subset_closure hin)

/-- For small `t > 0`, the point `x - t n` lies in the interior of `Ω`: it lies in `Ω`, and not on
the frontier, to which `n` is orthogonal. -/
theorem eventually_sub_smul_mem_interior (hn : Ω.IsOuterUnitNormalAt x n) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), x - t • n ∈ interior Ω := by
  have hsub : Tendsto (fun t : ℝ ↦ x - t • n) (𝓝[>] 0) (𝓝 x) :=
    (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
  have hfr := hsub.eventually (eventually_nhdsWithin_iff.1
    (hn.tendsto_inner_div_norm.eventually_const_lt (neg_one_lt_zero (R := ℝ))))
  filter_upwards [hfr, hn.eventually_sub_smul_mem, self_mem_nhdsWithin] with t ht hin (ht0 : 0 < t)
  have hn0 : n ≠ 0 := norm_ne_zero_iff.1 (by simp [hn.norm_eq_one])
  by_contra hint
  -- On the frontier, the quotient `⟪n, y - x⟫ / ‖y - x‖` at `y = x - t n` would be `-1`.
  have h := ht ⟨⟨subset_closure hin, hint⟩, by simp [ht0.ne', hn0]⟩
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, hn.norm_eq_one, Real.norm_of_nonneg ht0.le, one_pow, mul_one, neg_div,
    div_self ht0.ne'] at h
  exact lt_irrefl _ h

/-- **The outer unit normal of the exterior is the inner unit normal**: if `n` is an outer unit
normal of `Ω` at `x`, then `-n` is an outer unit normal of `(closure Ω)ᶜ` at `x`. -/
theorem compl_closure (hn : Ω.IsOuterUnitNormalAt x n) :
    (closure Ω)ᶜ.IsOuterUnitNormalAt x (-n) := by
  refine ⟨by rw [norm_neg, hn.norm_eq_one], ?_, ?_⟩
  · filter_upwards [hn.eventually_add_smul_notMem_closure, hn.eventually_sub_smul_mem_interior]
      with t hout hin
    rw [smul_neg, sub_neg_eq_add, ← sub_eq_add_neg, closure_compl, notMem_compl_iff]
    exact ⟨hout, interior_mono subset_closure hin⟩
  · have hsub : frontier (closure Ω)ᶜ \ {x} ⊆ frontier Ω \ {x} := by
      rw [frontier_compl]
      exact sdiff_subset_sdiff_left frontier_closure_subset
    simpa [neg_div] using (hn.tendsto_inner_div_norm.mono_left (nhdsWithin_mono x hsub)).neg

/-- **The interior ball at a frontier point.** Let `n` be an outer unit normal of `Ω` at `x`, and
suppose that near `x` the frontier leaves the tangent plane towards `Ω` at most quadratically:
`⟪n, x - y⟫ ≤ L ‖x - y‖²` for `y ∈ frontier Ω` with `‖x - y‖ < r`. Then for `2 R ≤ r` and
`2 R L ≤ 1` the open ball of radius `R` which touches the frontier at `x` from the inside, centred
at `x - R n`, lies in `Ω`. -/
theorem ball_subset {r L R : ℝ} (hn : Ω.IsOuterUnitNormalAt x n)
    (h : ∀ y ∈ frontier Ω ∩ Metric.ball x r, ⟪n, x - y⟫ ≤ L * ‖x - y‖ ^ 2) (hr : 2 * R ≤ r)
    (hL : 2 * R * L ≤ 1) : Metric.ball (x - R • n) R ⊆ Ω := by
  rcases le_or_gt R 0 with hR | hR
  · simp [Metric.ball_eq_empty.2 hR]
  refine (convex_ball _ _).isPreconnected.subset_of_disjoint_frontier
    (disjoint_left.2 fun y hy hyΩ ↦ ?_) ?_
  · -- A frontier point `y` of the ball has `‖x - y‖² < 2 R ⟪n, x - y⟫ ≤ 2 R L ‖x - y‖²`.
    rw [mem_ball_iff_norm'] at hy
    have hxy : ‖x - y‖ < r := by
      have := norm_add_le (x - R • n - y) (R • n)
      rw [norm_smul, hn.norm_eq_one, Real.norm_of_nonneg hR.le,
        show x - R • n - y + R • n = x - y by abel] at this
      linarith
    have hexp : ‖x - R • n - y‖ ^ 2 = ‖x - y‖ ^ 2 - 2 * (R * ⟪n, x - y⟫) + R ^ 2 := by
      rw [sub_right_comm, norm_sub_sq_real, real_inner_smul_right, norm_smul, hn.norm_eq_one,
        Real.norm_of_nonneg hR.le, mul_one, real_inner_comm]
    have hlt : ‖x - R • n - y‖ ^ 2 < R ^ 2 := by gcongr
    have hle := h y ⟨hyΩ, by rwa [mem_ball_iff_norm']⟩
    nlinarith [sq_nonneg ‖x - y‖]
  · -- The ball meets `Ω` in the points `x - t n` with `t` small.
    obtain ⟨t, ht, ht0, htR⟩ := (hn.eventually_sub_smul_mem.and
      (Ioo_mem_nhdsGT hR)).exists
    refine ⟨x - t • n, ?_, ht⟩
    rw [mem_ball_iff_norm, show x - t • n - (x - R • n) = (R - t) • n by module, norm_smul,
      hn.norm_eq_one, Real.norm_of_nonneg (by linarith)]
    linarith

/-- **An outer unit normal is the only one in its direction**: if `a • n` is also an outer unit
normal, then `a = 1`. Indeed `|a| = 1`, and `a = -1` is excluded by
`Set.IsOuterUnitNormalAt.not_isOuterUnitNormalAt_neg`. -/
theorem eq_one_of_smul {a : ℝ} (hn : Ω.IsOuterUnitNormalAt x n)
    (ha : Ω.IsOuterUnitNormalAt x (a • n)) : a = 1 := by
  have h : |a| = 1 := by
    simpa [norm_smul, hn.norm_eq_one] using ha.norm_eq_one
  rcases abs_eq (zero_le_one' ℝ) |>.1 h with h | h
  · exact h
  · rw [h, neg_one_smul] at ha
    exact absurd ha hn.not_isOuterUnitNormalAt_neg

/-- **An outer unit normal is orthogonal to the tangent vectors of the frontier.** If `c s` lies in
`frontier Ω` for small `s > 0` and `(c s - x) / s → d` as `s → 0⁺`, then `⟪n, d⟫ = 0`. -/
theorem inner_eq_zero_of_tendsto (hn : Ω.IsOuterUnitNormalAt x n) {c : ℝ → F} {d : F}
    (hc : ∀ᶠ s in 𝓝[>] (0 : ℝ), c s ∈ frontier Ω)
    (hd : Tendsto (fun s ↦ s⁻¹ • (c s - x)) (𝓝[>] 0) (𝓝 d)) : ⟪n, d⟫ = 0 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · exact inner_zero_right n
  have hcx : Tendsto c (𝓝[>] 0) (𝓝 x) := TauCeti.tendsto_of_tendsto_inv_smul_sub hd
  -- Eventually `c s ≠ x`, since `(c s - x) / s` tends to `d ≠ 0`.
  have hne : ∀ᶠ s in 𝓝[>] (0 : ℝ), c s ≠ x := by
    filter_upwards [hd.eventually_ne hd0] with s hs hcs
    rw [hcs, sub_self, smul_zero] at hs
    exact hs rfl
  have hc' : Tendsto c (𝓝[>] 0) (𝓝[frontier Ω \ {x}] x) :=
    tendsto_nhdsWithin_iff.2 ⟨hcx, by filter_upwards [hc, hne] with s h1 h2 using ⟨h1, h2⟩⟩
  -- Along the curve the quotient `⟪n, c s - x⟫ / ‖c s - x‖` does not change when `c s - x` is
  -- divided by `s > 0`, so it tends both to `0` and to `⟪n, d⟫ / ‖d‖`.
  have hlim : Tendsto (fun s ↦ ⟪n, s⁻¹ • (c s - x)⟫ / ‖s⁻¹ • (c s - x)‖) (𝓝[>] 0)
      (𝓝 (⟪n, d⟫ / ‖d‖)) :=
    ((continuous_const.inner continuous_id).tendsto d |>.comp hd).div
      ((continuous_norm.tendsto d).comp hd) (norm_ne_zero_iff.2 hd0)
  have hlim' : Tendsto (fun s ↦ ⟪n, s⁻¹ • (c s - x)⟫ / ‖s⁻¹ • (c s - x)‖) (𝓝[>] 0) (𝓝 0) := by
    refine (hn.tendsto_inner_div_norm.comp hc').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [Function.comp_apply, inner_smul_right, norm_smul, Real.norm_of_nonneg (inv_pos.2 hs).le,
      mul_div_mul_left _ _ (inv_ne_zero hs.ne')]
  have := tendsto_nhds_unique hlim hlim'
  rwa [div_eq_zero_iff, or_iff_left (norm_ne_zero_iff.2 hd0)] at this

end IsOuterUnitNormalAt

/-- Off the frontier there is no outer unit normal, so `Set.outerUnitNormal Ω x` is `0`. -/
theorem outerUnitNormal_eq_zero_of_notMem_frontier (hx : x ∉ frontier Ω) :
    Ω.outerUnitNormal x = 0 :=
  outerUnitNormal_eq_zero fun ⟨_, hn⟩ ↦ hx hn.mem_frontier

/-- If `n` is the only outer unit normal of `Ω` at `x`, then `Set.outerUnitNormal Ω x = n`. -/
theorem outerUnitNormal_eq_of_iff (h : ∀ m, Ω.IsOuterUnitNormalAt x m ↔ m = n) :
    Ω.outerUnitNormal x = n :=
  ((h n).2 rfl).outerUnitNormal_eq fun m hm ↦ (h m).1 hm

end Set

namespace AffineIsometryEquiv

variable {Ω : Set G} {x n : F}

/-- An outer unit normal of `Ω` at `e x` pulls back along an affine isometry `e` to an outer unit
normal of `e ⁻¹' Ω` at `x`. -/
private theorem isOuterUnitNormalAt_preimage (e : F ≃ᵃⁱ[ℝ] G)
    (h : Ω.IsOuterUnitNormalAt (e x) (e.linearIsometryEquiv n)) :
    (e ⁻¹' Ω).IsOuterUnitNormalAt x n := by
  have hmap : ∀ y, e y - e x = e.linearIsometryEquiv (y - x) := fun y ↦ by
    simpa using (e.map_vsub y x).symm
  have hadd : ∀ t : ℝ, e (x + t • n) = e x + t • e.linearIsometryEquiv n := fun t ↦ by
    rw [← sub_eq_iff_eq_add', hmap, add_sub_cancel_left, map_smul]
  have hsub : ∀ t : ℝ, e (x - t • n) = e x - t • e.linearIsometryEquiv n := fun t ↦ by
    rw [sub_eq_add_neg, ← neg_smul, hadd, neg_smul, ← sub_eq_add_neg]
  refine ⟨by simpa using h.norm_eq_one, ?_, ?_⟩
  · filter_upwards [h.2.1] with t ht
    refine ⟨by rw [mem_preimage, hsub]; exact ht.1, fun hcl ↦ ht.2 ?_⟩
    rw [← hadd]
    exact e.continuous.closure_preimage_subset Ω hcl
  · have he : Tendsto e (𝓝[frontier (e ⁻¹' Ω) \ {x}] x) (𝓝[frontier Ω \ {e x}] (e x)) :=
      e.continuous.continuousWithinAt.tendsto_nhdsWithin fun y ⟨hy, hyx⟩ ↦
        ⟨e.continuous.frontier_preimage_subset Ω hy, fun hey ↦ hyx (e.injective hey)⟩
    refine (h.tendsto_inner_div_norm.comp he).congr fun y ↦ ?_
    rw [Function.comp_apply, hmap, LinearIsometryEquiv.inner_map_map,
      LinearIsometryEquiv.norm_map]

/-- **Outer unit normals are transported by affine isometries**: `n` is an outer unit normal of
`e ⁻¹' Ω` at `x` exactly when its image under the linear part of `e` is an outer unit normal of
`Ω` at `e x`. -/
theorem isOuterUnitNormalAt_preimage_iff (e : F ≃ᵃⁱ[ℝ] G) :
    (e ⁻¹' Ω).IsOuterUnitNormalAt x n ↔ Ω.IsOuterUnitNormalAt (e x) (e.linearIsometryEquiv n) := by
  refine ⟨fun h ↦ ?_, isOuterUnitNormalAt_preimage e⟩
  have h' := isOuterUnitNormalAt_preimage (Ω := e ⁻¹' Ω) (x := e x) (n := e.linearIsometryEquiv n)
    e.symm (by rwa [e.symm_apply_apply, linearIsometryEquiv_symm,
      LinearIsometryEquiv.symm_apply_apply])
  rwa [← preimage_comp, show ⇑e ∘ ⇑e.symm = id from funext e.apply_symm_apply, preimage_id] at h'

end AffineIsometryEquiv

namespace TauCeti

open Metric

/-- **The outer unit normal of a ball** at a point `x` of its sphere is the radial unit vector
`(x - c) / r`. Along the sphere `⟪x - c, y - x⟫ = -‖y - x‖² / 2`, which gives the orthogonality. -/
theorem isOuterUnitNormalAt_ball {c x : F} {r : ℝ} (hr : 0 < r) (hx : x ∈ sphere c r) :
    (ball c r).IsOuterUnitNormalAt x (r⁻¹ • (x - c)) := by
  rw [mem_sphere_iff_norm] at hx
  -- Moving from `x` along the radius by `t` changes the distance to `c` by `t`.
  have hdist : ∀ s : ℝ, 0 ≤ 1 + s / r → ‖x + s • (r⁻¹ • (x - c)) - c‖ = r + s := fun s hs ↦ by
    rw [add_sub_right_comm, smul_smul, show x - c + (s * r⁻¹) • (x - c) = (1 + s / r) • (x - c) by
      rw [add_smul, one_smul, div_eq_mul_inv], norm_smul, hx, Real.norm_of_nonneg hs]
    field_simp
  refine ⟨by rw [norm_smul, hx, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_cancel₀ hr.ne'],
    ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hr] with t ⟨ht0, htr⟩
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, sub_eq_add_neg x, ← neg_smul, hdist _ ?_]
      · linarith
      · rw [neg_div, ← sub_eq_add_neg, sub_nonneg, div_le_one hr]
        exact htr.le
    · rw [closure_ball c hr.ne', mem_closedBall, dist_eq_norm, hdist _ (by positivity), not_le]
      linarith
  · rw [frontier_ball c hr.ne']
    have h0 : Tendsto (fun y ↦ -(2 * r)⁻¹ * ‖y - x‖) (𝓝[sphere c r \ {x}] x) (𝓝 0) := by
      have h : Continuous fun y ↦ -(2 * r)⁻¹ * ‖y - x‖ := by fun_prop
      simpa using (h.tendsto x).mono_left nhdsWithin_le_nhds
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    replace hy := mem_sphere_iff_norm.1 hy.1
    -- On the sphere, `‖y - c‖² = ‖x - c‖²` gives `⟪x - c, y - x⟫ = -‖y - x‖² / 2`.
    have hinner : ⟪x - c, y - x⟫ = -‖y - x‖ ^ 2 / 2 := by
      have h := norm_add_sq_real (y - x) (x - c)
      rw [sub_add_sub_cancel, hy, hx, real_inner_comm] at h
      linarith
    rcases eq_or_ne ‖y - x‖ 0 with h | h
    · simp [h]
    · rw [real_inner_smul_left, hinner]
      field_simp

end TauCeti
