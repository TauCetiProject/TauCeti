/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Little.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The cusp is at distance one from the little Hölder space

For `0 < α ≤ 1`, the cusp `x ↦ ‖x‖ ^ α` has `α`-Hölder difference quotient
`‖x‖ ^ α / ‖x‖ ^ α = 1` between `0` and every other point. A function `g` whose quotients at a
point `x₀`, `dist (g x) (g x₀) / dist x x₀ ^ α`, tend to `0` cannot cancel this: if `f` has
quotient exactly `1` at `x₀` (`dist (f x) (f x₀) = dist x x₀ ^ α` near `x₀`), then on every
neighbourhood of `x₀` the `α`-Hölder constant of `f - g` is at least `1`
(`TauCeti.one_le_of_holderOnWith_sub`). The quotients of `g` at `x₀` tend to `0`

* when `g` is little `α`-Hölder (`TauCeti.MemLittleHolder.tendsto_dist_div_rpow_nhdsNE`), and
* when `α < 1` and `g` is differentiable at `x₀`, since then `dist (g x) (g x₀)` is
  `O(dist x x₀)` (`DifferentiableAt.tendsto_dist_div_rpow_nhdsNE`).

For the truncated cusp `f = min (‖x‖ ^ α) 1 • v` along a unit vector `v`
(`TauCeti.HolderSpace.truncatedCusp`), a bounded `α`-Hölder function which is not little Hölder,
this gives `1 ≤ ‖f - g‖` in the Hölder norm `sup ‖·‖ + [·]_α` for every element `g` of the little
Hölder space `h^{0,α}` (`TauCeti.HolderSpace.one_le_norm_truncatedCusp_sub`), so its distance to
that closed subspace is at least `1` (`TauCeti.HolderSpace.one_le_infDist_truncatedCusp`). In
particular, for `α < 1`, the truncated cusp cannot be approximated in the Hölder norm by smooth
functions, which lie in `h^{0,α}` (`TauCeti.HolderSpace.littleHolder_eq_closure`), nor by any
Hölder function differentiable at `0`
(`TauCeti.HolderSpace.one_le_norm_truncatedCusp_sub_of_differentiableAt`). The bound `1` is the
Hölder seminorm of the cusp itself near `0`, and it is attained by `g = 0` on a small enough
neighbourhood (`TauCeti.holderOnWith_abs_rpow_Ioo_iff`).

## Main results

* `TauCeti.one_le_of_holderOnWith_sub`: a function with quotient `1` at `x₀`, minus one whose
  quotients at `x₀` tend to `0`, has `α`-Hölder constant at least `1` near `x₀`.
* `TauCeti.HolderSpace.one_le_norm_truncatedCusp_sub`,
  `TauCeti.HolderSpace.one_le_infDist_truncatedCusp`: the truncated cusp is at distance at least
  `1` from the little Hölder space.
* `TauCeti.HolderSpace.one_le_norm_truncatedCusp_sub_of_differentiableAt`: for `α < 1`, the
  truncated cusp is at distance at least `1` from every Hölder function differentiable at `0`.

## References

* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Birkhäuser
  (1995), Chapter 0 (little Hölder spaces as closures of smooth functions).
-/

public section

noncomputable section

open Filter Metric Set
open scoped NNReal Topology

namespace TauCeti

variable {α : ℝ≥0}

/-! ### Hölder quotients at a point -/

/-- The `α`-Hölder difference quotients of a little `α`-Hölder function at every point tend to
`0`. -/
theorem MemLittleHolder.tendsto_dist_div_rpow_nhdsNE {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : MemLittleHolder α f) (x₀ : X) :
    Tendsto (fun x ↦ dist (f x) (f x₀) / dist x x₀ ^ (α : ℝ)) (𝓝[≠] x₀) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, h⟩ := memLittleHolder_iff.1 hf (ε / 2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x₀ hδ)]
    with x hx hxδ
  have hpos : 0 < dist x x₀ ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.2 hx) _
  rw [Real.dist_0_eq_abs, abs_of_nonneg (div_nonneg dist_nonneg hpos.le), div_lt_iff₀ hpos]
  linarith [h x x₀ hxδ, mul_lt_mul_of_pos_right (half_lt_self hε) hpos]

/-- For `α < 1`, the `α`-Hölder difference quotients at `x₀` of a function differentiable at `x₀`
tend to `0`: they are `O(dist x x₀ ^ (1 - α))`. -/
theorem _root_.DifferentiableAt.tendsto_dist_div_rpow_nhdsNE {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x₀ : E}
    (hf : DifferentiableAt ℝ f x₀) (hα : α < 1) :
    Tendsto (fun x ↦ dist (f x) (f x₀) / dist x x₀ ^ (α : ℝ)) (𝓝[≠] x₀) (𝓝 0) := by
  have hα' : (0 : ℝ) < 1 - α := sub_pos.2 (by exact_mod_cast hα)
  obtain ⟨C, hC⟩ := hf.isBigO_sub.bound
  -- The bound `C dist x x₀ ^ (1 - α)` tends to `0`.
  have hlim : Tendsto (fun x ↦ C * dist x x₀ ^ (1 - (α : ℝ))) (𝓝[≠] x₀) (𝓝 0) := by
    have hd : Tendsto (fun x ↦ dist x x₀) (𝓝 x₀) (𝓝 0) :=
      (continuous_id.dist continuous_const).tendsto' x₀ 0 (dist_self x₀)
    have h := ((Real.continuous_rpow_const hα'.le).tendsto 0).comp hd
    rw [Real.zero_rpow hα'.ne'] at h
    simpa using (h.const_mul C).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun x ↦ by positivity) ?_ hlim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hC] with x hx hxC
  have hd : 0 < dist x x₀ := dist_pos.2 hx
  have hpos : 0 < dist x x₀ ^ (α : ℝ) := Real.rpow_pos_of_pos hd _
  rw [div_le_iff₀ hpos, mul_assoc, ← Real.rpow_add hd, sub_add_cancel, Real.rpow_one,
    dist_eq_norm, dist_eq_norm]
  exact hxC

/-- **Hölder quotients that tend to zero do not cancel a quotient one.** Let `f` have `α`-Hölder
difference quotient `1` at `x₀`, `dist (f x) (f x₀) = dist x x₀ ^ α` for `x ≠ x₀` near `x₀`, as the
cusp `‖x‖ ^ α` has at `0`, and let the quotients `dist (g x) (g x₀) / dist x x₀ ^ α` of `g` tend to
`0`. Then on every neighbourhood of `x₀` the `α`-Hölder constant of `f - g` is at least `1`. -/
theorem one_le_of_holderOnWith_sub {X Y : Type*} [MetricSpace X] [SeminormedAddCommGroup Y]
    {f g : X → Y} {x₀ : X} [(𝓝[≠] x₀).NeBot] {C : ℝ≥0} {s : Set X} (hs : s ∈ 𝓝 x₀)
    (hf : ∀ᶠ x in 𝓝[≠] x₀, dist (f x) (f x₀) = dist x x₀ ^ (α : ℝ))
    (hg : Tendsto (fun x ↦ dist (g x) (g x₀) / dist x x₀ ^ (α : ℝ)) (𝓝[≠] x₀) (𝓝 0))
    (h : HolderOnWith C α (fun x ↦ f x - g x) s) : 1 ≤ C := by
  by_contra hC
  have hε : (0 : ℝ) < 1 - C := sub_pos.2 (by exact_mod_cast not_le.1 hC)
  have hs' : ∀ᶠ x in 𝓝[≠] x₀, x ∈ s := mem_nhdsWithin_of_mem_nhds hs
  have hne : ∀ᶠ x in 𝓝[≠] x₀, x ≠ x₀ := self_mem_nhdsWithin
  -- Pick `x ≠ x₀` in `s` where `f` has quotient `1` and `g` has quotient below `1 - C`.
  obtain ⟨x, hxf, hxg, hxs, hx⟩ :=
    (hf.and <| (hg.eventually (gt_mem_nhds hε)).and <| hs'.and hne).exists
  have hpos : 0 < dist x x₀ ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.2 hx) _
  rw [div_lt_iff₀ hpos] at hxg
  have h₁ := h.dist_le hxs (mem_of_mem_nhds hs)
  have h₂ : dist (f x) (f x₀) ≤ dist (f x - g x) (f x₀ - g x₀) + dist (g x) (g x₀) := by
    simpa using dist_add_add_le (f x - g x) (g x) (f x₀ - g x₀) (g x₀)
  rw [hxf] at h₂
  linarith

/-! ### The truncated cusp -/

namespace HolderSpace

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (hα0 : 0 < α) (hα1 : α ≤ 1) {v : Y} (hv : ‖v‖ = 1)

omit [NormedSpace ℝ E] [Nontrivial E] in
include hα0 hα1 hv in
/-- The truncated cusp has `α`-Hölder difference quotient `1` at `0`. -/
private theorem eventually_dist_truncatedCusp :
    ∀ᶠ x in 𝓝[≠] (0 : E), dist ((truncatedCusp hα0 hα1 hv : HolderSpace α E Y) x)
      ((truncatedCusp hα0 hα1 hv : HolderSpace α E Y) 0) = dist x 0 ^ (α : ℝ) := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : E) one_pos)] with x hx
  have h0 : (truncatedCusp hα0 hα1 hv : HolderSpace α E Y) 0 = 0 := by
    simp [Real.zero_rpow (NNReal.coe_pos.2 hα0).ne']
  rw [h0, dist_zero_right, dist_zero_right]
  exact eqOn_norm_truncatedCusp hα0 hα1 hv hx

include hα0 hα1 hv in
/-- The truncated cusp is at distance at least `1` in the Hölder norm from every `α`-Hölder
function whose `α`-Hölder difference quotients at `0` tend to `0`. -/
theorem one_le_norm_truncatedCusp_sub_of_tendsto {g : HolderSpace α E Y}
    (hg : Tendsto (fun x ↦ dist (g x) (g 0) / dist x 0 ^ (α : ℝ)) (𝓝[≠] (0 : E)) (𝓝 0)) :
    1 ≤ ‖truncatedCusp hα0 hα1 hv - g‖ := by
  set f : HolderSpace α E Y := truncatedCusp hα0 hα1 hv
  -- The values of `f - g` are the differences of the values (`HolderSpace.sub_apply`).
  have h : HolderOnWith ‖f - g‖₊ α (fun x ↦ f x - g x) univ :=
    (f - g).holderWith_nnnorm.holderOnWith univ
  exact_mod_cast one_le_of_holderOnWith_sub univ_mem
    (eventually_dist_truncatedCusp hα0 hα1 hv) hg h

include hα0 hα1 hv in
/-- **The truncated cusp is at distance at least `1` from the little Hölder space**: for every
element `g` of `h^{0,α}`, the Hölder norm of `truncatedCusp - g` is at least `1`. -/
theorem one_le_norm_truncatedCusp_sub {g : HolderSpace α E Y} (hg : g ∈ littleHolder α E Y) :
    1 ≤ ‖truncatedCusp hα0 hα1 hv - g‖ :=
  one_le_norm_truncatedCusp_sub_of_tendsto hα0 hα1 hv
    ((mem_littleHolder_iff.1 hg).tendsto_dist_div_rpow_nhdsNE 0)

include hα0 hα1 hv in
/-- The distance from the truncated cusp to the little Hölder space `h^{0,α}` is at least `1`. -/
theorem one_le_infDist_truncatedCusp :
    1 ≤ infDist (truncatedCusp hα0 hα1 hv) (littleHolder α E Y : Set (HolderSpace α E Y)) := by
  by_contra h
  obtain ⟨g, hg, hlt⟩ :=
    (infDist_lt_iff ⟨0, (littleHolder α E Y).zero_mem⟩).1 (not_le.1 h)
  rw [dist_eq_norm] at hlt
  exact (one_le_norm_truncatedCusp_sub hα0 hα1 hv hg).not_gt hlt

include hα0 hv in
/-- **Smooth functions do not approximate the truncated cusp.** For `0 < α < 1`, the truncated cusp
is at distance at least `1` in the Hölder norm from every `α`-Hölder function differentiable at
`0`. -/
theorem one_le_norm_truncatedCusp_sub_of_differentiableAt (hα : α < 1) {g : HolderSpace α E Y}
    (hg : DifferentiableAt ℝ g 0) : 1 ≤ ‖truncatedCusp hα0 hα.le hv - g‖ :=
  one_le_norm_truncatedCusp_sub_of_tendsto hα0 hα.le hv (hg.tendsto_dist_div_rpow_nhdsNE hα)

end HolderSpace

end TauCeti
