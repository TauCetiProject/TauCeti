/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Cusp
public import TauCeti.Analysis.Holder.Little.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The cusp is at distance one from the little Hölder space

For `0 < α ≤ 1`, the cusp `x ↦ ‖x‖ ^ α` has `α`-Hölder difference quotient
`‖x‖ ^ α / ‖x‖ ^ α = 1` between `0` and every other point. A function `g` whose quotients at a
point `x₀`, `dist (g x) (g x₀) / dist x x₀ ^ α`, tend to `0` cannot cancel this: if `f` has
quotient at least `1` at `x₀` (`dist x x₀ ^ α ≤ dist (f x) (f x₀)` near `x₀`), then on every
neighbourhood of `x₀` the `α`-Hölder constant of `f - g` is at least `1`
(`TauCeti.one_le_of_holderOnWith_sub`). This applies when `g` is little `α`-Hölder
(`TauCeti.MemLittleHolder.tendsto_dist_div_rpow_nhdsNE`).

For the truncated cusp `f = min (‖x‖ ^ α) 1 • v` along a unit vector `v`
(`TauCeti.HolderSpace.truncatedCusp`), a bounded `α`-Hölder function which is not little Hölder,
this gives `1 ≤ ‖f - g‖` in the Hölder norm `sup ‖·‖ + [·]_α` for every element `g` of the little
Hölder space `h^{0,α}` (`TauCeti.HolderSpace.one_le_norm_truncatedCusp_sub`), so its distance to
that closed subspace is at least `1` (`TauCeti.HolderSpace.one_le_infDist_truncatedCusp`). In
particular, for `α < 1`, the truncated cusp cannot be approximated in the Hölder norm by smooth
Lipschitz functions, which lie in `h^{0,α}` (`TauCeti.HolderSpace.littleHolder_eq_closure`).

The same bound holds for every Hölder function `g` differentiable at `0`, also for `α = 1`, where
the quotients of `g` need not tend to `0`
(`TauCeti.HolderSpace.one_le_norm_truncatedCusp_sub_of_differentiableAt`). The bound `1` on the
local Hölder constant in `TauCeti.one_le_of_holderOnWith_sub` is sharp: for the cusp `|x| ^ α` on
`(-1, 1)` in `ℝ` and `g = 0`, the best `α`-Hölder constant is exactly `1`
(`TauCeti.holderOnWith_abs_rpow_Ioo_iff`). Sharpness of the norm and distance bounds for the
truncated cusp is not claimed.

## Main results

* `TauCeti.one_le_of_holderOnWith_sub`: a function with quotient at least `1` at `x₀`, minus one
  whose quotients at `x₀` tend to `0`, has `α`-Hölder constant at least `1` near `x₀`.
* `TauCeti.HolderSpace.one_le_norm_truncatedCusp_sub`,
  `TauCeti.HolderSpace.one_le_infDist_truncatedCusp`: the truncated cusp is at distance at least
  `1` from the little Hölder space.
* `TauCeti.HolderSpace.one_le_norm_truncatedCusp_sub_of_differentiableAt`: the truncated cusp is
  at distance at least `1` from every Hölder function differentiable at `0`.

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

/-- **Hölder quotients that tend to zero do not cancel a quotient one.** Let `f` have `α`-Hölder
difference quotient at least `1` at `x₀`, `dist x x₀ ^ α ≤ dist (f x) (f x₀)` for `x ≠ x₀` near
`x₀`, as the cusp `‖x‖ ^ α` has at `0`, and let the quotients `dist (g x) (g x₀) / dist x x₀ ^ α`
of `g` tend to `0`. Then on every neighbourhood of `x₀` the `α`-Hölder constant of `f - g` is at
least `1`. -/
theorem one_le_of_holderOnWith_sub {X Y : Type*} [MetricSpace X] [SeminormedAddCommGroup Y]
    {f g : X → Y} {x₀ : X} [(𝓝[≠] x₀).NeBot] {C : ℝ≥0} {s : Set X} (hs : s ∈ 𝓝 x₀)
    (hf : ∀ᶠ x in 𝓝[≠] x₀, dist x x₀ ^ (α : ℝ) ≤ dist (f x) (f x₀))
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
  linarith

/-! ### The truncated cusp -/

namespace HolderSpace

variable {E Y : Type*} [NormedAddGroup E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (hα0 : 0 < α) (hα1 : α ≤ 1) {v : Y} (hv : ‖v‖ = 1)

include hα0 hα1 hv in
/-- The truncated cusp has `α`-Hölder difference quotient `1` at `0`. -/
private theorem eventually_dist_truncatedCusp :
    ∀ᶠ x in 𝓝[≠] (0 : E), dist ((truncatedCusp hα1 v : HolderSpace α E Y) x)
      ((truncatedCusp hα1 v : HolderSpace α E Y) 0) = dist x 0 ^ (α : ℝ) := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : E) one_pos)] with x hx
  have h0 : (truncatedCusp hα1 v : HolderSpace α E Y) 0 = 0 := by
    simp [Real.zero_rpow (NNReal.coe_pos.2 hα0).ne']
  rw [h0, dist_zero_right, dist_zero_right]
  exact eqOn_norm_truncatedCusp hα1 hv hx

section NeBot

-- The origin is not isolated, as in every nontrivial real normed space.
variable [(𝓝[≠] (0 : E)).NeBot]

include hα0 hα1 hv in
/-- The truncated cusp is at distance at least `1` in the Hölder norm from every `α`-Hölder
function whose `α`-Hölder difference quotients at `0` tend to `0`. -/
theorem one_le_norm_truncatedCusp_sub_of_tendsto {g : HolderSpace α E Y}
    (hg : Tendsto (fun x ↦ dist (g x) (g 0) / dist x 0 ^ (α : ℝ)) (𝓝[≠] (0 : E)) (𝓝 0)) :
    1 ≤ ‖truncatedCusp hα1 v - g‖ := by
  set f : HolderSpace α E Y := truncatedCusp hα1 v
  have h : HolderOnWith ‖f - g‖₊ α (fun x ↦ f x - g x) univ := by
    rw [← funext (HolderSpace.sub_apply f g)]
    exact (f - g).holderWith_nnnorm.holderOnWith univ
  exact_mod_cast one_le_of_holderOnWith_sub univ_mem
    ((eventually_dist_truncatedCusp hα0 hα1 hv).mono fun _ hx ↦ hx.ge) hg h

include hα0 hα1 hv in
/-- **The truncated cusp is at distance at least `1` from the little Hölder space**: for every
element `g` of `h^{0,α}`, the Hölder norm of `truncatedCusp - g` is at least `1`. -/
theorem one_le_norm_truncatedCusp_sub {g : HolderSpace α E Y} (hg : g ∈ littleHolder α E Y) :
    1 ≤ ‖truncatedCusp hα1 v - g‖ :=
  one_le_norm_truncatedCusp_sub_of_tendsto hα0 hα1 hv
    ((mem_littleHolder_iff.1 hg).tendsto_dist_div_rpow_nhdsNE 0)

include hα0 hα1 hv in
/-- The distance from the truncated cusp to the little Hölder space `h^{0,α}` is at least `1`. -/
theorem one_le_infDist_truncatedCusp :
    1 ≤ infDist (truncatedCusp hα1 v) (littleHolder α E Y : Set (HolderSpace α E Y)) := by
  by_contra h
  obtain ⟨g, hg, hlt⟩ :=
    (infDist_lt_iff ⟨0, (littleHolder α E Y).zero_mem⟩).1 (not_le.1 h)
  rw [dist_eq_norm] at hlt
  exact (one_le_norm_truncatedCusp_sub hα0 hα1 hv hg).not_gt hlt

end NeBot

include hα0 hα1 hv in
/-- **Smooth functions do not approximate the truncated cusp.** For `0 < α ≤ 1`, the truncated cusp
is at distance at least `1` in the Hölder norm from every `α`-Hölder function differentiable at
`0`. The derivative cancels in the symmetric second difference `g x + g (-x) - 2 g 0`, which
therefore is `o(‖x‖)`, while that of the cusp has norm `2 ‖x‖ ^ α`. -/
theorem one_le_norm_truncatedCusp_sub_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {g : HolderSpace α E Y} (hg : DifferentiableAt ℝ g 0) :
    1 ≤ ‖truncatedCusp hα1 v - g‖ := by
  set f : HolderSpace α E Y := truncatedCusp hα1 v
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- The remainders of `g` at `x` and at `-x` are at most `ε ‖x‖` for some `x ≠ 0` near `0`.
  have hr : ∀ᶠ x in 𝓝 (0 : E), ‖g x - g 0 - fderiv ℝ g 0 x‖ ≤ ε * ‖x‖ := by
    simpa using hg.hasFDerivAt.isLittleO.def hε
  have hr' : ∀ᶠ x in 𝓝 (0 : E), ‖g (-x) - g 0 - fderiv ℝ g 0 (-x)‖ ≤ ε * ‖-x‖ :=
    (continuous_neg.tendsto' (0 : E) 0 neg_zero).eventually hr
  have := Module.punctured_nhds_neBot ℝ E 0
  obtain ⟨x, hx0, hx, hx', hx1⟩ := ((eventually_mem_nhdsWithin (a := (0 : E)) (s := {0}ᶜ)).and <|
    nhdsWithin_le_nhds <| hr.and <| hr'.and <| ball_mem_nhds (0 : E) one_pos).exists
  have hn : ‖x‖ < 1 := mem_ball_zero_iff.1 hx1
  have hpos : 0 < ‖x‖ ^ (α : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.2 hx0) _
  have hle : ‖x‖ ≤ ‖x‖ ^ (α : ℝ) := Real.self_le_rpow_of_le_one (norm_nonneg x) hn.le hα1
  rw [(fderiv ℝ g 0).map_neg, norm_neg] at hx'
  have hC (y : E) : ‖(f - g) y - (f - g) 0‖ ≤ ‖f - g‖ * ‖y‖ ^ (α : ℝ) := by
    simpa [dist_eq_norm] using (f - g).holderWith_nnnorm.dist_le y 0
  have h₁ := hC x
  have h₂ := hC (-x)
  rw [norm_neg] at h₂
  have hf : f x = ‖x‖ ^ (α : ℝ) • v ∧ f (-x) = ‖x‖ ^ (α : ℝ) • v ∧ f 0 = 0 := by
    have := Real.rpow_le_one (norm_nonneg x) hn.le α.coe_nonneg
    simp [f, this, Real.zero_rpow (NNReal.coe_pos.2 hα0).ne']
  simp only [HolderSpace.sub_apply, hf.1, hf.2.1, hf.2.2] at h₁ h₂
  have h : 2 * ‖x‖ ^ (α : ℝ) ≤ 2 * ((‖f - g‖ + ε) * ‖x‖ ^ (α : ℝ)) := by
    calc 2 * ‖x‖ ^ (α : ℝ) = ‖(2 * ‖x‖ ^ (α : ℝ)) • v‖ := by
          rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (by positivity)]
      _ = ‖(‖x‖ ^ (α : ℝ) • v - g x - (0 - g 0)) + (‖x‖ ^ (α : ℝ) • v - g (-x) - (0 - g 0)) +
            ((g x - g 0 - fderiv ℝ g 0 x) + (g (-x) - g 0 - -fderiv ℝ g 0 x))‖ := by
          congr 1; module
      _ ≤ _ := (norm_add_le _ _).trans <| add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hle hε.le]
  exact le_of_mul_le_mul_right (by linarith) hpos

end HolderSpace

end TauCeti
