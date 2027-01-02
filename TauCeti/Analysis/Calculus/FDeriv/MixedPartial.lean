/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FormalMultilinearSeries
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Topology.MetricSpace.Pseudo.Prod

/-!
# Mixed space-time partial derivatives

Let `u : E → ℝ → F` be a function of a space variable `y` in a real normed space `E` and of a
time variable `t` in a convex set `s ⊆ ℝ`, such as a closed interval `[a, b]`. Time derivatives
are taken within `s`, so that at an endpoint of an interval they are one-sided. This file proves
the theorem of Schwarz and Peano on mixed partial derivatives in this setting: if one of the two
iterated partial derivatives `∂ₜ D_y u` and `D_y ∂ₜ u` exists and is jointly continuous, then the
other one exists and the two agree. Only the existence of the first partial derivatives and the
joint continuity of the given mixed derivative at the point are assumed; no joint
differentiability of `u` is needed.

* `TauCeti.hasFDerivAt_timeDeriv_of_continuousWithinAt`: if `∂ₜ D_y u` is jointly continuous at
  `(x, t)` and `u(y, ·)` has a time derivative `g y` at `t` for `y` near `x`, then `g` is
  differentiable at `x`, with derivative `∂ₜ D_y u (x, t)`.
* `TauCeti.hasDerivWithinAt_spatialDeriv_of_continuousWithinAt`: if `D_y ∂ₜ u` is jointly
  continuous at `(x, t)`, then the spatial derivative `D_y u (x, ·)` has time derivative
  `D_y ∂ₜ u (x, t)` within `s` at `t`.

The second statement is the case `G = ℝ` of a theorem on functions of two variables in arbitrary
normed spaces `E`, `F` and `G` over `ℝ` or `ℂ`:

* `TauCeti.hasFDerivWithinAt_fderiv_flip_of_continuousWithinAt`: if `D_x D_y u` is jointly
  continuous at `(x, y)`, with derivatives in `y` taken within a convex set `s ⊆ G`, then
  `D_x u (x, ·)` has derivative `D_x D_y u (x, y)` within `s` at `y`, with the two arguments
  exchanged. `TauCeti.hasFDerivAt_fderiv_flip_of_continuousAt` is the case `s = univ`.

Iterating these one-step statements shows that all orders of a family of mixed derivatives agree.
Index the candidate mixed derivatives by a family `Q r y t`, where `Q r y t n` stands for the
`n`-multilinear map `∂ₜ^r D_y^n u (y, t)`, and the admissible orders `(r, n)` by a lower set
`I ⊆ ℕ × ℕ`; for parabolic problems of order `k` this is `{(r, n) | 2 r + n ≤ k}`. Spatial
derivatives are related as in `HasFTaylorSeriesUpTo`, through `curryLeft`.

* `TauCeti.hasFDerivAt_mixedDeriv_of_isLowerSet`: if `Q 0` is related to itself by spatial
  derivatives, each `Q (r + 1)` is the time derivative of `Q r`, and the mixed derivatives are
  jointly continuous, then every `Q r` is related to itself by spatial derivatives.
* `TauCeti.hasDerivWithinAt_mixedDeriv_of_isLowerSet`: conversely, if every `Q r` is related to
  itself by spatial derivatives, `Q (r + 1) y t 0` is the time derivative of `Q r y t 0`, and the
  mixed derivatives are jointly continuous, then `Q (r + 1) y t n` is the time derivative of
  `Q r y t n` for every admissible `n`.

In either case the family `Q` satisfies both the spatial and the temporal derivative relations at
every admissible order, so every ordering of `r` time derivatives and `n` spatial derivatives
exists and equals `Q r y t n`, including the one-sided time derivatives at the endpoints of an
interval. This is the form in which spaces of functions with continuous mixed space-time
derivatives, such as parabolic Hölder spaces, are described independently of the order of
differentiation.

For a vector-valued function of two real variables whose mixed derivative is continuous at the
origin, `TauCeti.tendsto_mixed_difference_quotient` gives the convergence of the second difference
quotients to the mixed derivative, as the two step sizes tend to `0` independently.

## References

* W. Rudin, *Principles of Mathematical Analysis*, 3rd ed., Theorem 9.41 (the two-variable form
  with the classical proof).
-/

public section

noncomputable section

namespace TauCeti

open Set Filter Metric
open scoped Topology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

section Real

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- **Peano's theorem on mixed partial derivatives**, differentiating a time derivative in space.
Let `u : E → ℝ → F`, let `s ⊆ ℝ` be convex, and let `t ∈ s` be a point at which derivatives within
`s` are unique. Suppose that near `x` in space and near `t` within `s`, the spatial derivative of
`u(·, τ)` at `y` is `v(y, τ)`, and that `v(y, ·)` has time derivative `w(y, τ)` within `s`, with
`w` jointly continuous at `(x, t)`. If `g y` is the time derivative of `u(y, ·)` within `s` at `t`
for every `y` near `x`, then `g` is differentiable at `x` with derivative `w(x, t)`: the spatial
derivative of `∂ₜu` exists and equals `∂ₜ D_y u`. -/
theorem hasFDerivAt_timeDeriv_of_continuousWithinAt {u : E → ℝ → F}
    {v w : E → ℝ → E →L[ℝ] F} {g : E → F} {s : Set ℝ} {x : E} {t : ℝ} (hs : Convex ℝ s)
    (ht : t ∈ s) (hst : UniqueDiffWithinAt ℝ s t)
    (hv : ∀ᶠ p in 𝓝 x ×ˢ 𝓝[s] t, HasFDerivAt (u · p.2) (v p.1 p.2) p.1)
    (hw : ∀ᶠ p in 𝓝 x ×ˢ 𝓝[s] t, HasDerivWithinAt (v p.1) (w p.1 p.2) s p.2)
    (hwc : ContinuousWithinAt (fun p : E × ℝ ↦ w p.1 p.2) (univ ×ˢ s) (x, t))
    (hg : ∀ᶠ y in 𝓝 x, HasDerivWithinAt (u y) (g y) s t) :
    HasFDerivAt g (w x t) x := by
  rw [ContinuousWithinAt, nhdsWithin_prod_eq, nhdsWithin_univ, Metric.tendsto_nhds] at hwc
  have : (𝓝[s \ {t}] t).NeBot := accPt_principal_iff_nhdsWithin.1 hst.accPt
  -- Differentiate the time difference quotients `slope (u y) t σ` in space and let `σ → t`.
  refine hasFDerivAt_of_tendstoUniformlyOnFilter (l := 𝓝[s \ {t}] t)
    (f := fun σ y ↦ slope (u y) t σ) (f' := fun σ y ↦ slope (v y) t σ)
    (g' := fun _ ↦ w x t) ?_ ?_ ?_
  · rw [Metric.tendstoUniformlyOnFilter_iff]
    intro ε hε
    obtain ⟨δ, hδ, hbox⟩ :=
      Metric.eventually_nhds_prod_nhdsWithin_iff.1 (hw.and (hwc _ (half_pos hε)))
    filter_upwards [prod_mem_prod
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ)))
      (Metric.ball_mem_nhds x hδ)] with ⟨σ, y⟩ ⟨⟨⟨hσs, hσt⟩, hσδ⟩, hy⟩
    have key := (hs.inter (convex_ball t δ)).norm_image_sub_le_of_norm_hasDerivWithin_le'
      (s := s ∩ ball t δ) (f := v y) (f' := w y)
      (fun τ hτ ↦ (hbox y hy τ hτ.1 hτ.2).1.mono inter_subset_left)
      (fun τ hτ ↦ (mem_ball_iff_norm.1 (hbox y hy τ hτ.1 hτ.2).2).le)
      ⟨ht, mem_ball_self hδ⟩ ⟨hσs, hσδ⟩
    have hσt' : 0 < |σ - t| := abs_pos.2 (sub_ne_zero.2 hσt)
    have hslope : slope (v y) t σ - w x t = (σ - t)⁻¹ • (v y σ - v y t - (σ - t) • w x t) := by
      rw [slope_def_module]
      match_scalars <;> field_simp [sub_ne_zero.2 hσt]
    rw [dist_eq_norm', hslope, norm_smul, norm_inv, Real.norm_eq_abs]
    rw [Real.norm_eq_abs] at key
    calc |σ - t|⁻¹ * ‖v y σ - v y t - (σ - t) • w x t‖
        ≤ |σ - t|⁻¹ * (ε / 2 * |σ - t|) := by gcongr
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  · obtain ⟨δ, hδ, hbox⟩ := Metric.eventually_nhds_prod_nhdsWithin_iff.1 hv
    filter_upwards [prod_mem_prod
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ)))
      (Metric.ball_mem_nhds x hδ)] with ⟨σ, y⟩ ⟨⟨hσs, hσδ⟩, hy⟩
    simp only [slope_def_module]
    exact ((hbox y hy σ hσs.1 hσδ).sub (hbox y hy t ht (mem_ball_self hδ))).const_smul _
  · filter_upwards [hg] with y hy
    exact hasDerivWithinAt_iff_tendsto_slope.1 hy

end Real

section RCLike

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [NormedSpace 𝕜 E]
  [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]

/-- **Mixed partial derivatives in two normed spaces**, within a convex set. Let `u : E → G → F` be
a function of two variables in normed spaces over `ℝ` or `ℂ`, let `s ⊆ G` be convex, and let
`y ∈ s`. Suppose
that `v η` is the derivative of `u(·, η)` at `x` for `η ∈ s` near `y`, and that for `ξ` near `x` and
`η ∈ s` near `y` the function `u(ξ, ·)` has derivative `g(ξ, η)` within `s` at `η`, whose derivative
in `ξ` is `w(ξ, η)`, with `w` jointly continuous at `(x, y)`. Then `v` is differentiable within `s`
at `y`, and its derivative is `w(x, y)` with the two arguments exchanged. Convexity of `s` refers to
a real structure on `G`, such as the one obtained by restricting scalars. -/
theorem hasFDerivWithinAt_fderiv_flip_of_continuousWithinAt [NormedSpace ℝ G] {u : E → G → F}
    {v : G → E →L[𝕜] F} {g : E → G → G →L[𝕜] F} {w : E → G → E →L[𝕜] G →L[𝕜] F} {s : Set G}
    {x : E} {y : G} (hs : Convex ℝ s) (hy : y ∈ s)
    (hv : ∀ᶠ η in 𝓝[s] y, HasFDerivAt (u · η) (v η) x)
    (hg : ∀ᶠ p in 𝓝 x ×ˢ 𝓝[s] y, HasFDerivWithinAt (u p.1) (g p.1 p.2) s p.2)
    (hw : ∀ᶠ p in 𝓝 x ×ˢ 𝓝[s] y, HasFDerivAt (g · p.2) (w p.1 p.2) p.1)
    (hwc : ContinuousWithinAt (fun p : E × G ↦ w p.1 p.2) (univ ×ˢ s) (x, y)) :
    HasFDerivWithinAt v (w x y).flip s y := by
  -- Balls in `E` are convex for the real structure obtained by restricting scalars.
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  rw [ContinuousWithinAt, nhdsWithin_prod_eq, nhdsWithin_univ] at hwc
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hbox⟩ := Metric.eventually_nhds_prod_nhdsWithin_iff.1
    ((hg.and hw).and (hwc.eventually_mem (ball_mem_nhds (w x y) hc)))
  have hvy : HasFDerivAt (u · y) (v y) x := hv.self_of_nhdsWithin hy
  filter_upwards [hv, self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds y hδ)]
    with η hvη hηs hηδ
  set W := w x y
  -- The increment in `ξ` of `u(·, η) - u(·, y)` is `W · (η - y)` up to `c ‖η - y‖` per unit length,
  -- by the mean value theorem in the second variable and then in the first.
  have hψ : HasFDerivAt (fun ξ ↦ u ξ η - u ξ y - W.flip (η - y) ξ)
      (v η - v y - W.flip (η - y)) x :=
    (hvη.sub hvy).sub (W.flip (η - y)).hasFDerivAt
  refine hψ.le_of_lip' (by positivity) ?_
  filter_upwards [Metric.ball_mem_nhds x hδ] with ξ hξ
  -- The derivative of `ζ ↦ u ξ ζ - u x ζ` is within `c ‖ξ - x‖` of `W (ξ - x)`.
  have hfst : ∀ ζ ∈ s ∩ ball y δ, ‖(g ξ ζ - g x ζ) - W (ξ - x)‖ ≤ c * ‖ξ - x‖ := fun ζ hζ ↦
    (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := (g · ζ))
      (fun z hz ↦ (hbox z hz ζ hζ.1 hζ.2).1.2.hasFDerivWithinAt)
      (fun z hz ↦ (mem_ball_iff_norm.1 (hbox z hz ζ hζ.1 hζ.2).2).le) (mem_ball_self hδ) hξ
  have hsnd := (hs.inter (convex_ball y δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (s := s ∩ ball y δ) (f := fun ζ ↦ u ξ ζ - u x ζ)
    (fun ζ hζ ↦ ((hbox ξ hξ ζ hζ.1 hζ.2).1.1.sub
      (hbox x (mem_ball_self hδ) ζ hζ.1 hζ.2).1.1).mono inter_subset_left)
    hfst ⟨hy, mem_ball_self hδ⟩ ⟨hηs, hηδ⟩
  convert hsnd using 1
  · congr 1
    simp only [ContinuousLinearMap.flip_apply, map_sub, sub_apply]
    abel
  · ring

/-- **Mixed partial derivatives in two normed spaces.** Let `u : E → G → F` be a function of two
variables in normed spaces over `ℝ` or `ℂ`. Suppose that `v η` is the derivative of `u(·, η)` at
`x` for `η` near `y`, and that near `(x, y)` the function `u(ξ, ·)` has derivative `g(ξ, η)` at `η`,
whose derivative in `ξ` is `w(ξ, η)`, with `w` continuous at `(x, y)`. Then `v` is
differentiable at `y`, and its derivative is `w(x, y)` with the two arguments exchanged. -/
theorem hasFDerivAt_fderiv_flip_of_continuousAt {u : E → G → F} {v : G → E →L[𝕜] F}
    {g : E → G → G →L[𝕜] F} {w : E → G → E →L[𝕜] G →L[𝕜] F} {x : E} {y : G}
    (hv : ∀ᶠ η in 𝓝 y, HasFDerivAt (u · η) (v η) x)
    (hg : ∀ᶠ p in 𝓝 (x, y), HasFDerivAt (u p.1) (g p.1 p.2) p.2)
    (hw : ∀ᶠ p in 𝓝 (x, y), HasFDerivAt (g · p.2) (w p.1 p.2) p.1)
    (hwc : ContinuousAt (fun p : E × G ↦ w p.1 p.2) (x, y)) :
    HasFDerivAt v (w x y).flip y := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ G := .restrictScalars ℝ 𝕜 G
  rw [nhds_prod_eq] at hg hw
  rw [← hasFDerivWithinAt_univ]
  exact hasFDerivWithinAt_fderiv_flip_of_continuousWithinAt convex_univ (mem_univ y)
    (by rwa [nhdsWithin_univ])
    (by simpa only [nhdsWithin_univ, hasFDerivWithinAt_univ] using hg)
    (by rwa [nhdsWithin_univ]) hwc.continuousWithinAt

end RCLike

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- **Peano's theorem on mixed partial derivatives**, differentiating a spatial derivative in
time. Let `u : E → ℝ → F`, let `s ⊆ ℝ` be convex, and let `t ∈ s`. Suppose that `v τ` is the
spatial derivative of `u(·, τ)` at `x` for `τ ∈ s` near `t`, and that near `x` in space and near
`t` within `s`, `u(y, ·)` has time derivative `g(y, τ)` within `s`, whose spatial derivative is
`w(y, τ)`, with `w` jointly continuous at `(x, t)`. Then `v` has time derivative `w(x, t)` within
`s` at `t`: the time derivative of `D_y u` exists and equals `D_y ∂ₜu`. -/
theorem hasDerivWithinAt_spatialDeriv_of_continuousWithinAt {u : E → ℝ → F}
    {v : ℝ → E →L[ℝ] F} {g : E → ℝ → F} {w : E → ℝ → E →L[ℝ] F} {s : Set ℝ} {x : E} {t : ℝ}
    (hs : Convex ℝ s) (ht : t ∈ s) (hv : ∀ᶠ τ in 𝓝[s] t, HasFDerivAt (u · τ) (v τ) x)
    (hg : ∀ᶠ p in 𝓝 x ×ˢ 𝓝[s] t, HasDerivWithinAt (u p.1) (g p.1 p.2) s p.2)
    (hw : ∀ᶠ p in 𝓝 x ×ˢ 𝓝[s] t, HasFDerivAt (g · p.2) (w p.1 p.2) p.1)
    (hwc : ContinuousWithinAt (fun p : E × ℝ ↦ w p.1 p.2) (univ ×ˢ s) (x, t)) :
    HasDerivWithinAt v (w x t) s t := by
  -- A time derivative `a : F` is the linear map `τ ↦ τ • a`, which depends linearly on `a`.
  let T : F →L[ℝ] ℝ →L[ℝ] F :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ F).toContinuousLinearEquiv.toContinuousLinearMap
  have h := hasFDerivWithinAt_fderiv_flip_of_continuousWithinAt (g := fun y τ ↦ T (g y τ))
    (w := fun y τ ↦ T ∘L w y τ) hs ht hv (hg.mono fun _ hp ↦ hp.hasFDerivWithinAt)
    (hw.mono fun p hp ↦ T.hasFDerivAt.comp p.1 hp)
    ((ContinuousLinearMap.compL ℝ E F (ℝ →L[ℝ] F) T).continuous.continuousAt.comp_continuousWithinAt
      hwc)
  refine h.hasDerivWithinAt.congr_deriv ?_
  ext z
  simp [T]

section Iterated

variable {Q : ℕ → E → ℝ → FormalMultilinearSeries ℝ E F} {s : Set ℝ} {I : Set (ℕ × ℕ)}

/-- **Mixed derivatives with time derivatives taken last.** Let `I ⊆ ℕ × ℕ` be a lower set of
orders, and let `s ⊆ ℝ` be a convex set on which derivatives within `s` are unique, such as a
nondegenerate closed interval. Suppose that

* `Q 0 y t (n + 1)` is the spatial derivative of `Q 0 · t n` whenever `(0, n + 1) ∈ I`;
* `Q (r + 1) y t n` is the time derivative within `s` of `Q r y · n` whenever `(r + 1, n) ∈ I`;
* the mixed derivatives `Q (r + 1) · · (n + 1)` are jointly continuous on `univ ×ˢ s`.

Then `Q r y t (n + 1)` is the spatial derivative of `Q r · t n` whenever `(r, n + 1) ∈ I`. Thus if
`Q r y t n` is `∂ₜ^r D_y^n u`, it is also `D_y^n ∂ₜ^r u`. -/
theorem hasFDerivAt_mixedDeriv_of_isLowerSet (hI : IsLowerSet I) (hs : Convex ℝ s)
    (hs' : UniqueDiffOn ℝ s)
    (hx : ∀ n, (0, n + 1) ∈ I → ∀ t ∈ s, ∀ y,
      HasFDerivAt (Q 0 · t n) (Q 0 y t (n + 1)).curryLeft y)
    (ht : ∀ r n, (r + 1, n) ∈ I → ∀ y, ∀ t ∈ s,
      HasDerivWithinAt (Q r y · n) (Q (r + 1) y t n) s t)
    (hc : ∀ r n, (r + 1, n + 1) ∈ I →
      ContinuousOn (fun p : E × ℝ ↦ Q (r + 1) p.1 p.2 (n + 1)) (univ ×ˢ s))
    {r n : ℕ} (hrn : (r, n + 1) ∈ I) {t : ℝ} (hts : t ∈ s) (y : E) :
    HasFDerivAt (Q r · t n) (Q r y t (n + 1)).curryLeft y := by
  induction r generalizing n t y with
  | zero => exact hx n hrn t hts y
  | succ r ih =>
    have hI₁ : (r, n + 1) ∈ I := hI (by simp) hrn
    have hI₂ : (r + 1, n) ∈ I := hI (by simp) hrn
    -- `Q (r + 1) · t n` is the time derivative of `Q r · · n`, whose spatial derivative is
    -- `Q r · · (n + 1)` by induction; the time derivative of the latter is the jointly continuous
    -- mixed derivative `Q (r + 1) · · (n + 1)`. Spatial derivatives are identified through
    -- `curryLeft`, a continuous linear equivalence, which commutes with time derivatives.
    let L : (E [×n + 1]→L[ℝ] F) ≃L[ℝ] (E →L[ℝ] E [×n]→L[ℝ] F) :=
      (continuousMultilinearCurryLeftEquiv ℝ _ F).toContinuousLinearEquiv
    refine hasFDerivAt_timeDeriv_of_continuousWithinAt (u := fun z τ ↦ Q r z τ n)
      (v := fun z τ ↦ (Q r z τ (n + 1)).curryLeft)
      (w := fun z τ ↦ (Q (r + 1) z τ (n + 1)).curryLeft) hs hts (hs' t hts) ?_ ?_
      (L.continuous.comp_continuousOn (hc r n hrn) (y, t) ⟨mem_univ _, hts⟩)
      (Eventually.of_forall fun z ↦ ht r n hI₂ z t hts)
    · filter_upwards [prod_mem_prod univ_mem self_mem_nhdsWithin] with p hp
      exact ih hI₁ hp.2 p.1
    · filter_upwards [prod_mem_prod univ_mem self_mem_nhdsWithin] with p hp
      exact (L.hasFDerivAt (F := E →L[ℝ] E [×n]→L[ℝ] F)).comp_hasDerivWithinAt p.2
        (ht r (n + 1) hrn p.1 p.2 hp.2)

/-- **Mixed derivatives with spatial derivatives taken last.** Let `I ⊆ ℕ × ℕ` be a lower set of
orders, and let `s ⊆ ℝ` be convex. Suppose that

* `Q r y t (n + 1)` is the spatial derivative of `Q r · t n` whenever `(r, n + 1) ∈ I`;
* `Q (r + 1) y t 0` is the time derivative within `s` of `Q r y · 0` whenever `(r + 1, 0) ∈ I`;
* the mixed derivatives `Q (r + 1) · · (n + 1)` are jointly continuous on `univ ×ˢ s`.

Then `Q (r + 1) y t n` is the time derivative within `s` of `Q r y · n` whenever `(r + 1, n) ∈ I`.
Thus if `Q r y t n` is `D_y^n ∂ₜ^r u`, it is also `∂ₜ^r D_y^n u`. -/
theorem hasDerivWithinAt_mixedDeriv_of_isLowerSet (hI : IsLowerSet I) (hs : Convex ℝ s)
    (hx : ∀ r n, (r, n + 1) ∈ I → ∀ t ∈ s, ∀ y,
      HasFDerivAt (Q r · t n) (Q r y t (n + 1)).curryLeft y)
    (ht : ∀ r, (r + 1, 0) ∈ I → ∀ y, ∀ t ∈ s,
      HasDerivWithinAt (Q r y · 0) (Q (r + 1) y t 0) s t)
    (hc : ∀ r n, (r + 1, n + 1) ∈ I →
      ContinuousOn (fun p : E × ℝ ↦ Q (r + 1) p.1 p.2 (n + 1)) (univ ×ˢ s))
    {r n : ℕ} (hrn : (r + 1, n) ∈ I) (y : E) {t : ℝ} (hts : t ∈ s) :
    HasDerivWithinAt (Q r y · n) (Q (r + 1) y t n) s t := by
  induction n generalizing r y t with
  | zero => exact ht r hrn y t hts
  | succ n ih =>
    have hI₁ : (r, n + 1) ∈ I := hI (by simp) hrn
    have hI₂ : (r + 1, n) ∈ I := hI (by simp) hrn
    -- `Q r y · (n + 1)` is the spatial derivative of `Q r · · n`, whose time derivative is
    -- `Q (r + 1) · · n` by induction; the spatial derivative of the latter is the jointly
    -- continuous mixed derivative `Q (r + 1) · · (n + 1)`. Spatial derivatives are identified
    -- through `curryLeft`, a continuous linear equivalence, which commutes with time derivatives.
    let L : (E [×n + 1]→L[ℝ] F) ≃L[ℝ] (E →L[ℝ] E [×n]→L[ℝ] F) :=
      (continuousMultilinearCurryLeftEquiv ℝ _ F).toContinuousLinearEquiv
    suffices key : HasDerivWithinAt (fun τ ↦ L (Q r y τ (n + 1))) (L (Q (r + 1) y t (n + 1))) s t by
      simpa [Function.comp_def] using
        (L.symm.hasFDerivAt (E := E →L[ℝ] E [×n]→L[ℝ] F)).comp_hasDerivWithinAt t key
    refine hasDerivWithinAt_spatialDeriv_of_continuousWithinAt (u := fun z τ ↦ Q r z τ n)
      (g := fun z τ ↦ Q (r + 1) z τ n) (w := fun z τ ↦ (Q (r + 1) z τ (n + 1)).curryLeft) hs hts
      ?_ ?_ ?_ (L.continuous.comp_continuousOn (hc r n hrn) (y, t) ⟨mem_univ _, hts⟩)
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact hx r n hI₁ τ hτ y
    · filter_upwards [prod_mem_prod univ_mem self_mem_nhdsWithin] with p hp
      exact ih hI₂ p.1 hp.2
    · filter_upwards [prod_mem_prod univ_mem self_mem_nhdsWithin] with p hp
      exact hx (r + 1) n hrn p.2 hp.2 p.1

end Iterated

/-- **Mixed second difference quotients.** For `(s, t)` near `(0, 0)`, let `f' s t` be the
derivative of `f s` at `t`, and let `f'' s t` be the derivative of `s ↦ f' s t` at `s`. If `f''` is
continuous at `(0, 0)`, then `(s t)⁻¹ • (f s t - f 0 t - f s 0 + f 0 0)` tends to `f'' 0 0` as `s`
and `t` tend to `0` independently of each other. -/
theorem tendsto_mixed_difference_quotient {f f' f'' : ℝ → ℝ → F}
    (hf : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), HasDerivAt (f p.1) (f' p.1 p.2) p.2)
    (hf' : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), HasDerivAt (fun s ↦ f' s p.2) (f'' p.1 p.2) p.1)
    (hc : ContinuousAt (Function.uncurry f'') (0, 0)) :
    Tendsto (fun p : ℝ × ℝ ↦ (p.1⁻¹ * p.2⁻¹) • (f p.1 p.2 - f 0 p.2 - f p.1 0 + f 0 0))
      (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 (f'' 0 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((hf.and hf').and (Metric.tendsto_nhds.1 hc (ε / 2) (half_pos hε)))
  have hnear {s t : ℝ} (hs : s ∈ Metric.ball 0 δ) (ht : t ∈ Metric.ball 0 δ) :=
    hball (y := (s, t)) (by
      rw [Prod.dist_eq]
      exact max_lt hs ht)
  have hmem : ∀ᶠ s : ℝ in 𝓝[≠] 0, s ∈ Metric.ball 0 δ ∧ s ≠ 0 :=
    (eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds _ hδ)).and
      self_mem_nhdsWithin
  filter_upwards [hmem.prod_mk hmem] with ⟨s, t⟩ ⟨⟨hs, hs0⟩, ht, ht0⟩
  have h0 : (0 : ℝ) ∈ Metric.ball 0 δ := Metric.mem_ball_self hδ
  -- the function `s ↦ f' s t - s • f'' 0 0` has a small derivative
  have h₁ {r : ℝ} (hr : r ∈ Metric.ball 0 δ) :
      ‖(f' s r - s • f'' 0 0) - (f' 0 r - (0 : ℝ) • f'' 0 0)‖ ≤ ε / 2 * ‖s - 0‖ := by
    refine (convex_ball 0 δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s ↦ f' s r - s • f'' 0 0) (f' := fun s ↦ f'' s r - (1 : ℝ) • f'' 0 0)
      (fun s' hs' ↦ ((hnear hs' hr).1.2.sub
        ((hasDerivAt_id s').smul_const _)).hasDerivWithinAt) (fun s' hs' ↦ ?_) h0 hs
    simpa [dist_eq_norm] using (hnear hs' hr).2.le
  have h₂ : ‖(f s t - f 0 t - t • s • f'' 0 0) - (f s 0 - f 0 0 - (0 : ℝ) • s • f'' 0 0)‖ ≤
      ε / 2 * ‖s‖ * ‖t - 0‖ := by
    refine (convex_ball 0 δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ f s t - f 0 t - t • s • f'' 0 0)
      (f' := fun t ↦ f' s t - f' 0 t - (1 : ℝ) • s • f'' 0 0)
      (fun r hr ↦ (((hnear hs hr).1.1.sub (hnear h0 hr).1.1).sub
        ((hasDerivAt_id r).smul_const _)).hasDerivWithinAt) (fun r hr ↦ ?_) h0 ht
    simpa [sub_right_comm] using h₁ hr
  have hst : 0 < ‖s‖ * ‖t‖ := mul_pos (norm_pos_iff.2 hs0) (norm_pos_iff.2 ht0)
  have key : (s⁻¹ * t⁻¹) • (f s t - f 0 t - f s 0 + f 0 0) - f'' 0 0 =
      (s * t)⁻¹ • ((f s t - f 0 t - t • s • f'' 0 0) -
        (f s 0 - f 0 0 - (0 : ℝ) • s • f'' 0 0)) := by
    match_scalars <;> field
  rw [dist_eq_norm, key, norm_smul, norm_inv, norm_mul, inv_mul_lt_iff₀ hst]
  rw [sub_zero] at h₂
  nlinarith

end TauCeti
