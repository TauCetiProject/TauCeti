/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.LineDeriv.Basic

/-!
# The mean value inequality for directional derivatives

Let `f : E → F` be a map between real normed spaces which has, at every point `z` of a convex set
`s`, directional derivatives in every direction given by a continuous linear map `f' z`, that is
`HasLineDerivAt ℝ f (f' z v) z v` for every `v`: a Gâteaux derivative. No Fréchet
differentiability is assumed. If `‖f' z - φ‖ ≤ C` on `s` for a fixed continuous linear map `φ`,
then `‖f y - f x - φ (y - x)‖ ≤ C ‖y - x‖` for `x, y ∈ s`. This is the Gâteaux counterpart of
Mathlib's `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'`, proved in the same way: along
the segment from `x` to `y` only the directional derivative in the direction `y - x` is used.

As a consequence, a map with Gâteaux derivatives `f' z` at all points near `x` is strictly
differentiable at `x` with derivative `f' x` as soon as `f'` is continuous at `x`, the
Gâteaux counterpart of Mathlib's `hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt`, whose proof
is followed here.

## Main results

* `Convex.norm_image_sub_le_of_norm_hasLineDerivAt_le'`: the mean value inequality with a bound
  on `‖f' z - φ‖`, for Gâteaux derivatives on a convex set.
* `TauCeti.hasStrictFDerivAt_of_hasLineDerivAt_of_continuousAt`: Gâteaux derivatives near `x`
  that are continuous at `x` give a strict Fréchet derivative at `x`.
-/

public section

open Set Metric Asymptotics
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F} {f' : E → E →L[ℝ] F}

/-- **The mean value inequality for Gâteaux derivatives.** If `f` has directional derivative
`f' z v` at every point `z` of a convex set `s` in every direction `v`, and `‖f' z - φ‖ ≤ C` on
`s`, then `‖f y - f x - φ (y - x)‖ ≤ C ‖y - x‖` for all `x, y ∈ s`. -/
theorem Convex.norm_image_sub_le_of_norm_hasLineDerivAt_le' {s : Set E} (hs : Convex ℝ s)
    {φ : E →L[ℝ] F} {C : ℝ} (hf : ∀ z ∈ s, ∀ v, HasLineDerivAt ℝ f (f' z v) z v)
    (bound : ∀ z ∈ s, ‖f' z - φ‖ ≤ C) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x - φ (y - x)‖ ≤ C * ‖y - x‖ := by
  -- Apply the one-variable mean value inequality to `g t = f (x + t (y - x)) - t φ (y - x)`.
  set v := y - x
  set g : ℝ → F := fun t ↦ f (x + t • v) - t • φ v
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x + t • v ∈ s := hs.add_smul_sub_mem hx hy ht
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt g ((f' (x + t • v) - φ) v) (Icc 0 1) t := by
    have h₁ : HasDerivAt (fun r : ℝ ↦ f (x + r • v)) (f' (x + t • v) v) t :=
      (hf _ (hseg t ht) v).hasDerivAt_add_smul
    have h₂ : HasDerivAt (fun r : ℝ ↦ r • φ v) ((1 : ℝ) • φ v) t :=
      (hasDerivAt_id t).smul_const (φ v)
    rw [one_smul] at h₂
    exact (h₁.sub h₂).hasDerivWithinAt
  have hbound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖(f' (x + t • v) - φ) v‖ ≤ C * ‖v‖ :=
    (f' (x + t • v) - φ).le_of_opNorm_le (bound _ (hseg t (Ico_subset_Icc_self ht))) v
  have heq : g 1 - g 0 = f y - f x - φ v := by
    simp only [g, v, one_smul, zero_smul, add_zero, add_sub_cancel]
    abel
  rw [← heq]
  exact norm_image_sub_le_of_norm_deriv_le_segment_01' hg hbound

namespace TauCeti

/-- **Continuous Gâteaux derivatives are strict derivatives.** If `f` has directional derivative
`f' z v` in every direction `v` at every point `z` near `x`, and `f'` is continuous at `x`, then
`f` has strict Fréchet derivative `f' x` at `x`. -/
theorem hasStrictFDerivAt_of_hasLineDerivAt_of_continuousAt {x : E}
    (hder : ∀ᶠ z in 𝓝 x, ∀ v, HasLineDerivAt ℝ f (f' z v) z v) (hcont : ContinuousAt f' x) :
    HasStrictFDerivAt f (f' x) x := by
  rw [hasStrictFDerivAt_iff_isLittleO, isLittleO_iff]
  refine fun c hc ↦ Metric.eventually_nhds_iff_ball.2 ?_
  -- On a ball about `x` the Gâteaux derivatives exist and stay within `c` of `f' x`.
  obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hder (hcont <| ball_mem_nhds _ hc))
  refine ⟨ε, ε0, ?_⟩
  rintro ⟨a, b⟩ h
  rw [← ball_prod_same, prodMk_mem_set_prod_eq] at h
  have hf' (z : E) (hz : z ∈ ball x ε) : ‖f' z - f' x‖ ≤ c := by
    rw [← dist_eq_norm]
    exact (hε hz).2.le
  exact (convex_ball x ε).norm_image_sub_le_of_norm_hasLineDerivAt_le' (fun z hz ↦ (hε hz).1) hf'
    h.2 h.1

end TauCeti
