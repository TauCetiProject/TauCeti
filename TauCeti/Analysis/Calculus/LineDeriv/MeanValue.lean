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

Mathlib's mean value inequality on a convex set,
`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'`, assumes Fréchet derivatives. Along a
segment only the derivative in the direction of the segment matters, so the same estimate holds
for directional (Gâteaux) derivatives: if on a convex set `s` the map `f` has derivative
`f' z (y - x)` at `z` in the direction `y - x`, and `‖f' z - φ‖ ≤ C` on `s`, then
`‖f y - f x - φ (y - x)‖ ≤ C ‖y - x‖` for `x, y ∈ s`
(`Convex.norm_image_sub_sub_le_of_norm_hasLineDerivAt_sub_le`).

As a consequence, a map that has directional derivatives `f' z v` in every direction `v` at every
point `z` near `x`, given by continuous linear maps `f' z` depending continuously on `z` at `x`, is
strictly differentiable at `x` with derivative `f' x`
(`TauCeti.hasStrictFDerivAt_of_hasLineDerivAt_of_continuousAt`). This is the directional form of
Mathlib's `hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt`, and its proof follows Mathlib's.
Neither result needs the spaces to be complete or finite-dimensional. The strict derivative is what
the Dennis–Moré characterization of superlinear convergence uses, whose sources assume only
Gâteaux derivatives.
-/

public section

open Asymptotics Filter Metric Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F} {f' : E → E →L[ℝ] F}

/-- **The mean value inequality for directional derivatives.** Let `s` be convex, let `f` have
derivative `f' z (y - x)` in the direction `y - x` at every `z ∈ s`, and let `‖f' z - φ‖ ≤ C` for
`z ∈ s`. Then `‖f y - f x - φ (y - x)‖ ≤ C ‖y - x‖` for `x, y ∈ s`. -/
theorem Convex.norm_image_sub_sub_le_of_norm_hasLineDerivAt_sub_le {s : Set E}
    (hs : Convex ℝ s) {x y : E} {φ : E →L[ℝ] F} {C : ℝ}
    (hf : ∀ z ∈ s, HasLineDerivAt ℝ f (f' z (y - x)) z (y - x))
    (bound : ∀ z ∈ s, ‖f' z - φ‖ ≤ C) (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x - φ (y - x)‖ ≤ C * ‖y - x‖ := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ s := fun t ht ↦
    hs.add_smul_sub_mem hx hy ht
  -- On the segment, `t ↦ f (x + t (y - x)) - t φ (y - x)` has derivative
  -- `(f' (x + t (y - x)) - φ) (y - x)`, of norm at most `C ‖y - x‖`.
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ ↦ f (x + t • (y - x)) - t • φ (y - x))
        ((f' (x + t • (y - x)) - φ) (y - x)) (Icc 0 1) t := fun t ht ↦
    (((hf _ (hmem t ht)).hasDerivAt_add_smul.sub
      ((hasDerivAt_id t).smul_const (φ (y - x)))).congr_deriv (by simp)).hasDerivWithinAt
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖(f' (x + t • (y - x)) - φ) (y - x)‖ ≤ C * ‖y - x‖ :=
    fun t ht ↦ ((f' _ - φ).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (bound _ (hmem t (Ico_subset_Icc_self ht))) (norm_nonneg _))
  simpa [sub_right_comm] using norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound

namespace TauCeti

/-- **Continuous directional derivatives give a strict derivative.** If `f` has derivative
`f' z v` in every direction `v` at every point `z` near `x`, and `f'` is continuous at `x`, then
`f` is strictly differentiable at `x` with derivative `f' x`. -/
theorem hasStrictFDerivAt_of_hasLineDerivAt_of_continuousAt {x : E}
    (hder : ∀ᶠ z in 𝓝 x, ∀ v, HasLineDerivAt ℝ f (f' z v) z v) (hcont : ContinuousAt f' x) :
    HasStrictFDerivAt f (f' x) x := by
  rw [hasStrictFDerivAt_iff_isLittleO, isLittleO_iff]
  refine fun c hc ↦ eventually_nhds_iff_ball.mpr ?_
  -- Choose a ball on which the directional derivatives exist and `‖f' z - f' x‖ < c`.
  obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhds_iff.mp (inter_mem hder (hcont <| ball_mem_nhds _ hc))
  refine ⟨ε, ε0, ?_⟩
  rintro ⟨a, b⟩ h
  rw [← ball_prod_same, prodMk_mem_set_prod_eq] at h
  have hf' : ∀ z ∈ ball x ε, ‖f' z - f' x‖ ≤ c := fun z hz ↦ by
    rw [← dist_eq_norm]
    exact (hε hz).2.le
  exact (convex_ball x ε).norm_image_sub_sub_le_of_norm_hasLineDerivAt_sub_le
    (fun z hz ↦ (hε hz).1 _) hf' h.2 h.1

end TauCeti
