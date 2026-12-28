/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Derivatives within a convex body of Lipschitz functions

If `f` is `C`-Lipschitz on a neighbourhood of `x`, its derivative at `x` has norm at most `C`
(`HasFDerivAt.le_of_lipschitzOn`). Here the same bound is proved for the derivative within a convex
set `s` with nonempty interior, at every point of the closure of `s`. At a boundary point `f` is
only controlled at the points `x + t • v` of `s`, but every direction is a difference `v - w` of two
directions pointing into the interior, and `f (x + t • v) - f (x + t • w)` is controlled by
`t * ‖v - w‖`.

As in Mathlib's mean value inequalities on convex sets, the results hold for real and for complex
derivatives: the derivative is taken over a field `𝕜` with `IsRCLikeNormedField 𝕜`, and `E`
also carries a real structure, in which `s` is convex.

## Main results

* `HasFDerivWithinAt.le_of_lipschitzOn`: a derivative within a convex set with nonempty interior of
  a `C`-Lipschitz function has norm at most `C`.
* `Convex.norm_fderivWithin_le_of_lipschitzOn`: the same bound for `fderivWithin`.
-/

public section

open Set Filter Topology
open scoped NNReal

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {f : E → F} {f' : E →L[𝕜] F} {s : Set E} {x : E} {C : ℝ≥0}

/-- If `f` is `C`-Lipschitz on a convex set `s` with nonempty interior and has derivative `f'`
within `s` at a point of the closure of `s`, then `‖f'‖ ≤ C`. -/
theorem HasFDerivWithinAt.le_of_lipschitzOn (hf : HasFDerivWithinAt f f' s x) (hs : Convex ℝ s)
    (hne : (interior s).Nonempty) (hx : x ∈ closure s) (hlip : LipschitzOnWith C f s) :
    ‖f'‖ ≤ C := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  obtain ⟨y, hy⟩ := hne
  have hIoc : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  -- the derivative in a direction `v` pointing into the interior is a limit of slopes in `s`
  have hslope {v : E} (hv : x + v ∈ interior s) :
      Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • v) - f x)) (𝓝[>] 0) (𝓝 (f' v)) := by
    refine (hf.restrictScalars ℝ).lim ?_ (hIoc.mono fun t ht ↦
      interior_subset (hs.add_smul_mem_interior' hx hv ht)) ?_
    · have h : Tendsto (fun t : ℝ ↦ t • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) :=
        tendsto_id.smul_const v
      simpa using h.mono_left nhdsWithin_le_nhds
    · refine tendsto_const_nhds.congr' (hIoc.mono fun t ht ↦ ?_)
      exact (inv_smul_smul₀ ht.1.ne' v).symm
  have hy₀ : ∀ᶠ u : E in 𝓝 0, y + u ∈ interior s :=
    (continuous_const.add continuous_id).tendsto' 0 y (add_zero y)
      (isOpen_interior.mem_nhds hy)
  refine f'.opNorm_le_of_nhds_zero C.coe_nonneg (hy₀.mono fun u hu ↦ ?_)
  -- write the small vector `u` as the difference of the directions `y - x + u` and `y - x`
  have hv : x + (y - x + u) ∈ interior s := by rwa [← add_assoc, add_sub_cancel]
  have hw : x + (y - x) ∈ interior s := by rwa [add_sub_cancel]
  have hlim := ((hslope hv).sub (hslope hw)).norm
  rw [← map_sub, add_sub_cancel_left] at hlim
  refine le_of_tendsto hlim (hIoc.mono fun t ht ↦ ?_)
  have h := hlip.norm_sub_le (interior_subset (hs.add_smul_mem_interior' hx hv ht))
    (interior_subset (hs.add_smul_mem_interior' hx hw ht))
  rw [add_sub_add_left_eq_sub, ← smul_sub, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg ht.1.le] at h
  rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv, Real.norm_of_nonneg ht.1.le,
    inv_mul_le_iff₀ ht.1]
  linarith

variable (𝕜) in
/-- If `f` is `C`-Lipschitz on a convex set `s` with nonempty interior, then its derivative within
`s` has norm at most `C` at every point of the closure of `s`. -/
theorem Convex.norm_fderivWithin_le_of_lipschitzOn (hs : Convex ℝ s) (hne : (interior s).Nonempty)
    (hx : x ∈ closure s) (hlip : LipschitzOnWith C f s) : ‖fderivWithin 𝕜 f s x‖ ≤ C := by
  by_cases hf : DifferentiableWithinAt 𝕜 f s x
  · exact hf.hasFDerivWithinAt.le_of_lipschitzOn hs hne hx hlip
  · simp [fderivWithin_zero_of_not_differentiableWithinAt hf]
