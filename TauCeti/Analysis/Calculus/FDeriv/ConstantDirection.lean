/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Differentiable maps with constant derivative in one direction

If a differentiable map `f` has the same derivative `w` in the direction `v` at every point,
then it moves along every line `t ↦ p + t • v` by the affine amount `t • w`; this holds over
`ℝ` and `ℂ` (any `RCLike` field). For a function of one variable, taking `v = 1` says that a
function whose `deriv` is constant is affine. Dually, a map which is even along a real line has
zero derivative in that direction.

If a set with nonempty interior is star-convex about the differentiation point `x`, then
invariance under translations along a direction forces the derivative within the set at `x`
to vanish on it, even at the boundary.
-/

public section

namespace TauCeti

section RCLike

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A differentiable map whose derivative in the direction `v` is `w` at every point satisfies
`f (p + t • v) = f p + t • w`. -/
theorem apply_add_smul_eq_of_fderiv_apply_eq {f : E → F} (hf : Differentiable 𝕜 f) {v : E} {w : F}
    (hd : ∀ q, fderiv 𝕜 f q v = w) (p : E) (t : 𝕜) : f (p + t • v) = f p + t • w := by
  have hl (s : 𝕜) : HasDerivAt (fun s : 𝕜 => f (p + s • v) - s • w) 0 s := by
    have hc : HasDerivAt (fun s : 𝕜 => p + s • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add p
    have := ((hf (p + s • v)).hasFDerivAt.comp_hasDerivAt s hc).sub
      ((hasDerivAt_id s).smul_const w)
    simp only [hd, id_eq, one_smul, sub_self] at this
    exact this
  have h := is_const_of_deriv_eq_zero (fun s => (hl s).differentiableAt)
    (fun s => (hl s).deriv) t 0
  simp only [zero_smul, add_zero, sub_zero] at h
  rw [sub_eq_iff_eq_add] at h
  exact h

end RCLike

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of a function in a direction along which it is even vanishes: the function
`t ↦ f (x + t • v)` has the same value at `t` and `-t`. If `f` is not differentiable at `x`, then
`fderiv` is zero by convention. -/
theorem fderiv_apply_eq_zero_of_apply_add_smul_neg {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : E → G} {x : E} (v : E)
    (h : ∀ t : ℝ, f (x + t • v) = f (x + (-t) • v)) : fderiv ℝ f x v = 0 := by
  by_cases hd : DifferentiableAt ℝ f x
  · have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have h2 := (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)).deriv
    have h3 := deriv_comp_neg (f := fun s : ℝ ↦ f (x + s • v)) (x := (0 : ℝ))
    simp only [neg_zero, ← h] at h3
    simp only [Function.comp_def] at h2
    rw [← h2]
    -- `d = -d` in a real vector space forces `d = 0`.
    have h4 : (2 : ℝ) • deriv (fun s : ℝ ↦ f (x + s • v)) 0 = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h3]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
  · rw [fderiv_zero_of_not_differentiableAt hd]
    simp

end TauCeti

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

open Function Filter Set
open scoped Topology

/-- Suppose `s` is star-convex about `x` and has nonempty interior. If `f` is locally
invariant near `x` under translations along `v` within `s`, its derivative within `s` at
`x` vanishes on `v`. This includes boundary points where `v` points out of `s`. -/
theorem HasFDerivWithinAt.apply_eq_zero_of_add_smul_eq {s U : Set E} {f : E → G}
    {L : E →L[ℝ] G} {x v : E} (hf : HasFDerivWithinAt f L s x)
    (hs : StarConvex ℝ x s) (hi : (interior s).Nonempty)
    (hU : U ∈ 𝓝[s] x)
    (he : ∀ y ∈ U, ∀ r : ℝ, y + r • v ∈ U → f (y + r • v) = f y) : L v = 0 := by
  -- Compare the segments from x to two points differing by a nonzero multiple of v.
  obtain ⟨a, ha⟩ := hi
  have hc : Continuous (fun r : ℝ ↦ a + r • v) := by fun_prop
  obtain ⟨r, hr, hr₀⟩ := ((hc.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
    (show ∀ᶠ y in 𝓝 (a + (0 : ℝ) • v), y ∈ s from by simpa using mem_interior_iff_mem_nhds.mp ha)
      |>.and self_mem_nhdsWithin).exists
  have hm (y : E) (hy : y ∈ s) : MapsTo (AffineMap.lineMap x y) (Icc (0 : ℝ) 1) s :=
    fun _ hu ↦ hs.segment_subset hy (lineMap_mem_segment ℝ x y hu)
  have hd (y : E) (hy : y ∈ s) :
      HasDerivWithinAt (f ∘ AffineMap.lineMap x y) (L (y - x)) (Icc (0 : ℝ) 1) 0 :=
    (show HasFDerivWithinAt f L s (AffineMap.lineMap x y (0 : ℝ)) by
      simpa using hf).comp_hasDerivWithinAt
      0 AffineMap.hasDerivWithinAt_lineMap (hm y hy)
  have ht (y : E) (hy : y ∈ s) :
      ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] 0, AffineMap.lineMap x y u ∈ U := by
    have hh : Tendsto (AffineMap.lineMap x y) (𝓝[Icc (0 : ℝ) 1] 0) (𝓝[s] x) := by
      simpa using ((AffineMap.lineMap_continuous (R := ℝ) (p := x) (q := y)).continuousWithinAt
        (x := 0)).tendsto_nhdsWithin (hm y hy)
    exact hh hU
  have ha' := interior_subset ha
  have hEq : f ∘ AffineMap.lineMap x (a + r • v) =ᶠ[𝓝[Icc (0 : ℝ) 1] 0]
      f ∘ AffineMap.lineMap x a := by
    filter_upwards [ht a ha', ht _ hr] with u hu hv'
    have heq : AffineMap.lineMap x (a + r • v) u = AffineMap.lineMap x a u + (u * r) • v := by
      simp [AffineMap.lineMap_apply_module, smul_add, mul_smul, add_assoc]
    rw [comp_apply, heq]
    exact he _ hu _ (heq ▸ hv')
  have huniq := uniqueDiffOn_Icc_zero_one (0 : ℝ) (left_mem_Icc.mpr zero_le_one)
  have hzero : r • L v = 0 := by
    simpa only [map_sub, map_add, map_smul, sub_left_inj, add_eq_left] using
      huniq.eq_deriv _ (hd _ hr) ((hd a ha').congr_of_eventuallyEq hEq (by simp))
  exact (smul_eq_zero.mp hzero).resolve_left (ne_of_gt hr₀)
