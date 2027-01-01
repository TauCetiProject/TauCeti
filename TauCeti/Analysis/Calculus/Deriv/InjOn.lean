/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Darboux

/-!
# Injectivity from a half-plane constraint on the derivative

A function `f : 𝕜 → 𝕜` on a convex set, with `𝕜` either `ℝ` or `ℂ`, is injective if a fixed
rotation of its derivative has strictly positive real part. For `𝕜 = ℂ` this is an analytic
univalence criterion that does not require control of the boundary curve. Along the segment
between two points, the real part of the rotated difference quotient is strictly increasing.

The criterion is commonly called the Noshiro--Warschawski criterion. Here the derivative
condition itself implies differentiability, so the domain need not be open.

For a real function continuous on an interval, a derivative that never vanishes in its
interior already gives strict monotonicity in one direction, hence injectivity, by Darboux's
theorem and the mean value theorem. By Darboux's theorem alone, a derivative that vanishes nowhere
on `ℝ` and is positive at one point is positive everywhere (`TauCeti.deriv_pos_of_deriv_ne_zero`).
-/

public section

open RCLike Set

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Noshiro--Warschawski criterion.** A function on a convex set is injective if a fixed
multiple of its derivative has strictly positive real part throughout the set. -/
theorem Convex.injOn_of_re_mul_deriv_pos {U : Set 𝕜} (hU : Convex ℝ U) {f : 𝕜 → 𝕜} (c : 𝕜)
    (hf : ∀ z ∈ U, 0 < re (c * deriv f z)) : InjOn f U := by
  intro x hx y hy hxy
  by_contra hne
  have hd : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let p : ℝ → 𝕜 := fun t => x + t • (y - x)
  let g : ℝ → ℝ := fun t => re (c * f (p t) / (y - x))
  have hp : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ U := fun t ht => hU.add_smul_sub_mem hx hy ht
  -- The real part of the rotated difference quotient has derivative `re (c * deriv f (p t))`.
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (re (c * deriv f (p t))) t := by
    intro t ht
    have hfd : HasDerivAt f (deriv f (p t)) (p t) :=
      (differentiableAt_of_deriv_ne_zero fun h => by simpa [h] using hf _ (hp t ht)).hasDerivAt
    have hpd : HasDerivAt p (y - x) t := by
      simpa [p] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hcomp := HasFDerivAt.comp_hasDerivAt t reCLM.hasFDerivAt
      (((hfd.comp t hpd).const_mul c).div_const (y - x))
    simpa [g, Function.comp_def, mul_div_assoc, hd] using hcomp
  have hmono : StrictMonoOn g (Icc (0 : ℝ) 1) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hf (p t) (hp t (interior_subset ht)))
  exact (hmono (by simp) (by simp) zero_lt_one).ne (by simp [g, p, hxy])

/-- A continuous real function on an interval is strictly increasing or strictly decreasing if its
derivative never vanishes in the interior. No derivative at either endpoint is required. -/
theorem Convex.strictMonoOn_or_strictAntiOn_of_hasDerivWithinAt_ne_zero {s : Set ℝ}
    (hs : Convex ℝ s) {f f' : ℝ → ℝ} (hf : ContinuousOn f s)
    (hd : ∀ x ∈ interior s, HasDerivWithinAt f (f' x) (interior s) x)
    (hne : ∀ x ∈ interior s, f' x ≠ 0) : StrictMonoOn f s ∨ StrictAntiOn f s :=
  (hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne hs.interior hd hne).symm.imp
    (strictMonoOn_of_hasDerivWithinAt_pos hs hf hd) (strictAntiOn_of_hasDerivWithinAt_neg hs hf hd)

/-- A continuous real function on an interval is injective if its derivative never vanishes
in the interior. No derivative at either endpoint is required. -/
theorem Convex.injOn_of_hasDerivWithinAt_ne_zero {s : Set ℝ} (hs : Convex ℝ s) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f s) (hd : ∀ x ∈ interior s, HasDerivWithinAt f (f' x) (interior s) x)
    (hne : ∀ x ∈ interior s, f' x ≠ 0) : InjOn f s :=
  (hs.strictMonoOn_or_strictAntiOn_of_hasDerivWithinAt_ne_zero hf hd hne).elim
    StrictMonoOn.injOn StrictAntiOn.injOn

/-- A real function whose derivative vanishes nowhere on an order-connected set is injective on
that set. -/
theorem Set.OrdConnected.injOn_of_deriv_ne_zero {s : Set ℝ} (hs : s.OrdConnected) {f : ℝ → ℝ}
    (hf : ∀ x ∈ s, deriv f x ≠ 0) : InjOn f s := by
  have hd (x : ℝ) (hx : x ∈ s) := differentiableAt_of_deriv_ne_zero (hf x hx)
  exact hs.convex.injOn_of_hasDerivWithinAt_ne_zero
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).hasDerivAt.hasDerivWithinAt)
    (fun x hx ↦ hf x (interior_subset hx))

namespace TauCeti

/-- A real function whose derivative vanishes nowhere has positive derivative everywhere as soon as
it has positive derivative at one point: by Darboux's theorem the derivative keeps its sign. -/
theorem deriv_pos_of_deriv_ne_zero {f : ℝ → ℝ} (hne : ∀ x, deriv f x ≠ 0) {x₀ : ℝ}
    (h₀ : 0 < deriv f x₀) (x : ℝ) : 0 < deriv f x := by
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne convex_univ
    (fun u _ ↦ (differentiableAt_of_deriv_ne_zero (hne u)).hasDerivAt.hasDerivWithinAt)
    (fun u _ ↦ hne u) with h | h
  · exact absurd h₀ (h x₀ (mem_univ _)).not_gt
  · exact h x (mem_univ _)

end TauCeti
