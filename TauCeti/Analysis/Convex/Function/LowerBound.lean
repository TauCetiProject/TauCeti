/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Normed.Affine.AddTorsor
import TauCeti.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Function.Along
import TauCeti.Topology.MetricSpace.Pseudo.LowerBound

/-!
# Lower bounds for strongly convex functions

Positive strong convexity and a local lower bound within the domain at a single
point give a global lower bound on the domain.

On a finite-dimensional real inner product space, a function that is `m`-strongly convex on the
whole space grows at least like `c ‖x‖ ^ 2` for every `c < m / 2`
(`StrongConvexOn.exists_add_mul_sq_norm_le`). Subtracting `m / 2 * ‖x‖ ^ 2` leaves a finite
convex function, which is continuous and so lies above a continuous affine function; the linear
part of that affine function is absorbed by the margin `m / 2 - c`. For `m > 0` this quadratic
growth makes `exp (-g)` integrable (`StrongConvexOn.integrable_exp_neg`, in
`TauCeti.MeasureTheory.Integral.Exp.StrongConvex`), so that `exp (-g)` normalises to a probability
density.
-/

public section

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} {f : E → ℝ} {μ : ℝ} {x : E}

/-- A strongly convex function with positive modulus is bounded below on its domain if it
has a local lower bound within the domain at one of its points. -/
theorem StrongConvexOn.bddBelow_image_of_eventually_le
    (hf : StrongConvexOn s μ f) (hμ : 0 < μ) (hx : x ∈ s) {L : ℝ}
    (hlow : ∀ᶠ y in 𝓝[s] x, L ≤ f y) : BddBelow (f '' s) := by
  let g : s → EReal := fun y ↦ f y
  let x₀ : s := ⟨x, hx⟩
  have hg : ∀ᶠ y in 𝓝 x₀, (L : EReal) ≤ g y := by
    rw [nhdsWithin_eq_map_subtypeVal hx, eventually_map] at hlow
    exact hlow.mono fun _ hy ↦ EReal.coe_le_coe_iff.2 hy
  have hb := TauCeti.iInf_ne_bot_of_eventually_le hg (EReal.coe_ne_top _) hμ (fun y _ ↦ ?_)
  · obtain ⟨a, _, ha⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.mpr hb)
    refine ⟨a, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact EReal.coe_le_coe_iff.1 (ha.le.trans (iInf_le g ⟨y, hy⟩))
  · refine ⟨dist x (y : E), fun t ht ↦ ?_⟩
    let z : s := ⟨AffineMap.lineMap x (y : E) t,
      hf.1.lineMap_mem hx y.property ht⟩
    refine ⟨z, ?_, ?_⟩
    · simpa only [x₀, z, Subtype.dist_eq, Real.norm_of_nonneg ht.1] using
        (dist_left_lineMap x (y : E) t).le
    · have hcurve := hf.convexAlong_lineMap hx y.property
      simpa only [g, x₀, z, AffineMap.lineMap_apply_zero,
        AffineMap.lineMap_apply_one] using TauCeti.convexAlong_def.mp hcurve t ht

section InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {g : F → ℝ} {m : ℝ}

/-- A function that is `m`-strongly convex on a finite-dimensional real inner product space grows
at least like `c ‖x‖ ^ 2` for every `c < m / 2`: some constant `a` has `a + c ‖x‖ ^ 2 ≤ g x` for
every `x`. The modulus `m` may have either sign. -/
theorem StrongConvexOn.exists_add_mul_sq_norm_le (hg : StrongConvexOn univ m g) {c : ℝ}
    (hc : c < m / 2) : ∃ a, ∀ x, a + c * ‖x‖ ^ 2 ≤ g x := by
  have hconv := strongConvexOn_iff_convex.1 hg
  obtain ⟨l, b, hl, -⟩ := hconv.exists_affine_le_of_lt (𝕜 := ℝ) (mem_univ 0) (sub_one_lt _)
    isClosed_univ (hconv.continuousOn isOpen_univ).lowerSemicontinuousOn
  refine ⟨b - (m / 2 - c)⁻¹ * (‖l‖ / 2) ^ 2, fun x ↦ ?_⟩
  have haff : l x + b ≤ g x - m / 2 * ‖x‖ ^ 2 := by simpa using hl ⟨x, mem_univ x⟩
  have hlx : -(‖l‖ * ‖x‖) ≤ l x := neg_le_of_abs_le (by simpa using l.le_opNorm x)
  -- `‖l‖ ‖x‖ ≤ δ ‖x‖ ^ 2 + δ⁻¹ (‖l‖ / 2) ^ 2` with `δ = m / 2 - c` absorbs the linear part.
  have hamgm := two_mul_le_add_mul_sq (a := ‖x‖) (b := ‖l‖ / 2) (sub_pos.2 hc)
  linarith

end InnerProductSpace
