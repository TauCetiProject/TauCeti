/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Convex.Strong
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Uniform strong convexity near a nondegenerate minimum of a family

Let `g : Λ × W → ℝ` be a family of functions of `w ∈ W` indexed by `l ∈ Λ`, `C²` at `(l₀, w₀)`.
If the Hessian of the slice `w ↦ g (l₀, w)` at `w₀` is coercive, with constant `c`, then for
every `m < c` there is a ball around `w₀` on which every slice `w ↦ g (l, w)` with `l` near `l₀`
is `C²` and `m`-strongly convex. In finite dimension a positive definite Hessian is coercive, so
positive definiteness at the single point `(l₀, w₀)` already gives one strong convexity modulus
and one ball for all nearby slices.

The consequence used for parametric minimization is quadratic growth with uniform constants:
for `l` near `l₀`, every critical point `w` of `g (l, ·)` in the ball satisfies
`g (l, w) + σ ‖v - w‖ ^ 2 ≤ g (l, v)` throughout the ball, with `σ > 0` and the ball independent
of `l`. Along a branch of critical points through a nondegenerate minimizer, such as the one
produced by the implicit function theorem, every point of the branch near `l₀` is therefore a
strict local minimizer with quadratic growth.

The proof transfers the bound on the Hessian of the slice at `(l₀, w₀)` to nearby points through
the continuity of the joint second derivative of `g` (the Hessian of a slice is the joint Hessian
on vertical directions, `TauCeti.fderiv_fderiv_slice_right_apply`), and then uses the
second-order characterisation of strong convexity on an open convex set,
`TauCeti.strongConvexOn_iff_le_fderiv_fderiv_self`.

## Main statements

* `ContDiffAt.exists_eventually_strongConvexOn_ball_of_mul_norm_sq_le`: a coercive Hessian at
  `(l₀, w₀)` gives uniform strong convexity of the nearby slices on a ball, in any real normed
  space.
* `ContDiffAt.exists_eventually_strongConvexOn_ball_of_fderiv_fderiv_pos`: the same from a
  positive definite Hessian, in finite dimension.
* `ContDiffAt.exists_eventually_quadratic_growth_of_mul_norm_sq_le`: uniform quadratic growth
  at the critical points of the nearby slices from a coercive Hessian, in any real normed space.
* `ContDiffAt.exists_eventually_quadratic_growth_of_fderiv_fderiv_pos`: the same from a positive
  definite Hessian, in finite dimension.

## References

* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006, Theorem 2.4
  (second-order sufficient conditions).
* J. F. Bonnans and A. Shapiro, *Perturbation Analysis of Optimization Problems*, Springer, 2000
  (quadratic growth conditions under perturbation).
-/

public section

open Filter Metric
open scoped Topology

variable {Λ W : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {g : Λ × W → ℝ} {l₀ : Λ} {w₀ : W}

namespace ContDiffAt

/-- **Uniform strong convexity of nearby slices.** Let `g : Λ × W → ℝ` be `C²` at `(l₀, w₀)`, and
let the Hessian of the slice `w ↦ g (l₀, w)` at `w₀` satisfy `c ‖v‖² ≤ D²(g (l₀, ·))(w₀)(v, v)`.
Then for every `m < c` there is `δ > 0` such that for every `l` near `l₀` the slice
`w ↦ g (l, w)` is `C²` and `m`-strongly convex on the ball of radius `δ` around `w₀`. -/
theorem exists_eventually_strongConvexOn_ball_of_mul_norm_sq_le
    (hg : ContDiffAt ℝ 2 g (l₀, w₀)) {c m : ℝ} (hm : m < c)
    (hc : ∀ v, c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ fun w ↦ g (l₀, w)) w₀ v v) :
    ∃ δ > 0, ∀ᶠ l in 𝓝 l₀, ContDiffOn ℝ 2 (fun w ↦ g (l, w)) (ball w₀ δ) ∧
      StrongConvexOn (ball w₀ δ) m fun w ↦ g (l, w) := by
  set H := fderiv ℝ (fderiv ℝ g)
  -- Near `(l₀, w₀)`, `g` is `C²` and its Hessian is within `c - m` of the Hessian at `(l₀, w₀)`.
  -- The topology of `→L[ℝ]` is that of the operator norm only up to unfolding instances, so the
  -- ball is passed by `exact`, and its distance is read as a norm through `dist_eq_norm` below.
  have hnear : ∀ᶠ p in 𝓝 (l₀, w₀), ContDiffAt ℝ 2 g p ∧ H p ∈ ball (H (l₀, w₀)) (c - m) :=
    (hg.eventually (by simp)).and
      ((hg.continuousAt_fderiv_fderiv le_rfl).eventually_mem
        (by exact ball_mem_nhds (H (l₀, w₀)) (sub_pos.2 hm)))
  rw [nhds_prod_eq] at hnear
  obtain ⟨pl, hpl, pw, hpw, hprod⟩ := eventually_prod_iff.1 hnear
  obtain ⟨δ, hδ, hball⟩ := eventually_nhds_iff_ball.1 hpw
  refine ⟨δ, hδ, hpl.mono fun l hl ↦ ?_⟩
  have hp {w : W} (hw : w ∈ ball w₀ δ) := hprod hl (hball w hw)
  have hslice {w : W} (hw : w ∈ ball w₀ δ) : ContDiffAt ℝ 2 (fun v ↦ g (l, v)) w :=
    (hp hw).1.comp w (contDiffAt_const.prodMk contDiffAt_id)
  have hcd : ContDiffOn ℝ 2 (fun w ↦ g (l, w)) (ball w₀ δ) :=
    fun w hw ↦ (hslice hw).contDiffWithinAt
  refine ⟨hcd, (TauCeti.strongConvexOn_iff_le_fderiv_fderiv_self isOpen_ball (convex_ball _ _)
    (hcd.differentiableOn (by norm_num))
    (fun w hw ↦ ((hslice hw).hasFDerivAt_fderiv le_rfl).differentiableAt.differentiableWithinAt)).2
    fun w hw v ↦ ?_⟩
  -- On vertical directions, the Hessian of `g` moves by at most `(c - m) ‖v‖²`.
  have hdiff : |(H (l, w) - H (l₀, w₀)) (0, v) (0, v)| ≤ (c - m) * ‖v‖ ^ 2 := by
    have hv : ‖((0 : Λ), v)‖ = ‖v‖ := by simp [Prod.norm_def]
    calc |(H (l, w) - H (l₀, w₀)) (0, v) (0, v)|
        ≤ ‖H (l, w) - H (l₀, w₀)‖ * ‖((0 : Λ), v)‖ * ‖((0 : Λ), v)‖ :=
          (H (l, w) - H (l₀, w₀)).le_opNorm₂ _ _
      _ ≤ (c - m) * ‖v‖ ^ 2 := by
          rw [hv, mul_assoc, ← sq]
          gcongr
          have hH : dist (H (l, w)) (H (l₀, w₀)) < c - m := (hp hw).2
          exact (dist_eq_norm (H (l, w)) (H (l₀, w₀)) ▸ hH).le
  rw [TauCeti.fderiv_fderiv_slice_right_apply (hp hw).1]
  have h₀ := hc v
  rw [TauCeti.fderiv_fderiv_slice_right_apply hg] at h₀
  simp only [sub_apply] at hdiff
  linarith [(abs_le.1 hdiff).1]

/-- **Uniform strong convexity of nearby slices, finite-dimensional form.** Let `W` be
finite-dimensional, `g : Λ × W → ℝ` be `C²` at `(l₀, w₀)`, and the Hessian of the slice
`w ↦ g (l₀, w)` at `w₀` be positive definite. Then there are `m > 0` and `δ > 0` such that for every
`l` near `l₀` the slice `w ↦ g (l, w)` is `C²` and `m`-strongly convex on the ball of radius `δ`
around `w₀`. -/
theorem exists_eventually_strongConvexOn_ball_of_fderiv_fderiv_pos [FiniteDimensional ℝ W]
    (hg : ContDiffAt ℝ 2 g (l₀, w₀))
    (hpos : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ fun w ↦ g (l₀, w)) w₀ v v) :
    ∃ m > 0, ∃ δ > 0, ∀ᶠ l in 𝓝 l₀, ContDiffOn ℝ 2 (fun w ↦ g (l, w)) (ball w₀ δ) ∧
      StrongConvexOn (ball w₀ δ) m fun w ↦ g (l, w) := by
  -- In finite dimension, positivity on the compact unit sphere makes the Hessian coercive.
  obtain ⟨c, hc, hle⟩ := (isCompact_singleton (x := ())).exists_pos_forall_mul_norm_sq_le
    (b := fun _ ↦ fderiv ℝ (fderiv ℝ fun w ↦ g (l₀, w)) w₀) continuousOn_const fun _ _ ↦ hpos
  obtain ⟨δ, hδ, h⟩ :=
    hg.exists_eventually_strongConvexOn_ball_of_mul_norm_sq_le (half_lt_self hc) (hle () rfl)
  exact ⟨c / 2, half_pos hc, δ, hδ, h⟩

/-- **Uniform quadratic growth at nearby critical points.** Let `g : Λ × W → ℝ` be `C²` at
`(l₀, w₀)`, and let the Hessian of the slice `w ↦ g (l₀, w)` at `w₀` satisfy
`c ‖v‖² ≤ D²(g (l₀, ·))(w₀)(v, v)`. Then for every `σ < c / 2` there is `δ > 0` such that for
every `l` near `l₀`, every critical point `w` of `g (l, ·)` in the ball of radius `δ` around `w₀`
satisfies `g (l, w) + σ ‖v - w‖² ≤ g (l, v)` for every `v` in that ball. -/
theorem exists_eventually_quadratic_growth_of_mul_norm_sq_le
    (hg : ContDiffAt ℝ 2 g (l₀, w₀)) {c σ : ℝ} (hσ : σ < c / 2)
    (hc : ∀ v, c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ fun w ↦ g (l₀, w)) w₀ v v) :
    ∃ δ > 0, ∀ᶠ l in 𝓝 l₀, ∀ w ∈ ball w₀ δ, fderiv ℝ (fun v ↦ g (l, v)) w = 0 →
      ∀ v ∈ ball w₀ δ, g (l, w) + σ * ‖v - w‖ ^ 2 ≤ g (l, v) := by
  obtain ⟨δ, hδ, h⟩ :=
    hg.exists_eventually_strongConvexOn_ball_of_mul_norm_sq_le (m := 2 * σ) (by linarith) hc
  refine ⟨δ, hδ, h.mono fun l hl w hw hcrit v hv ↦ ?_⟩
  -- The first-order inequality of strong convexity, with zero derivative at `w`.
  have hd : HasFDerivWithinAt (fun v ↦ g (l, v)) (0 : W →L[ℝ] ℝ) (ball w₀ δ) w := by
    rw [← hcrit]
    exact ((hl.1.differentiableOn (by norm_num)).differentiableAt
      (isOpen_ball.mem_nhds hw)).hasFDerivAt.hasFDerivWithinAt
  simpa using hl.2.add_add_le_of_hasFDerivWithinAt hw hv hd

/-- **Uniform quadratic growth at nearby critical points, finite-dimensional form.** Let `W` be
finite-dimensional, `g : Λ × W → ℝ` be `C²` at `(l₀, w₀)`, and the Hessian of the slice
`w ↦ g (l₀, w)` at `w₀` be positive definite. Then there are `σ > 0` and `δ > 0` such that for
every `l` near `l₀`, every critical point `w` of `g (l, ·)` in the ball of radius `δ` around `w₀`
satisfies `g (l, w) + σ ‖v - w‖² ≤ g (l, v)` for every `v` in that ball. In particular each such
`w` is a strict local minimizer of `g (l, ·)`. -/
theorem exists_eventually_quadratic_growth_of_fderiv_fderiv_pos [FiniteDimensional ℝ W]
    (hg : ContDiffAt ℝ 2 g (l₀, w₀))
    (hpos : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ fun w ↦ g (l₀, w)) w₀ v v) :
    ∃ σ > 0, ∃ δ > 0, ∀ᶠ l in 𝓝 l₀, ∀ w ∈ ball w₀ δ, fderiv ℝ (fun v ↦ g (l, v)) w = 0 →
      ∀ v ∈ ball w₀ δ, g (l, w) + σ * ‖v - w‖ ^ 2 ≤ g (l, v) := by
  -- In finite dimension, positivity on the compact unit sphere makes the Hessian coercive.
  obtain ⟨c, hc, hle⟩ := (isCompact_singleton (x := ())).exists_pos_forall_mul_norm_sq_le
    (b := fun _ ↦ fderiv ℝ (fderiv ℝ fun w ↦ g (l₀, w)) w₀) continuousOn_const fun _ _ ↦ hpos
  exact ⟨c / 4, by positivity,
    hg.exists_eventually_quadratic_growth_of_mul_norm_sq_le (by linarith) (hle () rfl)⟩

end ContDiffAt
