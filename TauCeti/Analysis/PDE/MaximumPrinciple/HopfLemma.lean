/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Geometry.Euclidean.Triangle
import TauCeti.Analysis.Normed.Module.Ball.Touching
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Hopf's boundary-point lemma and the strong maximum principle in non-divergence form

Let `B = ball y R` be a ball in `ℝⁿ = EuclideanSpace ℝ ι` and let `x₀` lie on its bounding
sphere. This file proves **Hopf's boundary-point lemma** for the second-order operator in
non-divergence form

`L u = ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu`

with a zeroth-order coefficient `c`, and deduces the **strong maximum principle**. On `B` the
coefficient matrix `a` is elliptic, `λ ‖ξ‖² ≤ ξᵀ a ξ` with `λ > 0`, and has trace at most `Λ`,
the drift is bounded, `‖b‖ ≤ β`, and `c ≤ γ`. Let `u` be `C²` in `B`, continuous at `x₀` relative
to `B`, a subsolution `c u ≤ L u` in `B`, and strictly below `u x₀` there. If `c = 0`, or `c ≥ 0`
and `u x₀ ≥ 0`, or `u x₀ = 0`, then `u` leaves `x₀` along the outer normal `ν = (x₀ - y) / R` at
a positive linear rate: `ε t ≤ u x₀ - u (x₀ - t ν)` for some `ε > 0` and all small `t > 0`. In
particular a left derivative of `t ↦ u (x₀ + t ν)` at `0`, if it exists, is positive.

The rate depends on `u` only through its margin below `u x₀` away from `x₀`. There is a constant
`κ > 0` depending only on `λ`, `Λ`, `β`, `γ` and `R` such that `ε = κ (u x₀ - M)` works for
`0 < t < R / 4` whenever `u ≤ M` on the concentric ball of radius `3 R / 4`; explicitly
`κ = α (R / 2) exp (-α (R / 2)²)` with `α = 1 + (2 |Λ| + R |β| + |γ|) / (λ R² / 4)`. The constant
sees the dimension only through the trace bound `Λ`, and does not depend on the centre of the ball,
the boundary point, the coefficients beyond these bounds, or `u`.

The coefficients need no regularity, not even measurability, `a` need not be symmetric, and
nothing is assumed outside `B`. A coefficient field with
`TauCeti.PDE.UniformlyEllipticOn (ball y R) a λ Λ` supplies the hypotheses on `a` through
`UniformlyEllipticOn.lower_bound` and `UniformlyEllipticOn.trace_le`. The sign conditions are
Gilbarg–Trudinger's: with the subsolution condition written `c u ≤ L u`, their `c ≤ 0` reads
`c ≥ 0` here.

The proof is the classical one. On the ball `B'` of radius `R / 2` about the midpoint of `y` and
`x₀`, which lies in `B` except for the point `x₀`, the Gaussian barrier
`v = exp (-α ‖· - y'‖²) - exp (-α (R / 2)²)` vanishes on `∂B'` and satisfies

`L v = (4 α² ⟪x - y', a (x - y')⟫ - 2 α tr a - 2 α ⟪x - y', b⟫) exp (-α ‖x - y'‖²)`,

so it is a subsolution on the annulus `R / 4 ≤ ‖x - y'‖ ≤ R / 2` once `α` is large compared with
the bounds, a choice made from the bounds alone. With `m` the margin of `u` below `u x₀` on the
inner sphere, the weak maximum principle
`TauCeti.PDE.le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier` bounds `u + m v` by
`u x₀` on the annulus, and `v` grows linearly along the inward normal, at the rate
`α (R / 2) exp (-α (R / 2)²)`.

The strong maximum principle follows as for the Laplacian in
`TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple`: if a subsolution attained
its maximum at a point near which it is not constant, a ball in the region where it is smaller
would touch the level set of the maximum at an interior local maximum, where Hopf's lemma makes
the derivative along the normal positive. Both proofs share this touching-ball step,
`TauCeti.eventually_eq_of_isLocalMax_of_forall_not_lt_ball`, and the spreading of local constancy
over a preconnected set, `IsPreconnected.eqOn_const_of_eventually_eq`.

## Main declarations

* `TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_exp_neg_mul_norm_sub_sq`: `L` applied to the
  Gaussian `exp (-α ‖· - y‖²)`.
* `TauCeti.PDE.mul_le_sum_mul_fderiv_fderiv_add_fderiv_exp_neg_mul_norm_sub_sq_sub`: the shifted
  Gaussian barrier is a subsolution on an annulus.
* `TauCeti.PDE.exists_pos_forall_mul_sub_mul_le_sub_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv`:
  **Hopf's boundary-point lemma with explicit constants**, the inward difference quotients are at
  least `κ` times the margin of `u`, with `κ` depending only on `λ`, `Λ`, `β`, `γ` and `R`.
* `TauCeti.PDE.exists_pos_mul_le_sub_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv`: **Hopf's
  boundary-point lemma**, the inward difference quotients are bounded below by a positive
  constant.
* `exists_pos_forall_mul_sub_le_of_hasDerivWithinAt_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv`:
  the derivative form with explicit constants, the outer normal derivative is at least `κ` times
  the margin of `u`.
* `TauCeti.PDE.pos_of_hasDerivWithinAt_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv`: the
  derivative form, the outer normal derivative is positive where it exists.
* `TauCeti.PDE.fderiv_pos_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv`: the full derivative
  form, `0 < fderiv ℝ u x₀ (x₀ - y)` when `u` is differentiable at `x₀`.
* `TauCeti.PDE.eventually_eq_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_of_isLocalMax`: a
  subsolution with a nonnegative local maximum is constant near it.
* `TauCeti.PDE.eqOn_const_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_of_isMaxOn`: **the strong
  maximum principle** for `c ≥ 0` on a preconnected open set.
* `TauCeti.PDE.eqOn_const_of_sum_mul_fderiv_fderiv_add_fderiv_nonneg_of_isMaxOn`: the strong
  maximum principle for `c = 0`, with no sign condition on the maximum.
* `TauCeti.PDE.eqOn_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_of_eq`: the strong
  comparison principle, with no sign condition on `c`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 3.2 (Lemma 3.4 and Theorem 3.5).
* E. Hopf, *A remark on linear elliptic differential equations of second order*, Proc. Amer.
  Math. Soc. 3 (1952), 791–793.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Filter Function Matrix Metric Set RealInnerProductSpace Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Gaussian barrier.** The operator `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ + ∂_v` applied to
`g = exp (-α ‖· - y‖²)` is `(4 α² (x - y)ᵀ A (x - y) - 2 α tr A - 2 α ⟪x - y, v⟫) g`. The matrix
need not be symmetric. -/
theorem sum_mul_fderiv_fderiv_add_fderiv_exp_neg_mul_norm_sub_sq (A : Matrix ι ι ℝ)
    (α : ℝ) (y x v : EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ fun z ↦ Real.exp (-α * ‖z - y‖ ^ 2)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (fun z ↦ Real.exp (-α * ‖z - y‖ ^ 2)) x v =
    (4 * α ^ 2 * A.toQuadraticForm' (x - y) - 2 * α * A.trace - 2 * α * ⟪x - y, v⟫) *
      Real.exp (-α * ‖x - y‖ ^ 2) := by
  set g := Real.exp (-α * ‖x - y‖ ^ 2)
  have hD2 (i j : ι) : fderiv ℝ (fderiv ℝ fun z ↦ Real.exp (-α * ‖z - y‖ ^ 2)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      4 * α ^ 2 * g * ((x - y) i * (x - y) j) - 2 * α * g * (if i = j then 1 else 0) := by
    rw [fderiv_fderiv_exp_neg_mul_norm_sub_sq_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp [g, EuclideanSpace.inner_single_right]
      ring
    · simp [g, EuclideanSpace.inner_single_right, hij, hij.symm]
      ring
  have hD1 : fderiv ℝ (fun z ↦ Real.exp (-α * ‖z - y‖ ^ 2)) x v = -2 * α * g * ⟪x - y, v⟫ := by
    rw [(hasFDerivAt_exp_neg_mul_norm_sub_sq α y x).fderiv, _root_.smul_apply,
      innerSL_apply_apply, smul_eq_mul]
  have hsum : ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ fun z ↦ Real.exp (-α * ‖z - y‖ ^ 2)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      4 * α ^ 2 * g * A.toQuadraticForm' (x - y) - 2 * α * g * A.trace := by
    simp only [hD2, toQuadraticForm'_apply, dotProduct, mulVec, Matrix.trace, Matrix.diag,
      Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, WithLp.ofLp_sub]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, hD1]
  ring

/-- On the annulus `ρ ≤ ‖x - y‖ ≤ R`, the shifted Gaussian barrier
`w = exp (-α ‖· - y‖²) - exp (-α R²)` is a subsolution, `c w ≤ ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼw + ∂_v w`, once
`α ≥ 1` is large compared with `tr A / λ`, `R ‖v‖ / λ` and `c / λ`, all measured against `ρ²`. -/
theorem mul_le_sum_mul_fderiv_fderiv_add_fderiv_exp_neg_mul_norm_sub_sq_sub
    {A : Matrix ι ι ℝ} {y x v : EuclideanSpace ℝ ι} {lam Λ β γ ρ R α c : ℝ} (hlam : 0 ≤ lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) (htr : A.trace ≤ Λ)
    (hv : ‖v‖ ≤ β) (hc : 0 ≤ c) (hcγ : c ≤ γ) (hρ : 0 ≤ ρ) (hρx : ρ ≤ ‖x - y‖)
    (hxR : ‖x - y‖ ≤ R) (hα : 1 ≤ α)
    (hαbig : 2 * |Λ| + 2 * R * |β| + |γ| ≤ 4 * lam * ρ ^ 2 * α) :
    c * (Real.exp (-α * ‖x - y‖ ^ 2) - Real.exp (-α * R ^ 2)) ≤
      ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ fun z ↦ Real.exp (-α * ‖z - y‖ ^ 2) -
        Real.exp (-α * R ^ 2)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (fun z ↦ Real.exp (-α * ‖z - y‖ ^ 2) - Real.exp (-α * R ^ 2)) x v := by
  have hD : fderiv ℝ (fun z : EuclideanSpace ℝ ι ↦ Real.exp (-α * ‖z - y‖ ^ 2) -
      Real.exp (-α * R ^ 2)) = fderiv ℝ fun z ↦ Real.exp (-α * ‖z - y‖ ^ 2) :=
    funext fun _ ↦ fderiv_sub_const _
  rw [hD, sum_mul_fderiv_fderiv_add_fderiv_exp_neg_mul_norm_sub_sq]
  set g := Real.exp (-α * ‖x - y‖ ^ 2)
  have hg : 0 < g := Real.exp_pos _
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hxR
  -- The zeroth-order term is at most `|γ| g`.
  have hlhs : c * (g - Real.exp (-α * R ^ 2)) ≤ |γ| * g := by
    have := Real.exp_pos (-α * R ^ 2)
    nlinarith [le_abs_self γ]
  -- The quadratic form is at least `λ ρ²`, the drift term at most `R |β|`.
  have hQ : lam * ρ ^ 2 ≤ A.toQuadraticForm' (x - y) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hρx 2) hlam).trans (hA (x - y))
  have hinner : ⟪x - y, v⟫ ≤ R * |β| :=
    (real_inner_le_norm _ _).trans (mul_le_mul hxR (hv.trans (le_abs_self β)) (norm_nonneg _) hR0)
  refine hlhs.trans (mul_le_mul_of_nonneg_right ?_ hg.le)
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  nlinarith [mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ 4 * α ^ 2),
    mul_le_mul_of_nonneg_left hαbig hα0, mul_le_mul_of_nonneg_left (le_abs_self Λ) hα0,
    mul_le_mul_of_nonneg_left hinner hα0, mul_le_mul_of_nonneg_right hα (abs_nonneg γ)]

variable {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c u : EuclideanSpace ℝ ι → ℝ} {y x₀ : EuclideanSpace ℝ ι} {R lam Λ β γ : ℝ}

omit [DecidableEq ι] in
/-- The closed ball of radius `R / 2` about the midpoint of `y` and a point `x₀` at distance `R`
from `y` lies in `ball y R`, except for the point `x₀`: by Apollonius's theorem,
`dist x y ^ 2 + dist x x₀ ^ 2 ≤ R ^ 2` on it. -/
private theorem mem_ball_of_dist_midpoint_le (hx₀ : dist x₀ y = R) {x : EuclideanSpace ℝ ι}
    (hx : dist x (midpoint ℝ y x₀) ≤ R / 2) (hxx₀ : x ≠ x₀) : x ∈ ball y R := by
  have h := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
    x y x₀
  rw [dist_comm y x₀, hx₀] at h
  have hpos : 0 < dist x x₀ := dist_pos.mpr hxx₀
  have hR : 0 ≤ R := hx₀ ▸ dist_nonneg
  rw [mem_ball]
  nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := x) (y := midpoint ℝ y x₀)]

omit [DecidableEq ι] in
/-- A function that is `C²` in `ball y R` and continuous at `x₀` relative to it is continuous on the
closed ball of radius `R / 2` about the midpoint of `y` and `x₀`. -/
private theorem continuousOn_closedBall_midpoint (hx₀ : dist x₀ y = R)
    (hcd : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x) (hcont : ContinuousWithinAt u (ball y R) x₀) :
    ContinuousOn u (closedBall (midpoint ℝ y x₀) (R / 2)) := by
  intro x hx
  by_cases hxx₀ : x = x₀
  · subst hxx₀
    refine (continuousWithinAt_insert_self.mpr hcont).mono fun z hz ↦ ?_
    by_cases hzx : z = x
    · exact hzx ▸ mem_insert _ _
    · exact mem_insert_of_mem _ (mem_ball_of_dist_midpoint_le hx₀ hz hzx)
  · exact (hcd x (mem_ball_of_dist_midpoint_le hx₀ hx hxx₀)).continuousAt.continuousWithinAt

omit [DecidableEq ι] in
/-- The interior of the annulus `R / 4 ≤ ‖x - y'‖ ≤ R / 2` about the midpoint `y'` of `y` and `x₀`
lies in `ball y R`. -/
private theorem mem_ball_of_mem_interior_closedBall_sdiff_ball (hR : 0 < R)
    (hx₀ : dist x₀ y = R) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ interior (closedBall (midpoint ℝ y x₀) (R / 2) \ ball (midpoint ℝ y x₀) (R / 4))) :
    x ∈ ball y R := by
  have hxB : x ∈ ball (midpoint ℝ y x₀) (R / 2) := by
    rw [← interior_closedBall _ (by positivity : R / 2 ≠ 0)]
    exact interior_mono sdiff_subset hx
  refine mem_ball_of_dist_midpoint_le hx₀ (interior_subset hx).1 fun h ↦ ?_
  rw [h, mem_ball, dist_comm, dist_midpoint_right, Real.norm_two, dist_comm, hx₀] at hxB
  linarith

/-- **The maximum principle step of Hopf's lemma**, under the sign conditions `c ≥ 0` and
`u x₀ ≥ 0`. Let `y'` be the midpoint of `y` and `x₀`, and let `α ≥ 1` be large compared with
`Λ / λ`, `R β / λ` and `γ / λ`, measured against `(R / 4)²`, so that the Gaussian barrier
`v = exp (-α ‖· - y'‖²) - exp (-α (R / 2)²)` is a subsolution on the annulus
`R / 4 ≤ ‖x - y'‖ ≤ R / 2`, on whose outer sphere it vanishes. If `u ≤ u x₀ - m` on the inner
sphere, with `m ≥ 0`, then `u + m v ≤ u x₀` on the annulus. -/
private theorem add_mul_le_of_mem_closedBall_sdiff_ball (hR : 0 < R) (hx₀ : x₀ ∈ sphere y R)
    (hlam : 0 < lam)
    (ha : ∀ x ∈ ball y R, ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (htr : ∀ x ∈ ball y R, (a x).trace ≤ Λ) (hb : ∀ x ∈ ball y R, ‖b x‖ ≤ β)
    (hc : ∀ x ∈ ball y R, 0 ≤ c x) (hcγ : ∀ x ∈ ball y R, c x ≤ γ)
    (hcd : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x) (hcont : ContinuousWithinAt u (ball y R) x₀)
    (hsub : ∀ x ∈ ball y R, c x * u x ≤
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ u x (b x))
    (hlt : ∀ x ∈ ball y R, u x < u x₀) (hnonneg : 0 ≤ u x₀) {m α : ℝ} (hm : 0 ≤ m)
    (hSm : ∀ x ∈ sphere (midpoint ℝ y x₀) (R / 4), u x ≤ u x₀ - m) (hα1 : 1 ≤ α)
    (hαbig : 2 * |Λ| + 2 * (R / 2) * |β| + |γ| ≤ 4 * lam * (R / 4) ^ 2 * α)
    {x : EuclideanSpace ℝ ι}
    (hx : x ∈ closedBall (midpoint ℝ y x₀) (R / 2) \ ball (midpoint ℝ y x₀) (R / 4)) :
    u x + m * (Real.exp (-α * ‖x - midpoint ℝ y x₀‖ ^ 2) - Real.exp (-α * (R / 2) ^ 2)) ≤
      u x₀ := by
  rw [mem_sphere] at hx₀
  have hne : x₀ ≠ y := fun h ↦ by rw [h, dist_self] at hx₀; exact hR.ne hx₀
  have : Nonempty ι := not_isEmpty_iff.mp fun h ↦ hne (PiLp.ext fun i ↦ isEmptyElim i)
  -- The interior of the annulus lies in `B`.
  have hint : ∀ ⦃x⦄, x ∈ interior (closedBall (midpoint ℝ y x₀) (R / 2) \
      ball (midpoint ℝ y x₀) (R / 4)) → x ∈ ball y R ∧ R / 4 ≤ dist x (midpoint ℝ y x₀) ∧
      dist x (midpoint ℝ y x₀) ≤ R / 2 := fun x hx ↦
    ⟨mem_ball_of_mem_interior_closedBall_sdiff_ball hR hx₀ hx, not_lt.mp (interior_subset hx).2,
      (interior_subset hx).1⟩
  set y' := midpoint ℝ y x₀
  set r := R / 2
  set ρ := R / 4
  have hρ0 : 0 < ρ := by positivity
  set v : EuclideanSpace ℝ ι → ℝ := fun x ↦
    Real.exp (-α * ‖x - y'‖ ^ 2) - Real.exp (-α * r ^ 2) with hv
  have hvcd : ContDiff ℝ 2 v :=
    ((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).exp).sub contDiff_const
  have hvle : ∀ x, v x ≤ 1 := fun x ↦ by
    have h1 : Real.exp (-α * ‖x - y'‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x - y'‖])
    linarith [Real.exp_pos (-α * r ^ 2)]
  -- The weak maximum principle on the compact annulus bounds `u + m v` by `u x₀`.
  refine le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier (f := u + m • v)
    ((isCompact_closedBall _ _).diff isOpen_ball) hlam (fun x hx ↦ ha x (hint hx).1)
    (fun x hx ↦ hb x (hint hx).1) (fun x hx ↦ hc x (hint hx).1) hnonneg ?_ ?_ ?_ ?_ hx
  · exact ((continuousOn_closedBall_midpoint hx₀ hcd hcont).mono sdiff_subset).add
      (hvcd.continuous.continuousOn.const_smul m)
  · exact fun x hx ↦ (hcd x (hint hx).1).add (hvcd.contDiffAt.const_smul m)
  · -- In the interior, `u` and the barrier `v` are subsolutions, hence so is `u + m v`.
    intro x hx
    obtain ⟨hxB, hρx, hxr⟩ := hint hx
    rw [sum_mul_fderiv_fderiv_add_fderiv_add_smul (hcd x hxB) hvcd.contDiffAt]
    have hbar := mul_le_sum_mul_fderiv_fderiv_add_fderiv_exp_neg_mul_norm_sub_sq_sub
      (A := a x) (v := b x) (y := y') hlam.le (ha x hxB) (htr x hxB) (hb x hxB) (hc x hxB)
      (hcγ x hxB) hρ0.le (by rwa [← dist_eq_norm]) (by rwa [← dist_eq_norm]) hα1 hαbig
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hsub x hxB, mul_le_mul_of_nonneg_left hbar hm]
  · intro x hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases frontier_closedBall_sdiff_ball_subset y' ρ r hx with hxr | hxρ
    · -- On the outer sphere the barrier vanishes.
      rw [mem_sphere] at hxr
      have hv0 : v x = 0 := by simp only [hv, ← dist_eq_norm, hxr, sub_self]
      rw [hv0, mul_zero, add_zero]
      by_cases hxx₀ : x = x₀
      · rw [hxx₀]
      · exact (hlt x (mem_ball_of_dist_midpoint_le hx₀ hxr.le hxx₀)).le
    · -- Otherwise `x` lies on the inner sphere, where the margin absorbs the barrier.
      nlinarith [hSm x hxρ, mul_le_mul_of_nonneg_left (hvle x) hm]

/-- The quantitative core of Hopf's lemma, under the sign conditions `c ≥ 0` and `u x₀ ≥ 0`. Let
`α ≥ 1` be large compared with `Λ / λ`, `R β / λ` and `γ / λ`, measured against `(R / 4)²`, and let
`u ≤ M` on the sphere of radius `R / 4` about the midpoint of `y` and `x₀`. Then for `0 < t < R / 4`
the inward difference quotient `(u x₀ - u (x₀ - t ν)) / t` is at least
`α (R / 2) exp (-α (R / 2)²) (u x₀ - M)`. -/
private theorem mul_sub_mul_le_sub_of_mul_le_of_nonneg (hR : 0 < R) (hx₀ : x₀ ∈ sphere y R)
    (hlam : 0 < lam)
    (ha : ∀ x ∈ ball y R, ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (htr : ∀ x ∈ ball y R, (a x).trace ≤ Λ) (hb : ∀ x ∈ ball y R, ‖b x‖ ≤ β)
    (hc : ∀ x ∈ ball y R, 0 ≤ c x) (hcγ : ∀ x ∈ ball y R, c x ≤ γ)
    (hcd : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x) (hcont : ContinuousWithinAt u (ball y R) x₀)
    (hsub : ∀ x ∈ ball y R, c x * u x ≤
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ u x (b x))
    (hlt : ∀ x ∈ ball y R, u x < u x₀) (hnonneg : 0 ≤ u x₀) {M α : ℝ}
    (hM : ∀ x ∈ sphere (midpoint ℝ y x₀) (R / 4), u x ≤ M) (hα1 : 1 ≤ α)
    (hαbig : 2 * |Λ| + 2 * (R / 2) * |β| + |γ| ≤ 4 * lam * (R / 4) ^ 2 * α) {t : ℝ}
    (ht : t ∈ Ioo 0 (R / 4)) :
    α * (R / 2) * Real.exp (-α * (R / 2) ^ 2) * (u x₀ - M) * t ≤
      u x₀ - u (x₀ - t • (R⁻¹ • (x₀ - y))) := by
  have hdist : dist x₀ y = R := mem_sphere.mp hx₀
  -- `u` stays a margin `m₀ = max (u x₀ - M) 0` below `u x₀` on the inner sphere of the annulus,
  -- which lies in `B`.
  have hSm₀ : ∀ x ∈ sphere (midpoint ℝ y x₀) (R / 4), u x ≤ u x₀ - max (u x₀ - M) 0 := by
    intro x hx
    have hxB : x ∈ ball y R := mem_ball_of_dist_midpoint_le hdist
      (by rw [mem_sphere.mp hx]; linarith) fun h ↦ by
        rw [h, mem_sphere, dist_comm, dist_midpoint_right, Real.norm_two, dist_comm, hdist] at hx
        linarith
    rcases max_cases (u x₀ - M) 0 with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
      linarith [hM x hx]
    · rw [h, sub_zero]
      exact (hlt x hxB).le
  -- The point `x = x₀ - t ν` lies on the annulus, at distance `R / 2 - t` from the midpoint.
  set x := x₀ - t • (R⁻¹ • (x₀ - y)) with hxdef
  have hxy' : dist x (midpoint ℝ y x₀) = R / 2 - t := by
    have h : x - midpoint ℝ y x₀ = (2⁻¹ - t * R⁻¹) • (x₀ - y) := by
      rw [hxdef, midpoint_eq_smul_add, invOf_eq_inv]
      module
    rw [dist_eq_norm, h, norm_smul, Real.norm_eq_abs, ← dist_eq_norm x₀ y, hdist,
      abs_of_nonneg (by rw [sub_nonneg, ← div_eq_mul_inv, div_le_iff₀ hR]; linarith [ht.2])]
    field_simp
  have hw := add_mul_le_of_mem_closedBall_sdiff_ball hR hx₀ hlam ha htr hb hc hcγ hcd hcont hsub
    hlt hnonneg (le_max_right _ 0) hSm₀ hα1 hαbig (x := x)
    ⟨mem_closedBall.mpr (by linarith [ht.1]), fun h ↦ by rw [mem_ball] at h; linarith [ht.2]⟩
  -- Along the inward normal, the barrier grows at least linearly.
  have hvx : α * (R / 2) * Real.exp (-α * (R / 2) ^ 2) * t ≤
      Real.exp (-α * ‖x - midpoint ℝ y x₀‖ ^ 2) - Real.exp (-α * (R / 2) ^ 2) := by
    rw [← dist_eq_norm, hxy']
    exact mul_exp_neg_mul_sq_mul_le_exp_neg_mul_sub_sq_sub (by linarith) ht.1.le
      (by linarith [ht.2])
  have hκ : 0 ≤ α * (R / 2) * Real.exp (-α * (R / 2) ^ 2) * t := by
    have : 0 ≤ α := zero_le_one.trans hα1
    have : 0 ≤ t := ht.1.le
    positivity
  nlinarith [mul_le_mul_of_nonneg_left hvx (le_max_right (u x₀ - M) 0),
    le_max_left (u x₀ - M) 0]

/-- **Hopf's boundary-point lemma with explicit constants.** For the elliptic operator in
non-divergence form `L u = ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu` with zeroth-order coefficient `c`, there is a
constant `κ > 0` depending only on the ellipticity constant `λ`, the bound `Λ` on the trace of `a`,
the bound `β` on `b`, the upper bound `γ` on `c` and the radius `R`, such that the following holds.
Let `B = ball y R`, let `x₀` lie on its bounding sphere, and on `B` let `a` be elliptic,
`λ ‖ξ‖² ≤ ξᵀ a ξ`, with trace at most `Λ`, let `‖b‖ ≤ β` and `c ≤ γ`. Let `u` be `C²` in `B`,
continuous at `x₀` relative to `B`, a subsolution `c u ≤ L u` there, and strictly below `u x₀` in
`B`, and suppose `c = 0`, or `c ≥ 0` and `u x₀ ≥ 0`, or `u x₀ = 0`. If `u ≤ M` on the concentric
ball of radius `3 R / 4`, then with `ν = (x₀ - y) / R` the outer unit normal at `x₀`,

`κ (u x₀ - M) t ≤ u x₀ - u (x₀ - t ν)` for `0 < t < R / 4`.

So the inward difference quotients are bounded below by `κ` times the margin by which `u` stays
below `u x₀` on the smaller ball, and `κ` does not depend on `u`, on the coefficients beyond these
bounds, on the centre `y` or on the point `x₀`. -/
theorem exists_pos_forall_mul_sub_mul_le_sub_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv
    (hR : 0 < R) (hlam : 0 < lam) (Λ β γ : ℝ) :
    ∃ κ > 0, ∀ (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
      (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c u : EuclideanSpace ℝ ι → ℝ)
      (y x₀ : EuclideanSpace ℝ ι) (M : ℝ), x₀ ∈ sphere y R →
      (∀ x ∈ ball y R, ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ) →
      (∀ x ∈ ball y R, (a x).trace ≤ Λ) → (∀ x ∈ ball y R, ‖b x‖ ≤ β) →
      (∀ x ∈ ball y R, c x ≤ γ) → (∀ x ∈ ball y R, ContDiffAt ℝ 2 u x) →
      ContinuousWithinAt u (ball y R) x₀ →
      (∀ x ∈ ball y R, c x * u x ≤
        ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) + fderiv ℝ u x (b x)) →
      (∀ x ∈ ball y R, u x < u x₀) →
      ((∀ x ∈ ball y R, c x = 0) ∨ ((∀ x ∈ ball y R, 0 ≤ c x) ∧ 0 ≤ u x₀) ∨ u x₀ = 0) →
      (∀ x ∈ closedBall y (3 * R / 4), u x ≤ M) →
      ∀ t ∈ Ioo 0 (R / 4), κ * (u x₀ - M) * t ≤ u x₀ - u (x₀ - t • (R⁻¹ • (x₀ - y))) := by
  -- The barrier exponent `α` is chosen from the bounds alone, with `max γ 0` for the coefficient
  -- `c` made nonnegative in each of the three cases.
  set α := 1 + (2 * |Λ| + 2 * (R / 2) * |β| + |γ|) / (4 * lam * (R / 4) ^ 2) with hα
  have hα1 : 1 ≤ α := by
    have : 0 ≤ (2 * |Λ| + 2 * (R / 2) * |β| + |γ|) / (4 * lam * (R / 4) ^ 2) := by positivity
    linarith
  have hαbig : 2 * |Λ| + 2 * (R / 2) * |β| + |max γ 0| ≤ 4 * lam * (R / 4) ^ 2 * α := by
    have hpos : 0 < 4 * lam * (R / 4) ^ 2 := by positivity
    have hγ : |max γ 0| ≤ |γ| := by
      rw [abs_of_nonneg (le_max_right γ 0)]
      exact max_le (le_abs_self γ) (abs_nonneg γ)
    rw [hα, mul_add, mul_one, mul_div_cancel₀ _ hpos.ne']
    linarith
  refine ⟨α * (R / 2) * Real.exp (-α * (R / 2) ^ 2), by positivity,
    fun a b c u y x₀ M hx₀ ha htr hb hcγ hcd hcont hsub hlt hsign hM t ht ↦ ?_⟩
  -- The sphere of radius `R / 4` about the midpoint of `y` and `x₀` lies in the ball of radius
  -- `3 R / 4` about `y`.
  have hM' : ∀ x ∈ sphere (midpoint ℝ y x₀) (R / 4), u x ≤ M := fun x hx ↦ by
    refine hM x (mem_closedBall.mpr ?_)
    have hmid : dist (midpoint ℝ y x₀) y = R / 2 := by
      rw [dist_midpoint_left, Real.norm_two, dist_comm, mem_sphere.mp hx₀]
      ring
    linarith [dist_triangle x (midpoint ℝ y x₀) y, mem_sphere.mp hx]
  have hcγ' : ∀ x ∈ ball y R, c x ≤ max γ 0 := fun x hx ↦ (hcγ x hx).trans (le_max_left γ 0)
  rcases hsign with hc0 | ⟨hc, hnonneg⟩ | hzero
  · -- For `c = 0`, subtracting the constant `u x₀` changes neither `L u` nor the conclusion.
    have hD : fderiv ℝ (fun x ↦ u x - u x₀) = fderiv ℝ u := funext fun _ ↦ fderiv_sub_const _
    have h := mul_sub_mul_le_sub_of_mul_le_of_nonneg (u := fun x ↦ u x - u x₀) (M := M - u x₀)
      hR hx₀ hlam ha htr hb (fun x hx ↦ (hc0 x hx).ge) hcγ'
      (fun x hx ↦ (hcd x hx).sub contDiffAt_const) (hcont.sub continuousWithinAt_const)
      (fun x hx ↦ by
        rw [hD, hc0 x hx, zero_mul]
        simpa only [hc0 x hx, zero_mul] using hsub x hx)
      (fun x hx ↦ sub_lt_sub_right (hlt x hx) _) (sub_self _).ge
      (fun x hx ↦ sub_le_sub_right (hM' x hx) _) hα1 hαbig ht
    simpa only [sub_sub_sub_cancel_right] using h
  · exact mul_sub_mul_le_sub_of_mul_le_of_nonneg hR hx₀ hlam ha htr hb hc hcγ' hcd hcont hsub
      hlt hnonneg hM' hα1 hαbig ht
  · -- For `u x₀ = 0`, `u ≤ 0` on `B`, so replacing `c` by `max c 0` keeps `u` a subsolution.
    refine mul_sub_mul_le_sub_of_mul_le_of_nonneg (c := fun x ↦ max (c x) 0) hR hx₀ hlam ha htr
      hb (fun _ _ ↦ le_max_right _ _) (fun x hx ↦ max_le_max_right 0 (hcγ x hx)) hcd hcont
      (fun x hx ↦ ?_) hlt hzero.ge hM' hα1 hαbig ht
    have hu : u x ≤ 0 := hzero ▸ (hlt x hx).le
    exact (mul_le_mul_of_nonpos_right (le_max_left _ _) hu).trans (hsub x hx)

omit [DecidableEq ι] in
/-- A function that is `C²` in `ball y R` and stays below `u x₀` there stays below some `M < u x₀`
on the ball of radius `3 R / 4`, the margin in Hopf's lemma. -/
private theorem exists_lt_forall_le_closedBall (hR : 0 < R)
    (hcd : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x) (hlt : ∀ x ∈ ball y R, u x < u x₀) :
    ∃ M < u x₀, ∀ x ∈ closedBall y (3 * R / 4), u x ≤ M := by
  have hsub : closedBall y (3 * R / 4) ⊆ ball y R := closedBall_subset_ball (by linarith)
  obtain ⟨z, hz, hzmax⟩ := (isCompact_closedBall y (3 * R / 4)).exists_isMaxOn
    (nonempty_closedBall.mpr (by positivity))
    fun x hx ↦ (hcd x (hsub hx)).continuousAt.continuousWithinAt
  exact ⟨u z, hlt z (hsub hz), fun x hx ↦ hzmax hx⟩

/-- **Hopf's boundary-point lemma** for the elliptic operator in non-divergence form
`L u = ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu` with zeroth-order coefficient `c`. Let `B = ball y R` and let
`x₀` lie on its bounding sphere. On `B` let `a` be elliptic, `λ ‖ξ‖² ≤ ξᵀ a ξ` with `λ > 0`, with
trace at most `Λ`, let `‖b‖ ≤ β` and `c ≤ γ`. Let `u` be `C²` in `B`, continuous at `x₀` relative
to `B`, a subsolution `c u ≤ L u` there, and strictly below `u x₀` in `B`. If `c = 0`, or `c ≥ 0`
and `u x₀ ≥ 0`, or `u x₀ = 0`, then along the inward normal the difference quotient
`(u x₀ - u (x₀ - t ν)) / t`, with `ν = (x₀ - y) / R` the outer unit normal of `B` at `x₀`, is
bounded below by a positive constant for all small `t > 0`.

In Gilbarg–Trudinger's notation the subsolution condition `c u ≤ L u` reads `L' u ≥ 0` for
`L' = L - c`, so their sign condition `c ≤ 0` is `c ≥ 0` here. Nothing is assumed of `u` or of the
coefficients outside `B`, the coefficients need no regularity, not even measurability, and `a`
need not be symmetric. How the constant depends on the data is
`exists_pos_forall_mul_sub_mul_le_sub_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv`. -/
theorem exists_pos_mul_le_sub_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv (hR : 0 < R)
    (hx₀ : x₀ ∈ sphere y R) (hlam : 0 < lam)
    (ha : ∀ x ∈ ball y R, ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (htr : ∀ x ∈ ball y R, (a x).trace ≤ Λ) (hb : ∀ x ∈ ball y R, ‖b x‖ ≤ β)
    (hcγ : ∀ x ∈ ball y R, c x ≤ γ) (hcd : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x)
    (hcont : ContinuousWithinAt u (ball y R) x₀)
    (hsub : ∀ x ∈ ball y R, c x * u x ≤
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ u x (b x))
    (hlt : ∀ x ∈ ball y R, u x < u x₀)
    (hsign : (∀ x ∈ ball y R, c x = 0) ∨ ((∀ x ∈ ball y R, 0 ≤ c x) ∧ 0 ≤ u x₀) ∨ u x₀ = 0) :
    ∃ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo 0 δ, ε * t ≤ u x₀ - u (x₀ - t • (R⁻¹ • (x₀ - y))) := by
  obtain ⟨κ, hκ, h⟩ :=
    exists_pos_forall_mul_sub_mul_le_sub_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv (ι := ι) hR
      hlam Λ β γ
  obtain ⟨M, hMu, hM⟩ := exists_lt_forall_le_closedBall hR hcd hlt
  exact ⟨κ * (u x₀ - M), mul_pos hκ (sub_pos.mpr hMu), R / 4, by positivity,
    h a b c u y x₀ M hx₀ ha htr hb hcγ hcd hcont hsub hlt hsign hM⟩

/-- **Hopf's boundary-point lemma with explicit constants, derivative form.** With the constant
`κ > 0` of `exists_pos_forall_mul_sub_mul_le_sub_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv`,
which depends only on `λ`, `Λ`, `β`, `γ` and `R`: under the hypotheses there, if
`t ↦ u (x₀ + t ν)` has a left derivative `d` at `0`, with `ν = (x₀ - y) / R` the outer unit
normal, then `κ (u x₀ - M) ≤ d`. -/
theorem exists_pos_forall_mul_sub_le_of_hasDerivWithinAt_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv
    (hR : 0 < R) (hlam : 0 < lam) (Λ β γ : ℝ) :
    ∃ κ > 0, ∀ (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
      (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c u : EuclideanSpace ℝ ι → ℝ)
      (y x₀ : EuclideanSpace ℝ ι) (M d : ℝ), x₀ ∈ sphere y R →
      (∀ x ∈ ball y R, ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ) →
      (∀ x ∈ ball y R, (a x).trace ≤ Λ) → (∀ x ∈ ball y R, ‖b x‖ ≤ β) →
      (∀ x ∈ ball y R, c x ≤ γ) → (∀ x ∈ ball y R, ContDiffAt ℝ 2 u x) →
      ContinuousWithinAt u (ball y R) x₀ →
      (∀ x ∈ ball y R, c x * u x ≤
        ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) + fderiv ℝ u x (b x)) →
      (∀ x ∈ ball y R, u x < u x₀) →
      ((∀ x ∈ ball y R, c x = 0) ∨ ((∀ x ∈ ball y R, 0 ≤ c x) ∧ 0 ≤ u x₀) ∨ u x₀ = 0) →
      (∀ x ∈ closedBall y (3 * R / 4), u x ≤ M) →
      HasDerivWithinAt (fun t : ℝ ↦ u (x₀ + t • (R⁻¹ • (x₀ - y)))) d (Iic 0) 0 →
      κ * (u x₀ - M) ≤ d := by
  obtain ⟨κ, hκ, h⟩ :=
    exists_pos_forall_mul_sub_mul_le_sub_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv (ι := ι) hR
      hlam Λ β γ
  refine ⟨κ, hκ, fun a b c u y x₀ M d hx₀ ha htr hb hcγ hcd hcont hsub hlt hsign hM hd ↦ ?_⟩
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hd
  rw [Iic_sdiff_right] at hslope
  refine ge_of_tendsto hslope ?_
  -- For `-R / 4 < t < 0` the slope at `0` is the inward difference quotient at `-t`.
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr (by positivity : 0 < R / 4))] with t ht
  have h' := h a b c u y x₀ M hx₀ ha htr hb hcγ hcd hcont hsub hlt hsign hM (-t)
    ⟨neg_pos.mpr ht.2, by linarith [ht.1]⟩
  rw [neg_smul, sub_neg_eq_add] at h'
  rw [slope_def_field, zero_smul, add_zero, sub_zero, le_div_iff_of_neg ht.2]
  linarith

/-- **Hopf's boundary-point lemma, derivative form.** Under the hypotheses of
`exists_pos_mul_le_sub_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv`, if the derivative of `u`
from inside `B` along the outer normal `ν = (x₀ - y) / R` exists at `x₀`, that is,
`t ↦ u (x₀ + t ν)` has a left derivative `d` at `0`, then `d > 0`. -/
theorem pos_of_hasDerivWithinAt_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv (hR : 0 < R)
    (hx₀ : x₀ ∈ sphere y R) (hlam : 0 < lam)
    (ha : ∀ x ∈ ball y R, ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (htr : ∀ x ∈ ball y R, (a x).trace ≤ Λ) (hb : ∀ x ∈ ball y R, ‖b x‖ ≤ β)
    (hcγ : ∀ x ∈ ball y R, c x ≤ γ) (hcd : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x)
    (hcont : ContinuousWithinAt u (ball y R) x₀)
    (hsub : ∀ x ∈ ball y R, c x * u x ≤
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ u x (b x))
    (hlt : ∀ x ∈ ball y R, u x < u x₀)
    (hsign : (∀ x ∈ ball y R, c x = 0) ∨ ((∀ x ∈ ball y R, 0 ≤ c x) ∧ 0 ≤ u x₀) ∨ u x₀ = 0)
    {d : ℝ} (hd : HasDerivWithinAt (fun t : ℝ ↦ u (x₀ + t • (R⁻¹ • (x₀ - y)))) d (Iic 0) 0) :
    0 < d := by
  obtain ⟨κ, hκ, h⟩ :=
    exists_pos_forall_mul_sub_le_of_hasDerivWithinAt_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv
      (ι := ι) hR hlam Λ β γ
  obtain ⟨M, hMu, hM⟩ := exists_lt_forall_le_closedBall hR hcd hlt
  exact (mul_pos hκ (sub_pos.mpr hMu)).trans_le
    (h a b c u y x₀ M d hx₀ ha htr hb hcγ hcd hcont hsub hlt hsign hM hd)

/-- **Hopf's boundary-point lemma, full derivative form.** For a subsolution satisfying
`pos_of_hasDerivWithinAt_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv` and differentiable at the
contact point, the derivative applied to the outward radius `x₀ - y` is positive. -/
theorem fderiv_pos_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv (hR : 0 < R)
    (hx₀ : x₀ ∈ sphere y R) (hlam : 0 < lam)
    (ha : ∀ x ∈ ball y R, ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (htr : ∀ x ∈ ball y R, (a x).trace ≤ Λ) (hb : ∀ x ∈ ball y R, ‖b x‖ ≤ β)
    (hcγ : ∀ x ∈ ball y R, c x ≤ γ)
    (hcd : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x) (hderiv : DifferentiableAt ℝ u x₀)
    (hsub : ∀ x ∈ ball y R, c x * u x ≤
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ u x (b x))
    (hlt : ∀ x ∈ ball y R, u x < u x₀)
    (hsign : (∀ x ∈ ball y R, c x = 0) ∨ ((∀ x ∈ ball y R, 0 ≤ c x) ∧ 0 ≤ u x₀) ∨ u x₀ = 0) :
    0 < fderiv ℝ u x₀ (x₀ - y) := by
  set ν := R⁻¹ • (x₀ - y)
  have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • ν) ν 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add x₀
  have hd : HasDerivAt (fun t : ℝ ↦ u (x₀ + t • ν)) (fderiv ℝ u x₀ ν) 0 :=
    hderiv.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hpos := pos_of_hasDerivWithinAt_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv hR hx₀ hlam ha
    htr hb hcγ hcd hderiv.continuousAt.continuousWithinAt hsub hlt hsign
    hd.hasDerivWithinAt
  rw [map_smul, smul_eq_mul] at hpos
  exact pos_of_mul_pos_right hpos (inv_nonneg.mpr hR.le)

/-- A subsolution as in Hopf's lemma with `c ≥ 0` and `u x₀ ≥ 0` that is differentiable at `x₀`
has no local maximum there: its derivative along the outer normal is positive. -/
private theorem not_isLocalMax_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv (hR : 0 < R)
    (hx₀ : x₀ ∈ sphere y R) (hlam : 0 < lam)
    (ha : ∀ x ∈ ball y R, ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (htr : ∀ x ∈ ball y R, (a x).trace ≤ Λ) (hb : ∀ x ∈ ball y R, ‖b x‖ ≤ β)
    (hc : ∀ x ∈ ball y R, 0 ≤ c x) (hcγ : ∀ x ∈ ball y R, c x ≤ γ)
    (hcd : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x) (hderiv : DifferentiableAt ℝ u x₀)
    (hsub : ∀ x ∈ ball y R, c x * u x ≤
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ u x (b x))
    (hlt : ∀ x ∈ ball y R, u x < u x₀) (hnonneg : 0 ≤ u x₀) :
    ¬IsLocalMax u x₀ := by
  intro hmax
  have hpos := fderiv_pos_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv hR hx₀ hlam ha
    htr hb hcγ hcd hderiv hsub hlt (Or.inr (Or.inl ⟨hc, hnonneg⟩))
  simp only [hmax.fderiv_eq_zero, _root_.zero_apply, lt_self_iff_false] at hpos

/-- **Local strong maximum principle** for `L u = ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu` with zeroth-order
coefficient `c`. Let `u` be `C²` at a local maximum point `x` with `0 ≤ u x`, and near `x` let `a`
be elliptic with constant `λ > 0` and trace at most `Λ`, let `‖b‖ ≤ β` and `0 ≤ c ≤ γ`, and let
`u` be a subsolution `c u ≤ L u`. Then `u` is constant on a neighbourhood of `x`. -/
theorem eventually_eq_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_of_isLocalMax
    {x : EuclideanSpace ℝ ι} (hcd : ContDiffAt ℝ 2 u x) (hlam : 0 < lam)
    (ha : ∀ᶠ z in 𝓝 x, ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a z).toQuadraticForm' ξ)
    (htr : ∀ᶠ z in 𝓝 x, (a z).trace ≤ Λ) (hb : ∀ᶠ z in 𝓝 x, ‖b z‖ ≤ β)
    (hc : ∀ᶠ z in 𝓝 x, 0 ≤ c z) (hcγ : ∀ᶠ z in 𝓝 x, c z ≤ γ)
    (hsub : ∀ᶠ z in 𝓝 x, c z * u z ≤
      ∑ i, ∑ j, a z i j * fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ u z (b z))
    (hnonneg : 0 ≤ u x) (hmax : IsLocalMax u x) :
    ∀ᶠ z in 𝓝 x, u z = u x := by
  -- A ball inside the neighbourhood where the hypotheses hold, touching the level set
  -- `{u = u x}` from inside at a local maximum `x₀`, would contradict Hopf's lemma at `x₀`.
  refine eventually_eq_of_isLocalMax_of_forall_not_lt_ball
    ((hcd.eventually (by simp)).and (ha.and (htr.and (hb.and (hc.and (hcγ.and hsub))))))
    ((hcd.eventually (by simp)).mono fun z hz ↦ hz.continuousAt) hmax
    fun y e R hR he hball hx₀max hx₀ hlt ↦ ?_
  choose hcdB haB htrB hbB hcB hcγB hsubB using
    fun z (hz : z ∈ ball y R) ↦ hball (ball_subset_closedBall hz)
  have hx₀mem : y + R • e ∈ sphere y R := by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
      Real.norm_of_nonneg hR.le]
  exact not_isLocalMax_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv hR hx₀mem hlam haB htrB hbB
    hcB hcγB hcdB ((hball (sphere_subset_closedBall hx₀mem)).1.differentiableAt (by simp))
    hsubB hlt (hx₀ ▸ hnonneg) hx₀max

/-- **Strong maximum principle** for `L u = ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu` with zeroth-order coefficient
`c ≥ 0`. Let `U` be a preconnected open set on which `a` is locally uniformly elliptic with
locally bounded trace, and `b` and `c` are locally bounded. A function that is `C²` on `U`, is a
subsolution `c u ≤ L u` there, and attains a nonnegative maximum over `U` at a point `p ∈ U`, is
constant on `U`. -/
theorem eqOn_const_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_of_isMaxOn
    {U : Set (EuclideanSpace ℝ ι)} {p : EuclideanSpace ℝ ι} (hU : IsOpen U) (hp : p ∈ U)
    (hUconn : IsPreconnected U) (hcd : ∀ x ∈ U, ContDiffAt ℝ 2 u x)
    (ha : ∀ x ∈ U, ∃ lam > 0, ∀ᶠ z in 𝓝 x,
      ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a z).toQuadraticForm' ξ)
    (htr : ∀ x ∈ U, (𝓝 x).IsBoundedUnder (· ≤ ·) fun z ↦ (a z).trace)
    (hb : ∀ x ∈ U, (𝓝 x).IsBoundedUnder (· ≤ ·) fun z ↦ ‖b z‖) (hc : ∀ x ∈ U, 0 ≤ c x)
    (hcbdd : ∀ x ∈ U, (𝓝 x).IsBoundedUnder (· ≤ ·) c)
    (hsub : ∀ x ∈ U, c x * u x ≤
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ u x (b x))
    (hnonneg : 0 ≤ u p) (hmax : IsMaxOn u U p) :
    EqOn u (const _ (u p)) U := by
  -- By preconnectedness it suffices that `u` is identically `u p` near every point of `U` at which
  -- it takes the value `u p`: this is the local principle.
  refine hUconn.eqOn_const_of_eventually_eq hp (fun x hx ↦ (hcd x hx).continuousAt)
    fun x hx hxp ↦ ?_
  have hxmax : IsMaxOn u U x := fun z hz ↦ hxp ▸ hmax hz
  obtain ⟨lam, hlam, hlamx⟩ := ha x hx
  obtain ⟨Λ, hΛ⟩ := htr x hx
  obtain ⟨β, hβ⟩ := hb x hx
  obtain ⟨γ, hγ⟩ := hcbdd x hx
  have hxnonneg : 0 ≤ u x := hxp ▸ hnonneg
  have h := eventually_eq_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_of_isLocalMax
    (a := a) (b := b) (c := c) (Λ := Λ) (β := β) (γ := γ)
    (hcd x hx) hlam hlamx (eventually_map.mp hΛ) (eventually_map.mp hβ)
    (eventually_of_mem (hU.mem_nhds hx) hc) (eventually_map.mp hγ)
    (eventually_of_mem (hU.mem_nhds hx) hsub) hxnonneg (hxmax.isLocalMax (hU.mem_nhds hx))
  rwa [hxp] at h

/-- **Strong comparison principle** for `L u = ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu - c u`. Let `U` be a
preconnected open set on which `a` is locally uniformly elliptic with locally bounded trace, `b`
is locally bounded and `c` is locally bounded above, and let `u` and `v` be `C²` on `U` with
`L v ≤ L u` there. If `u ≤ v` on `U` and they agree at a point of `U`, then they agree on all of
`U`. No sign condition on `c`, `u` or `v` is needed: since `u - v ≤ 0`, the difference is a
subsolution for the coefficient `max c 0`. -/
theorem eqOn_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_of_eq
    {U : Set (EuclideanSpace ℝ ι)} {p : EuclideanSpace ℝ ι} {v : EuclideanSpace ℝ ι → ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hUconn : IsPreconnected U)
    (hucd : ∀ x ∈ U, ContDiffAt ℝ 2 u x) (hvcd : ∀ x ∈ U, ContDiffAt ℝ 2 v x)
    (ha : ∀ x ∈ U, ∃ lam > 0, ∀ᶠ z in 𝓝 x,
      ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a z).toQuadraticForm' ξ)
    (htr : ∀ x ∈ U, (𝓝 x).IsBoundedUnder (· ≤ ·) fun z ↦ (a z).trace)
    (hb : ∀ x ∈ U, (𝓝 x).IsBoundedUnder (· ≤ ·) fun z ↦ ‖b z‖)
    (hcbdd : ∀ x ∈ U, (𝓝 x).IsBoundedUnder (· ≤ ·) c)
    (hL : ∀ x ∈ U,
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ v x (b x) - c x * v x ≤
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ u x (b x) - c x * u x)
    (hle : ∀ x ∈ U, u x ≤ v x) (heq : u p = v p) :
    EqOn u v U := by
  have huv : u - v = u + (-1 : ℝ) • v := by rw [neg_one_smul, sub_eq_add_neg]
  -- Since `u - v ≤ 0`, replacing `c` by `max c 0` keeps `u - v` a subsolution.
  have h := eqOn_const_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_of_isMaxOn (u := u - v)
    (c := fun x ↦ max (c x) 0) hU hp hUconn (fun x hx ↦ (hucd x hx).sub (hvcd x hx)) ha htr hb
    (fun _ _ ↦ le_max_right _ _)
    (fun x hx ↦ by
      obtain ⟨γ, hγ⟩ := hcbdd x hx
      exact isBoundedUnder_of_eventually_le
        ((eventually_map.mp hγ).mono fun _ hz ↦ max_le_max_right 0 hz))
    (fun x hx ↦ by
      rw [huv, sum_mul_fderiv_fderiv_add_fderiv_add_smul (hucd x hx) (hvcd x hx), ← huv,
        Pi.sub_apply]
      have := mul_le_mul_of_nonpos_right (le_max_left (c x) 0) (sub_nonpos.mpr (hle x hx))
      linarith [hL x hx])
    (by simp [heq])
    (fun x hx ↦ by
      simp only [Pi.sub_apply, heq, sub_self, sub_nonpos]
      exact hle x hx)
  intro x hx
  have hx' := h hx
  simp only [Pi.sub_apply, const_apply, heq, sub_self, sub_eq_zero] at hx'
  exact hx'

/-- **Strong maximum principle without zeroth-order term** (Gilbarg–Trudinger, Theorem 3.5). Let
`U` be a preconnected open set on which `a` is locally uniformly elliptic with locally bounded
trace and `b` is locally bounded. A function that is `C²` on `U` with
`0 ≤ ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu` there and attains its maximum over `U` at a point `p ∈ U` is constant
on `U`. -/
theorem eqOn_const_of_sum_mul_fderiv_fderiv_add_fderiv_nonneg_of_isMaxOn
    {U : Set (EuclideanSpace ℝ ι)} {p : EuclideanSpace ℝ ι} (hU : IsOpen U) (hp : p ∈ U)
    (hUconn : IsPreconnected U) (hcd : ∀ x ∈ U, ContDiffAt ℝ 2 u x)
    (ha : ∀ x ∈ U, ∃ lam > 0, ∀ᶠ z in 𝓝 x,
      ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a z).toQuadraticForm' ξ)
    (htr : ∀ x ∈ U, (𝓝 x).IsBoundedUnder (· ≤ ·) fun z ↦ (a z).trace)
    (hb : ∀ x ∈ U, (𝓝 x).IsBoundedUnder (· ≤ ·) fun z ↦ ‖b z‖)
    (hL : ∀ x ∈ U, 0 ≤ ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ u x (b x))
    (hmax : IsMaxOn u U p) :
    EqOn u (const _ (u p)) U :=
  eqOn_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_of_eq (c := 0) hU hp hUconn hcd
    (fun _ _ ↦ contDiffAt_const) ha htr hb (fun _ _ ↦ isBoundedUnder_const)
    (fun x hx ↦ by simpa using hL x hx) (fun _ hx ↦ hmax hx) rfl

end PDE

end TauCeti
