/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.AmplitudeForm
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Algebra.Order.BigOperators.GroupWithZero.Multiset
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Complex.Polynomial.ProdSub
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import TauCeti.Analysis.Normed.Ring.Multiset
import TauCeti.Analysis.PDE.Regularity.PlanarGradientEstimate
import TauCeti.Analysis.PDE.Vortex.ModulusBound
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Combinatorics.Pigeonhole.Scales

/-!
# Uniform derivative bounds for plane vortices

Let `x` be a smooth plane vortex with the degree-`m` end framing, and write `α` for its section, so
that `|α|² = 4 (p² + q²)` in the coordinates `x = (b₁, b₂, p, q)`. This file proves that the
gauge-invariant first-order quantities of `x`, the gradient of `|α|²`, the covariant derivative
`d_a α` and the energy density, and the derivatives of every order of `|α|²`, are bounded on the
whole plane by constants depending only on `m` (and the order),
uniformly over all vortices of degree `m`, that is over the whole noncompact space of divisors of
degree `m`, collisions and clusters of zeros included. The derivatives of `x` itself are not bounded
uniformly, since a framed gauge transformation changes the connection coefficients `b₁, b₂` and
the phase of the section; those of the section are, in the gauge of the amplitude form. The bounds
are:

* `|∇ |α|²| ≤ K |α|`, so in particular `|∇ |α|²| ≤ K`
  (`TauCeti.Vortex.exists_norm_fderiv_normSq_le_mul_norm_sectionValue`,
  `TauCeti.Vortex.exists_norm_fderiv_normSq_le`);
* `|d_a α (v)| ≤ K |v|` (`TauCeti.Vortex.exists_norm_covariantDerivative_le`);
* the energy density `|F_a|² + |d_a α|² + (1 - |α|²)²` is at most `K`
  (`TauCeti.Vortex.exists_energyDensity_le`);
* for every order `n`, `‖Dⁿ |α|²‖ ≤ K` (`TauCeti.Vortex.exists_norm_iteratedFDeriv_normSq_le`);
* after a smooth framed gauge transformation, for every order `n`, `‖Dⁿ α‖ ≤ K`
  (`TauCeti.Vortex.exists_framedGaugeGroup_norm_iteratedFDeriv_sectionValue_le`).

Away from the zeros these bounds also follow from the exponential decay of
`TauCeti.Analysis.PDE.Vortex.UniformDerivativeDecay`, which holds at a fixed distance from the
zeros; the point here is the region near the zeros, where `log |α|²` is singular and two zeros may
be arbitrarily close.

**The argument.** By `TauCeti.Vortex.exists_framedGaugeGroup_smul_amplitudeField_eq`, up to a framed
gauge `α = exp u · f` with `f(w) = ∏_{a ∈ D} (w - a)` and `Δ u = (exp (2 u) |f|² - 1) / 8`, so that
`|α|² = exp (2 u) |f|² ≤ 1` and `|Δ u| ≤ 1 / 8`. Fix a point `z₀`. Of the `m + 1` disjoint annuli
`4ᵏ ≤ |w - z₀| < 4ᵏ⁺¹`, `k ≤ m`, one contains no zero; let `R = 4ᵏ` be its inner radius. Split the
zeros into those `N` with `|a - z₀| < R` and those `F` with `|a - z₀| ≥ 4 R`, and absorb the far
factor into the amplitude: on the disc of radius `4 R` about `z₀`,

`U = u + log |∏_{a ∈ F} (w - a)|`

is smooth, has the Laplacian of `u`, and `|α|² = exp (2 U) |f_N|²` with
`f_N(w) = ∏_{a ∈ N} (w - a)`.
On the circle of radius `3 R` the near zeros are at distance between `2 R` and `4 R`, and the far
ones at distance at least `R`. There `exp (2 U) ≤ |α|² ≤ 1` since `|f_N| ≥ 1`, and the lower
bound of `TauCeti.Vortex.prod_div_le_exp_two_mul_mul_norm_prod_sq` gives
`exp (2 U) ≥ (16 R² + 16 m + 1)⁻ᵐ`. The maximum principle carries these bounds into the disc, for
the subharmonic `U + |w - z₀|² / 32` and the superharmonic `U`, and the interior gradient estimate
for Poisson's equation (`TauCeti.norm_fderiv_le_of_abs_le_of_abs_laplacian_le`) bounds `∇U (z₀)`.
With Cauchy's estimate for `f_N'`, the product rule for `exp (2 U) |f_N|²` gives
`|∇ |α|²| (z₀) ≤ K(m, R) |α(z₀)|`. Since `R` takes only the values `4ᵏ`, `k ≤ m`, the constant
depends only on `m`. Since `4 |α|² |d_a α (1)|² ≤ 2 |∇ |α|²|²`
(`TauCeti.Vortex.mul_sq_norm_covariantDerivative_one_le`), `|d_a α|` is bounded where `α ≠ 0`, and
at the finitely many zeros by continuity.

**Higher orders.** On the disc of radius `4 R` the absorbed amplitude solves
`Δ U = (exp (2 U) |f_N|² - 1) / 8`, and `|U|` is bounded on the closed disc of radius `3 R`. Every
derivative of `|f_N|²` is bounded there in terms of `m` and `R` alone, since the near zeros lie
within `R` of `z₀` (`TauCeti.exists_norm_iteratedFDeriv_sq_norm_prod_sub_le`). If the derivatives
of `U` of order at most `n` are bounded on a closed disc about `z₀`, the Leibniz and Faà di Bruno
bounds bound the derivative of order `n` of the right side of the equation there, and the
interior estimate for Poisson's equation
(`TauCeti.norm_iteratedFDeriv_succ_le_of_norm_iteratedFDeriv_laplacian_le`) bounds the derivative
of order `n + 1` of `U` on a smaller disc. The radii `2 R + R / 2 ⁿ` stay above `2 R`, so by
induction every derivative of `U` at `z₀` is bounded by a constant depending only on `m`, `R` and
the order, and then so is every derivative of `|α|² = exp (2 U) |f_N|²` at `z₀`. These are the
bounds on the derivatives of `|α|²` that the comparison of a split vortex with its clusters takes
as hypotheses (`TauCeti.Vortex.exists_forall_le_norm_iteratedFDeriv_log_norm_sq_le_mul_exp`).

**The section.** In the gauge of the amplitude form the section is `exp u · f` itself. With
`c₀ = ∏_{a ∈ F} (z₀ - a)` it reads `(c₀ / |c₀|) exp V · G` near `z₀`, where `V = u + log |c₀|` and
`G = f / c₀`. The polynomial `G` is at most `(5 R) ^ m` on the disc of radius `4 R`, so Cauchy's
estimates bound its derivatives on the disc of radius `3 R`. There `V` differs from the absorbed
amplitude `U` by `log |c₀| - log |∏_{a ∈ F} (w - a)|`, which is at most `m log 4` since each far
factor changes by at most the factor `4` between `z₀` and `w`. So `V` is bounded, and it solves
`Δ V = (exp (2 V) |G|² - 1) / 8`, an equation of the same form as the one for `U`. The same
bootstrap bounds the derivatives of `V` at `z₀`, and the Faà di Bruno and Leibniz bounds then
bound those of `exp V · G`. One gauge serves every order, and the constants depend only on `m` and
the order. These are the bounds on the derivatives of the cluster sections that the comparison of a
split vortex with its clusters takes as hypotheses
(`TauCeti.Vortex.exists_norm_iteratedFDeriv_gaugeTransform_sub_mulField_le_mul_exp`).

## Main results

All in the namespace `TauCeti.Vortex`, for a degree `m`, with a constant `K` depending only on `m`,
for every smooth plane vortex `x` with the degree-`m` end framing and every point `z`:

* `exists_norm_fderiv_normSq_le_mul_norm_sectionValue`: `|∇ |α|²| (z) ≤ K |α(z)|`.
* `exists_norm_fderiv_normSq_le`: `|∇ |α|²| (z) ≤ K`.
* `exists_norm_covariantDerivative_le`: `|d_a α (v)| ≤ K |v|` at `z`.
* `exists_energyDensity_le`: the energy density at `z` is at most `K`.
* `exists_norm_iteratedFDeriv_normSq_le`: for every order `n`, `‖Dⁿ |α|²‖ (z) ≤ K`, with `K`
  depending only on `m` and `n`.
* `exists_framedGaugeGroup_norm_iteratedFDeriv_sectionValue_le`: a smooth framed gauge
  transformation, the same for every order, after which `‖Dⁿ α‖ (z) ≤ K n` for every order `n`,
  with `K n` depending only on `m` and `n`.

The disc bound behind them is public as well: `abs_add_log_norm_prod_sub_le` bounds the absorbed
amplitude `U` on the disc of radius `3 R` by a constant depending only on `card D` and `R`.

## References

* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, *Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations*,
  Comm. Math. Phys. 72 (1980), 277–292.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 3.1 and Section 3.4.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex Filter Metric Topology InnerProductSpace Laplacian
open scoped ContDiff

/-! ### Absorbing the far zeros into the amplitude -/

/-- **The lower bound on the boundary circle.** Let `u` solve the regularized scalar equation for
the divisor `N + F`, of degree `m`, and let `M ≥ 1`. At a point `w` where `∏_{a ∈ N} (w - a) ≠ 0`,
the points of `N` are at distance at most `√M` and those of `F` at distance at least one, the
absorbed amplitude is at least `-(m / 2) log (M + 16 m + 1)`. -/
private theorem neg_le_add_log_norm_prod_sub {N F : Multiset ℂ} {u : ℂ → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hΔ : ∀ z, Δ u z =
      (Real.exp (2 * u z) * ‖((N + F).map fun a ↦ z - a).prod‖ ^ 2 - 1) / 8)
    (hbc : Tendsto (fun z ↦ u z + Multiset.card (N + F) * Real.log ‖z‖) (cocompact ℂ) (𝓝 0))
    {w : ℂ} {M : ℝ} (hM : 1 ≤ M) (hN₀ : (N.map fun a ↦ w - a).prod ≠ 0)
    (hN : ∀ a ∈ N, ‖w - a‖ ^ 2 ≤ M) (hF : ∀ a ∈ F, 1 ≤ ‖w - a‖) :
    -(Multiset.card (N + F) / 2 * Real.log (M + (16 * Multiset.card (N + F) + 1))) ≤
      u w + Real.log ‖(F.map fun a ↦ w - a).prod‖ := by
  set m := Multiset.card (N + F)
  set v := u w + Real.log ‖(F.map fun a ↦ w - a).prod‖
  set A := M + (16 * m + 1)
  have hF₀ : (F.map fun a ↦ w - a).prod ≠ 0 :=
    norm_ne_zero_iff.1 (zero_lt_one.trans_le (one_le_norm_prod_sub hF)).ne'
  have hNpos : 0 < ‖(N.map fun a ↦ w - a).prod‖ ^ 2 := by positivity
  -- `|f_N|² ≤ A ^ m ∏ |w - a|² / (|w - a|² + C) ≤ A ^ m exp (2 v) |f_N|²`.
  have h1 := sq_norm_prod_sub_le_pow_mul_prod (C := 16 * m + 1) (by positivity) hM hN hF
  have h2 := prod_div_le_exp_two_mul_mul_norm_prod_sq hu hΔ hbc
    (C := 16 * m + 1) (by linarith) w
  rw [← exp_two_mul_add_log_norm_prod_sub_mul_sq hF₀] at h2
  have h3 : 1 * ‖(N.map fun a ↦ w - a).prod‖ ^ 2 ≤
      (A ^ m * Real.exp (2 * v)) * ‖(N.map fun a ↦ w - a).prod‖ ^ 2 := by
    rw [one_mul, mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h4 := le_of_mul_le_mul_right h3 hNpos
  have h5 : Real.exp (-(2 * v)) ≤ A ^ m :=
    calc Real.exp (-(2 * v)) = Real.exp (-(2 * v)) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-(2 * v)) * (A ^ m * Real.exp (2 * v)) :=
          mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      _ = A ^ m := by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h6 := (Real.le_log_iff_exp_le (by positivity)).2 h5
  rw [Real.log_pow] at h6
  linarith

/-- The bound of `abs_add_log_norm_prod_sub_le` on the absorbed amplitude, for a divisor of degree
`m` and the radius `R`. -/
private def amplitudeBound (m : ℕ) (R : ℝ) : ℝ :=
  m / 2 * Real.log (16 * R ^ 2 + (16 * m + 1)) + 9 * R ^ 2 / 32

private theorem amplitudeBound_nonneg (m : ℕ) {R : ℝ} (hR : 1 ≤ R) : 0 ≤ amplitudeBound m R :=
  add_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith))) (by positivity)

/-- The absorbed amplitude `u + log |∏_{a ∈ F} (w - a)|` has the Laplacian of `u` off the points of
`F`, which is `(exp (2 u) |f|² - 1) / 8` when `u` solves the regularized scalar equation for
`N + F`. -/
private theorem laplacian_add_log_norm_prod_sub_eq {N F : Multiset ℂ} {u : ℂ → ℝ}
    (hu : ContDiff ℝ ∞ u)
    (hΔ : ∀ z, Δ u z =
      (Real.exp (2 * u z) * ‖((N + F).map fun a ↦ z - a).prod‖ ^ 2 - 1) / 8) {w : ℂ}
    (hw : (F.map fun a ↦ w - a).prod ≠ 0) :
    Δ (u + fun w : ℂ ↦ Real.log ‖(F.map fun a ↦ w - a).prod‖) w =
      (Real.exp (2 * u w) * ‖((N + F).map fun a ↦ w - a).prod‖ ^ 2 - 1) / 8 := by
  rw [(hu.contDiffAt.of_le (by simp)).laplacian_add ((contDiffAt_log_norm_prod_sub hw).of_le
    (by simp)), (harmonicAt_log_norm_prod_sub hw).2.self_of_nhds, Pi.zero_apply, add_zero, hΔ]

/-- The absorbed amplitude `u + log |∏_{a ∈ F} (w - a)|` has the Laplacian of `u` off the points of
`F`, which lies in `[-1 / 8, 0]` when `u` solves the regularized scalar equation for `N + F` with
`exp (2 u) |f|² ≤ 1`. -/
private theorem laplacian_add_log_norm_prod_sub_mem_Icc {N F : Multiset ℂ} {u : ℂ → ℝ}
    (hu : ContDiff ℝ ∞ u)
    (hΔ : ∀ z, Δ u z =
      (Real.exp (2 * u z) * ‖((N + F).map fun a ↦ z - a).prod‖ ^ 2 - 1) / 8)
    (hle : ∀ z, Real.exp (2 * u z) * ‖((N + F).map fun a ↦ z - a).prod‖ ^ 2 ≤ 1) {w : ℂ}
    (hw : (F.map fun a ↦ w - a).prod ≠ 0) :
    -(1 / 8) ≤ Δ (u + fun w : ℂ ↦ Real.log ‖(F.map fun a ↦ w - a).prod‖) w ∧
      Δ (u + fun w : ℂ ↦ Real.log ‖(F.map fun a ↦ w - a).prod‖) w ≤ 0 := by
  rw [laplacian_add_log_norm_prod_sub_eq hu hΔ hw]
  constructor <;> nlinarith [hle w, Real.exp_pos (2 * u w),
    sq_nonneg ‖((N + F).map fun a ↦ w - a).prod‖]

/-- On the circle of radius `3 R` about `z₀`, the points within `R` of `z₀` are at distance between
`1` and `4 R`, and the points at distance at least `4 R` from `z₀` are at distance at least one. -/
private theorem dist_bounds_of_mem_sphere {N F : Multiset ℂ} {z₀ w : ℂ} {R : ℝ} (hR : 1 ≤ R)
    (hN : ∀ a ∈ N, ‖z₀ - a‖ < R) (hF : ∀ a ∈ F, 4 * R ≤ ‖z₀ - a‖) (hw : w ∈ sphere z₀ (3 * R)) :
    (∀ a ∈ N, 1 ≤ ‖w - a‖ ∧ ‖w - a‖ ^ 2 ≤ 16 * R ^ 2) ∧ ∀ a ∈ F, 1 ≤ ‖w - a‖ := by
  have hw' := mem_sphere_iff_norm.1 hw
  refine ⟨fun a ha ↦ ⟨?_, ?_⟩, fun a ha ↦ ?_⟩
  · have := norm_sub_le_norm_sub_add_norm_sub w a z₀
    rw [norm_sub_rev a z₀] at this
    linarith [hN a ha]
  · have := norm_sub_le_norm_sub_add_norm_sub w z₀ a
    nlinarith [hN a ha, norm_nonneg (w - a)]
  · have := norm_sub_le_norm_sub_add_norm_sub z₀ w a
    rw [norm_sub_rev z₀ w] at this
    linarith [hF a ha]

/-- **Two-sided bound for the absorbed amplitude.** Let `u` solve the regularized scalar equation
for the divisor `N + F`, of degree `m`, with `exp (2 u) |f|² ≤ 1`. Let `R ≥ 1`, let the points of
`N` be within `R` of `z₀` and those of `F` at distance at least `4 R`. Then on the closed disc of
radius `3 R` about `z₀` the absorbed amplitude `U = u + log |∏_{a ∈ F} (w - a)|` satisfies
`|U| ≤ (m / 2) log (16 R² + 16 m + 1) + 9 R² / 32`. -/
theorem abs_add_log_norm_prod_sub_le {N F : Multiset ℂ} {u : ℂ → ℝ}
    (hu : ContDiff ℝ ∞ u)
    (hΔ : ∀ z, Δ u z =
      (Real.exp (2 * u z) * ‖((N + F).map fun a ↦ z - a).prod‖ ^ 2 - 1) / 8)
    (hbc : Tendsto (fun z ↦ u z + Multiset.card (N + F) * Real.log ‖z‖) (cocompact ℂ) (𝓝 0))
    (hle : ∀ z, Real.exp (2 * u z) * ‖((N + F).map fun a ↦ z - a).prod‖ ^ 2 ≤ 1)
    {z₀ : ℂ} {R : ℝ} (hR : 1 ≤ R) (hN : ∀ a ∈ N, ‖z₀ - a‖ < R)
    (hF : ∀ a ∈ F, 4 * R ≤ ‖z₀ - a‖) {w : ℂ} (hw : w ∈ closedBall z₀ (3 * R)) :
    |u w + Real.log ‖(F.map fun a ↦ w - a).prod‖| ≤
      Multiset.card (N + F) / 2 * Real.log (16 * R ^ 2 + (16 * Multiset.card (N + F) + 1)) +
        9 * R ^ 2 / 32 := by
  set U : ℂ → ℝ := u + fun w ↦ Real.log ‖(F.map fun a ↦ w - a).prod‖ with hU_def
  have hF₀ (w : ℂ) (hw : w ∈ closedBall z₀ (3 * R)) :=
    prod_sub_ne_zero_of_mem_ball hF (closedBall_subset_ball (by linarith) hw)
  have hcd (w : ℂ) (hw : w ∈ closedBall z₀ (3 * R)) : ContDiffAt ℝ 2 U w :=
    hu.contDiffAt.of_le (by simp) |>.add <|
      (contDiffAt_log_norm_prod_sub (hF₀ w hw)).of_le (by simp)
  have hΔU (w : ℂ) (hw : w ∈ ball z₀ (3 * R)) :=
    laplacian_add_log_norm_prod_sub_mem_Icc hu hΔ hle (hF₀ w (ball_subset_closedBall hw))
  have hsph (w : ℂ) (hw : w ∈ sphere z₀ (3 * R)) := dist_bounds_of_mem_sphere hR hN hF hw
  have hR₀ : 0 < 3 * R := by linarith
  -- The upper bound: `U ≤ 0` on the circle, since `exp (2 U) ≤ exp (2 U) |f_N|² ≤ 1`.
  have h1 := le_add_mul_sq_sub_div_of_neg_le_laplacian
    (fun w hw ↦ (hcd w hw).continuousAt.continuousWithinAt)
    (fun w hw ↦ hcd w (ball_subset_closedBall hw)) (fun w hw ↦ (hΔU w hw).1) (M := 0)
    (fun w hw ↦ by
      have h1 := one_le_norm_prod_sub fun a ha ↦ ((hsph w hw).1 a ha).1
      have h2 := hle w
      rw [← exp_two_mul_add_log_norm_prod_sub_mul_sq (hF₀ w (sphere_subset_closedBall hw))] at h2
      have h3 : Real.exp (2 * U w) ≤ 1 := by
        simp only [hU_def, Pi.add_apply]
        nlinarith [Real.exp_pos (2 * (u w + Real.log ‖(F.map fun a ↦ w - a).prod‖)),
          one_le_pow₀ (n := 2) h1]
      linarith [Real.exp_le_one_iff.1 h3]) hw
  -- The lower bound, from `TauCeti.Vortex.prod_div_le_exp_two_mul_mul_norm_prod_sq`.
  have hlow := ge_of_laplacian_nonpos_ge_frontier (isCompact_closedBall z₀ (3 * R))
    (fun w hw ↦ (hcd w hw).continuousAt.continuousWithinAt) (fun w hw ↦ hcd w (interior_subset hw))
    (fun w hw ↦ (hΔU w (by rwa [interior_closedBall z₀ hR₀.ne'] at hw)).2) fun w hw ↦ by
      rw [frontier_closedBall z₀ hR₀.ne'] at hw
      exact neg_le_add_log_norm_prod_sub (hu.of_le (by simp)) hΔ hbc
        (by nlinarith : (1 : ℝ) ≤ 16 * R ^ 2)
        (norm_ne_zero_iff.1 (zero_lt_one.trans_le
          (one_le_norm_prod_sub fun a ha ↦ ((hsph w hw).1 a ha).1)).ne')
        (fun a ha ↦ ((hsph w hw).1 a ha).2) (hsph w hw).2
  have hlog : 0 ≤ Real.log (16 * R ^ 2 + (16 * Multiset.card (N + F) + 1)) :=
    Real.log_nonneg (by nlinarith)
  have h2 := hlow hw
  rw [Complex.finrank_real_complex] at h1
  simp only [hU_def, Pi.add_apply] at h1 h2
  rw [abs_le]
  constructor <;>
    nlinarith [mul_nonneg (Nat.cast_nonneg (Multiset.card (N + F)) : (0 : ℝ) ≤ _) hlog,
      sq_nonneg ‖w - z₀‖]

/-- **The gradient of the absorbed amplitude.** Under the hypotheses of
`abs_add_log_norm_prod_sub_le`, the gradient of `U = u + log |∏_{a ∈ F} (w - a)|` at `z₀` is at
most `8 ε / R + 340 R / 8`, `ε = amplitudeBound m R`, by the interior gradient estimate for
Poisson's equation. -/
private theorem norm_fderiv_add_log_norm_prod_sub_le {N F : Multiset ℂ} {u : ℂ → ℝ}
    (hu : ContDiff ℝ ∞ u)
    (hΔ : ∀ z, Δ u z =
      (Real.exp (2 * u z) * ‖((N + F).map fun a ↦ z - a).prod‖ ^ 2 - 1) / 8)
    (hbc : Tendsto (fun z ↦ u z + Multiset.card (N + F) * Real.log ‖z‖) (cocompact ℂ) (𝓝 0))
    (hle : ∀ z, Real.exp (2 * u z) * ‖((N + F).map fun a ↦ z - a).prod‖ ^ 2 ≤ 1)
    {z₀ : ℂ} {R : ℝ} (hR : 1 ≤ R) (hN : ∀ a ∈ N, ‖z₀ - a‖ < R)
    (hF : ∀ a ∈ F, 4 * R ≤ ‖z₀ - a‖) :
    ‖fderiv ℝ (u + fun w ↦ Real.log ‖(F.map fun a ↦ w - a).prod‖) z₀‖ ≤
      8 * amplitudeBound (Multiset.card (N + F)) R / R + 340 * (1 / 8) * R := by
  refine norm_fderiv_le_of_abs_le_of_abs_laplacian_le (fun w hw ↦ ?_) (by linarith)
    (fun w hw ↦ ?_) (fun w hw ↦ ?_)
  · exact (hu.contDiffAt.of_le (by simp)).add
      ((contDiffAt_log_norm_prod_sub (prod_sub_ne_zero_of_mem_ball hF
        (closedBall_subset_ball (by linarith) hw))).of_le (by simp))
  · rw [Pi.add_apply, amplitudeBound]
    exact abs_add_log_norm_prod_sub_le hu hΔ hbc hle hR hN hF
      (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hw))
  · have h := laplacian_add_log_norm_prod_sub_mem_Icc hu hΔ hle
      (prod_sub_ne_zero_of_mem_ball hF (ball_subset_ball (by linarith) hw))
    exact abs_le.2 ⟨h.1, h.2.trans (by norm_num)⟩

/-! ### The local estimate -/

/-- The constant of the local estimate at a point whose annulus of radii `R` and `4 R` contains no
zero of a divisor of degree `m`. -/
private def localBound (m : ℕ) (R : ℝ) : ℝ :=
  2 * (Real.exp (amplitudeBound m R) * ((2 * R) ^ m / R) + 8 * amplitudeBound m R / R +
    340 * (1 / 8) * R)

private theorem localBound_nonneg (m : ℕ) {R : ℝ} (hR : 1 ≤ R) : 0 ≤ localBound m R := by
  have := amplitudeBound_nonneg m hR
  have : 0 ≤ R := by linarith
  unfold localBound
  positivity

/-- If no point of `D` lies in the annulus `R ≤ |z₀ - a| < 4 R`, then `D` splits into the points
within `R` of `z₀` and those at distance at least `4 R`. -/
private theorem exists_eq_add_of_annulus {D : Multiset ℂ} {z₀ : ℂ} {R : ℝ}
    (hann : ∀ a ∈ D, ¬(R ≤ ‖z₀ - a‖ ∧ ‖z₀ - a‖ < 4 * R)) :
    ∃ N F : Multiset ℂ, D = N + F ∧ (∀ a ∈ N, ‖z₀ - a‖ < R) ∧ ∀ a ∈ F, 4 * R ≤ ‖z₀ - a‖ :=
  ⟨D.filter (‖z₀ - ·‖ < R), D.filter (¬‖z₀ - ·‖ < R), (Multiset.filter_add_not _ D).symm,
    fun a ha ↦ (Multiset.mem_filter.1 ha).2, fun a ha ↦ by
      obtain ⟨haD, ha⟩ := Multiset.mem_filter.1 ha
      by_contra h
      exact hann a haD ⟨not_lt.1 ha, not_le.1 h⟩⟩

/-- **The local estimate.** Let `u` solve the regularized scalar equation
`Δ u = (exp (2 u) |f|² - 1) / 8`, `f(w) = ∏_{a ∈ D} (w - a)`, with `u + m log |z| → 0` at infinity
and `exp (2 u) |f|² ≤ 1`. If no point of `D` lies in the annulus `R ≤ |z₀ - a| < 4 R`, `R ≥ 1`, then
`|∇ (exp (2 u) |f|²)| (z₀) ≤ localBound m R · exp (u (z₀)) |f(z₀)|`, `m = card D`. -/
private theorem norm_fderiv_le_localBound_mul {D : Multiset ℂ} {u : ℂ → ℝ}
    (hu : ContDiff ℝ ∞ u)
    (hΔ : ∀ z, Δ u z = (Real.exp (2 * u z) * ‖(D.map fun a ↦ z - a).prod‖ ^ 2 - 1) / 8)
    (hbc : Tendsto (fun z ↦ u z + Multiset.card D * Real.log ‖z‖) (cocompact ℂ) (𝓝 0))
    (hle : ∀ z, Real.exp (2 * u z) * ‖(D.map fun a ↦ z - a).prod‖ ^ 2 ≤ 1)
    {z₀ : ℂ} {R : ℝ} (hR : 1 ≤ R) (hann : ∀ a ∈ D, ¬(R ≤ ‖z₀ - a‖ ∧ ‖z₀ - a‖ < 4 * R)) :
    ‖fderiv ℝ (fun w ↦ Real.exp (2 * u w) * ‖(D.map fun a ↦ w - a).prod‖ ^ 2) z₀‖ ≤
      localBound (Multiset.card D) R * (Real.exp (u z₀) * ‖(D.map fun a ↦ z₀ - a).prod‖) := by
  -- Split the zeros into the near ones, within `R` of `z₀`, and the far ones, beyond `4 R`.
  obtain ⟨N, F, rfl, hN, hF⟩ := exists_eq_add_of_annulus hann
  set m := Multiset.card (N + F)
  set ε := amplitudeBound m R with hε_def
  set U : ℂ → ℝ := u + fun w ↦ Real.log ‖(F.map fun a ↦ w - a).prod‖ with hU_def
  have hR₀ : 0 < R := by linarith
  have hz₀ : z₀ ∈ ball z₀ (4 * R) := mem_ball_self (by linarith)
  have hF₀ (w : ℂ) (hw : w ∈ ball z₀ (4 * R)) := prod_sub_ne_zero_of_mem_ball hF hw
  -- Near `z₀`, `exp (2 u) |f|² = exp (2 U) |f_N|²`, and `U` is smooth.
  have heq : (fun w ↦ Real.exp (2 * u w) * ‖((N + F).map fun a ↦ w - a).prod‖ ^ 2) =ᶠ[𝓝 z₀]
      fun w ↦ Real.exp (2 * U w) * ‖(N.map fun a ↦ w - a).prod‖ ^ 2 := by
    filter_upwards [isOpen_ball.mem_nhds hz₀] with w hw
    exact (exp_two_mul_add_log_norm_prod_sub_mul_sq (hF₀ w hw)).symm
  have hUz : ContDiffAt ℝ ∞ U z₀ :=
    hu.contDiffAt.add (contDiffAt_log_norm_prod_sub (hF₀ z₀ hz₀))
  rw [heq.fderiv_eq]
  refine (norm_fderiv_exp_two_mul_mul_sq_norm_le (hUz.differentiableAt (by simp))
    ((differentiable_prod_sub N z₀).restrictScalars ℝ)).trans ?_
  -- `exp U |f_N| = exp u |f| = |α| ≤ 1` at `z₀`, `U (z₀) ≤ ε`, and Cauchy's estimate for `f_N'`.
  have hS : Real.exp (U z₀) * ‖(N.map fun a ↦ z₀ - a).prod‖ =
      Real.exp (u z₀) * ‖((N + F).map fun a ↦ z₀ - a).prod‖ := by
    rw [hU_def, Pi.add_apply]
    exact exp_add_log_norm_prod_sub_mul (hF₀ z₀ hz₀)
  rw [hS]
  set S := Real.exp (u z₀) * ‖((N + F).map fun a ↦ z₀ - a).prod‖
  have hS₁ : S ≤ 1 := by
    have h := hle z₀
    nlinarith [Real.exp_pos (u z₀), show Real.exp (2 * u z₀) = Real.exp (u z₀) ^ 2 by
      rw [sq, ← Real.exp_add, two_mul]]
  have hup : U z₀ ≤ ε := by
    rw [hU_def, hε_def, Pi.add_apply, amplitudeBound]
    exact (le_abs_self _).trans (abs_add_log_norm_prod_sub_le hu hΔ hbc hle hR hN hF
      (mem_closedBall_self (by linarith)))
  have hA : Real.exp (U z₀) * ‖fderiv ℝ (fun w ↦ (N.map fun a ↦ w - a).prod) z₀‖ ≤
      Real.exp ε * ((2 * R) ^ m / R) := by
    rw [(differentiable_prod_sub N z₀).fderiv_restrictScalars ℝ,
      ContinuousLinearMap.norm_restrictScalars, ← norm_deriv_eq_norm_fderiv]
    gcongr
    exact (norm_deriv_prod_sub_le hR₀ fun a ha ↦ (hN a ha).le).trans (by
      gcongr; exacts [by linarith, Multiset.card_le_card (Multiset.le_add_right N F)])
  have hB : S * ‖fderiv ℝ U z₀‖ ≤ 8 * ε / R + 340 * (1 / 8) * R :=
    (mul_le_of_le_one_left (norm_nonneg _) hS₁).trans
      (norm_fderiv_add_log_norm_prod_sub_le hu hΔ hbc hle hR hN hF)
  calc _ ≤ 2 * S * (Real.exp ε * ((2 * R) ^ m / R) + (8 * ε / R + 340 * (1 / 8) * R)) :=
        mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity)
    _ = localBound m R * S := by rw [localBound]; ring

/-! ### Uniform bounds for plane vortices -/

/-- The hypotheses on the components of a smooth plane vortex `x` that the section and divisor API
takes: every component is smooth, the components `p` and `q` are differentiable, and the two
holomorphy equations hold. -/
private theorem contDiff_apply_and_equation_eq_zero {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0) :
    (∀ i : Fin 4, ContDiff ℝ ∞ fun w ↦ x w i) ∧ Differentiable ℝ (fun w ↦ x w 2) ∧
      Differentiable ℝ (fun w ↦ x w 3) ∧ ∀ w, equation x w 1 = 0 ∧ equation x w 2 = 0 :=
  have hxi (i : Fin 4) : ContDiff ℝ ∞ fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  ⟨hxi, (hxi 2).differentiable (by simp), (hxi 3).differentiable (by simp),
    fun w ↦ ⟨by simp [hsol w], by simp [hsol w]⟩⟩

/-- **Amplitude form of a framed plane vortex.** A smooth plane vortex `x` with the degree-`m`
end framing has, up to a framed gauge, the amplitude form `α = exp u · f`, where
`f(w) = ∏_{a ∈ D} (w - a)`, `card D = m`, and `u` is smooth and solves the regularized scalar
equation with the boundary condition `u + m log |z| → 0`. Then `|α| = exp u · |f|` and
`|α|² = exp (2 u) |f|² ≤ 1`, and `x` is a framed gauge transform of the amplitude field of `u`. -/
private theorem exists_amplitude_of_framed {x : ℂ → EuclideanSpace ℝ (Fin 4)} {m : ℕ}
    (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1)) :
    ∃ (D : Multiset ℂ) (u : ℂ → ℝ), Multiset.card D = m ∧ ContDiff ℝ ∞ u ∧
      (∀ z, Δ u z = (Real.exp (2 * u z) * ‖(D.map fun a ↦ z - a).prod‖ ^ 2 - 1) / 8) ∧
      Tendsto (fun z ↦ u z + Multiset.card D * Real.log ‖z‖) (cocompact ℂ) (𝓝 0) ∧
      (∀ w, Real.exp (2 * u w) * ‖(D.map fun a ↦ w - a).prod‖ ^ 2 ≤ 1) ∧
      (∀ w, ‖sectionValue x w‖ = Real.exp (u w) * ‖(D.map fun a ↦ w - a).prod‖) ∧
      (∀ w, 4 * (x w 2 ^ 2 + x w 3 ^ 2) =
        Real.exp (2 * u w) * ‖(D.map fun a ↦ w - a).prod‖ ^ 2) ∧
      ∃ g : framedGaugeGroup, g • amplitudeField u (fun w ↦ (D.map fun a ↦ w - a).prod) = x := by
  obtain ⟨hxi, hp, hq, hhol⟩ := contDiff_apply_and_equation_eq_zero hx hsol
  obtain ⟨⟨D, hm⟩, hD⟩ :=
    exists_sym_isZeroMultiplicity_sectionValue (k := ⊤) le_top (hxi 0) (hxi 1) hp hq hhol hframe
  subst hm
  simp only [Sym.coe_mk] at hD
  obtain ⟨u, hu, hΔ, hbc, g, hg⟩ := exists_framedGaugeGroup_smul_amplitudeField_eq hx hsol hframe hD
  have hsv (w : ℂ) := (exp_mul_norm_eq_norm_sectionValue hg w).symm
  have hs (w : ℂ) : 4 * (x w 2 ^ 2 + x w 3 ^ 2) =
      Real.exp (2 * u w) * ‖(D.map fun a ↦ w - a).prod‖ ^ 2 := by
    rw [← sq_norm_sectionValue, hsv w, mul_pow, sq (Real.exp _), ← Real.exp_add, ← two_mul]
  refine ⟨D, u, rfl, hu, hΔ, hbc, fun w ↦ ?_, hsv, hs, g, hg⟩
  rw [← hs]
  exact normSq_le_one_of_tendsto_sectionValue_mul_inv_pow (hx.of_le (by simp)) hsol hframe w

/-- Of the annuli `4ᵏ ≤ |z - a| < 4ᵏ⁺¹`, `k ≤ card D`, one contains no point of `D`. -/
private theorem exists_le_card_forall_not_annulus (D : Multiset ℂ) (z : ℂ) :
    ∃ k ≤ Multiset.card D, ∀ a ∈ D, ¬((4 : ℝ) ^ k ≤ ‖z - a‖ ∧ ‖z - a‖ < 4 * 4 ^ k) := by
  obtain ⟨k, hk, hann⟩ := Multiset.exists_le_card_forall_notMem_Ico_pow D (‖z - ·‖)
    (b := (4 : ℝ)) (by norm_num)
  exact ⟨k, hk, fun a ha h ↦ hann a ha ⟨h.1, by rw [pow_succ, mul_comm]; exact h.2⟩⟩

/-- **Uniform bound on the gradient of `|α|²` relative to `|α|`.** For every degree `m` there is a
constant `K ≥ 0` such that every smooth plane vortex with the degree-`m` end framing satisfies
`|∇ |α|²| ≤ K |α|` on the whole plane. -/
theorem exists_norm_fderiv_normSq_le_mul_norm_sectionValue (m : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ x : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      ∀ z, ‖fderiv ℝ (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) z‖ ≤ K * ‖sectionValue x z‖ := by
  refine ⟨∑ k ∈ Finset.range (m + 1), localBound m (4 ^ k),
    Finset.sum_nonneg fun k _ ↦ localBound_nonneg m (one_le_pow₀ (by norm_num)),
    fun x hx hsol hframe z ↦ ?_⟩
  obtain ⟨D, u, rfl, hu, hΔ, hbc, hle, hsv, hs, -⟩ := exists_amplitude_of_framed hx hsol hframe
  obtain ⟨k, hk, hann⟩ := exists_le_card_forall_not_annulus D z
  have h := norm_fderiv_le_localBound_mul hu hΔ hbc hle (one_le_pow₀ (by norm_num)) hann
  rw [funext hs, hsv z]
  exact h.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum
    (f := fun j ↦ localBound (Multiset.card D) (4 ^ j))
    (fun j _ ↦ localBound_nonneg _ (one_le_pow₀ (by norm_num)))
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk))) (by positivity))

/-- **Uniform bound on the gradient of `|α|²`.** For every degree `m` there is a constant `K ≥ 0`
such that every smooth plane vortex with the degree-`m` end framing satisfies `|∇ |α|²| ≤ K` on
the whole plane. -/
theorem exists_norm_fderiv_normSq_le (m : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ x : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      ∀ z, ‖fderiv ℝ (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) z‖ ≤ K := by
  obtain ⟨K, hK, h⟩ := exists_norm_fderiv_normSq_le_mul_norm_sectionValue m
  refine ⟨K, hK, fun x hx hsol hframe z ↦ (h x hx hsol hframe z).trans ?_⟩
  have hs := normSq_le_one_of_tendsto_sectionValue_mul_inv_pow (hx.of_le (by simp)) hsol hframe z
  rw [← sq_norm_sectionValue] at hs
  exact mul_le_of_le_one_right hK ((sq_le_one_iff₀ (norm_nonneg _)).1 hs)

/-- **Uniform bound on the covariant derivative.** For every degree `m` there is a constant
`K ≥ 0` such that every smooth plane vortex with the degree-`m` end framing satisfies
`|d_a α (v)| ≤ K |v|` on the whole plane. -/
theorem exists_norm_covariantDerivative_le (m : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ x : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      ∀ z v, ‖covariantDerivative x z v‖ ≤ K * ‖v‖ := by
  obtain ⟨K, hK, h⟩ := exists_norm_fderiv_normSq_le_mul_norm_sectionValue m
  refine ⟨K, hK, fun x hx hsol hframe z v ↦ ?_⟩
  obtain ⟨hxi, hp, hq, hhol⟩ := contDiff_apply_and_equation_eq_zero hx hsol
  -- Where `α ≠ 0`, `4 |α|² |d_a α (1)|² ≤ 2 |∇ |α|²|² ≤ 2 K² |α|²`.
  have hne (w : ℂ) (hw : sectionValue x w ≠ 0) : ‖covariantDerivative x w 1‖ ≤ K := by
    have hid := mul_sq_norm_covariantDerivative_one_le (hp w) (hq w) (hhol w).1 (hhol w).2
    rw [← sq_norm_sectionValue] at hid
    have hL := pow_le_pow_left₀ (norm_nonneg _) (h x hx hsol hframe w) 2
    have hc : ‖covariantDerivative x w 1‖ ^ 2 ≤ K ^ 2 := by
      have h4 : ‖covariantDerivative x w 1‖ ^ 2 * (4 * ‖sectionValue x w‖ ^ 2) ≤
          K ^ 2 * (4 * ‖sectionValue x w‖ ^ 2) := by nlinarith
      exact le_of_mul_le_mul_right h4 (by positivity)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hK two_ne_zero).1 hc
  -- The zeros of `α` are finite, and `d_a α` is continuous, so the bound extends to them.
  have hcl : IsClosed {w | ‖covariantDerivative x w 1‖ ≤ K} :=
    isClosed_le (continuous_covariantDerivative (hx.of_le (by simp)) 1).norm continuous_const
  have hdense : Dense {w | sectionValue x w ≠ 0} :=
    dense_setOf_sectionValue_ne_zero (k := ⊤) le_top (hxi 0) (hxi 1) hp hq hhol
      (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe)
  have hK₁ : ‖covariantDerivative x z 1‖ ≤ K :=
    closure_minimal (fun w hw ↦ hne w hw) hcl (hdense.closure_eq ▸ Set.mem_univ z)
  rw [norm_covariantDerivative_eq_mul_of_equation_eq_zero (hp z) (hq z) (hhol z).1 (hhol z).2 v,
    mul_comm K]
  exact mul_le_mul_of_nonneg_left hK₁ (norm_nonneg v)

/-- **Uniform bound on the energy density.** For every degree `m` there is a constant `K ≥ 0` such
that every smooth plane vortex with the degree-`m` end framing has energy density
`|F_a|² + |d_a α|² + (1 - |α|²)²` at most `K` on the whole plane. -/
theorem exists_energyDensity_le (m : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ x : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      ∀ z, energyDensity x z ≤ K := by
  obtain ⟨K, -, h⟩ := exists_norm_covariantDerivative_le m
  refine ⟨65 / 64 + 2 * K ^ 2, by positivity, fun x hx hsol hframe z ↦ ?_⟩
  obtain ⟨-, hp, hq, -⟩ := contDiff_apply_and_equation_eq_zero hx hsol
  have hs₁ := normSq_le_one_of_tendsto_sectionValue_mul_inv_pow (hx.of_le (by simp)) hsol hframe z
  have hs₀ : 0 ≤ 4 * (x z 2 ^ 2 + x z 3 ^ 2) := by positivity
  refine (energyDensity_le_of_equation_eq_zero (A := 1) (hp z) (hq z) (hsol z) (by linarith)
    (by linarith)
    (by simpa using h x hx hsol hframe z 1)).trans_eq ?_
  ring

/-! ### Uniform bounds of every order -/

open scoped Nat

/-- **The derivatives of `exp V`.** If `|V (w)| ≤ ε` and the derivatives of order at most `n` of
`V` at `w` are at most `C`, the derivatives of order at most `n` of `exp V` at `w` are at most
`n! exp ε max 1 C ^ (n + 1)`. -/
private theorem norm_iteratedFDeriv_exp_le {V : ℂ → ℝ} {w : ℂ} {n : ℕ}
    (hV : ContDiffAt ℝ n V w) {ε C : ℝ} (hε : |V w| ≤ ε)
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i V w‖ ≤ C) :
    ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun y ↦ Real.exp (V y)) w‖ ≤
      n ! * Real.exp ε * max 1 C ^ (n + 1) := by
  intro i hi
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Nat.zero_le _))
  have hM : 1 ≤ max 1 C := le_max_left _ _
  refine ((hV.of_le (by exact_mod_cast hi)).norm_iteratedFDeriv_exp_comp_le hC₀
    fun j _ hj ↦ hC j (hj.trans hi)).trans ?_
  have h₁ : (i ! : ℝ) ≤ n ! := by exact_mod_cast Nat.factorial_le hi
  have h₂ : Real.exp (V w) ≤ Real.exp ε := Real.exp_le_exp.2 ((le_abs_self _).trans hε)
  have h₃ : max C (C ^ i) ≤ max 1 C ^ (n + 1) :=
    max_le ((le_max_right 1 C).trans (le_self_pow₀ hM (by omega)))
      ((pow_le_pow_left₀ hC₀ (le_max_right 1 C) i).trans (pow_le_pow_right₀ hM (by omega)))
  gcongr

/-- **The derivatives of `exp (2 U)`.** If `|U (w)| ≤ ε` and the derivatives of order at most `n` of
`U` at `w` are at most `C`, the derivatives of order at most `n` of `exp (2 U)` at `w` are at most
`n! exp (2 ε) max 1 (2 C) ^ (n + 1)`. -/
private theorem norm_iteratedFDeriv_exp_two_mul_le {U : ℂ → ℝ} {w : ℂ} {n : ℕ}
    (hU : ContDiffAt ℝ n U w) {ε C : ℝ} (hε : |U w| ≤ ε)
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i U w‖ ≤ C) :
    ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun y ↦ Real.exp (2 * U y)) w‖ ≤
      n ! * Real.exp (2 * ε) * max 1 (2 * C) ^ (n + 1) := by
  refine norm_iteratedFDeriv_exp_le (V := fun y ↦ 2 * U y) (contDiffAt_const.mul hU) ?_
    fun j hj ↦ ?_
  · rw [abs_mul, abs_two]
    linarith
  · rw [show (fun y ↦ 2 * U y) = fun y ↦ (2 : ℝ) • U y by funext y; rw [smul_eq_mul],
      iteratedFDeriv_const_smul_apply' (hU.of_le (by exact_mod_cast hj)), norm_smul,
      Real.norm_two]
    exact mul_le_mul_of_nonneg_left (hC j hj) (by norm_num)

/-- If `U` is smooth near every point of an open set `s`, then `exp (2 U)` is `Cⁿ` on `s`. -/
private theorem contDiffOn_exp_two_mul {U : ℂ → ℝ} {s : Set ℂ} {n : ℕ}
    (hU : ∀ w ∈ s, ContDiffAt ℝ ∞ U w) : ContDiffOn ℝ n (fun y ↦ Real.exp (2 * U y)) s :=
  fun w hw ↦ ((Real.contDiff_exp.contDiffAt.comp w (contDiffAt_const.mul (hU w hw))).of_le
    (by simp)).contDiffWithinAt

/-- The derivatives of `(g - 1) / 8` are at most `(‖Dⁿ g‖ + 1) / 8`. -/
private theorem norm_iteratedFDeriv_sub_one_div_eight_le {g : ℂ → ℝ} {w : ℂ} {n : ℕ}
    (hg : ContDiffAt ℝ n g w) :
    ‖iteratedFDeriv ℝ n (fun y ↦ (g y - 1) / 8) w‖ ≤ (‖iteratedFDeriv ℝ n g w‖ + 1) / 8 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_div]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    gcongr
    exact (abs_sub _ _).trans (by simp)
  · rw [show (fun y ↦ (g y - 1) / 8) = fun y ↦ (8⁻¹ : ℝ) • (g y - 1) by
        funext y; rw [smul_eq_mul, div_eq_inv_mul],
      iteratedFDeriv_const_smul_apply' (hg.sub contDiffAt_const),
      fun_iteratedFDeriv_sub_apply hg contDiffAt_const, iteratedFDeriv_const_of_ne hn.ne',
      Pi.zero_apply, sub_zero, norm_smul]
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 8⁻¹)]
    linarith [norm_nonneg (iteratedFDeriv ℝ n g w)]

/-- **The derivatives of `exp (2 U) P`.** If `U` and `P` are smooth near every point of an open set
`s ∋ y`, `|U (y)| ≤ ε`, and the derivatives of order at most `n` of `U` and `P` at `y` are at most
`C` and `Q`, the derivative of order `n` of `exp (2 U) P` at `y` is at most
`2 ^ n n! exp (2 ε) max 1 (2 C) ^ (n + 1) Q`. -/
private theorem norm_iteratedFDeriv_exp_two_mul_mul_le {U P : ℂ → ℝ} {s : Set ℂ} (hs : IsOpen s)
    {y : ℂ} (hy : y ∈ s) {n : ℕ} (hU : ∀ w ∈ s, ContDiffAt ℝ ∞ U w)
    (hP : ∀ w ∈ s, ContDiffAt ℝ ∞ P w) {ε C Q : ℝ} (hε : |U y| ≤ ε)
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i U y‖ ≤ C) (hQ : ∀ i ≤ n, ‖iteratedFDeriv ℝ i P y‖ ≤ Q) :
    ‖iteratedFDeriv ℝ n (fun w ↦ Real.exp (2 * U w) * P w) y‖ ≤
      2 ^ n * (n ! * Real.exp (2 * ε) * max 1 (2 * C) ^ (n + 1)) * Q := by
  have h := norm_iteratedFDeriv_smul_le_of_uniform_bounds hs hy (contDiffOn_exp_two_mul hU)
    (fun w hw ↦ ((hP w hw).of_le (by simp)).contDiffWithinAt)
    (norm_iteratedFDeriv_exp_two_mul_le ((hU y hy).of_le (by simp)) hε hC) hQ n le_rfl
  simpa only [smul_eq_mul] using h

/-- **The derivatives of the Laplacian.** Under the hypotheses of
`norm_iteratedFDeriv_exp_two_mul_mul_le`, if `Δ U = (exp (2 U) P - 1) / 8` on `s`, the derivative
of order `n` of `Δ U` at `y` is at most `(2 ^ n n! exp (2 ε) max 1 (2 C) ^ (n + 1) Q + 1) / 8`. -/
private theorem norm_iteratedFDeriv_laplacian_le_of_eq {U P : ℂ → ℝ} {s : Set ℂ} (hs : IsOpen s)
    {y : ℂ} (hy : y ∈ s) {n : ℕ} (hU : ∀ w ∈ s, ContDiffAt ℝ ∞ U w)
    (hP : ∀ w ∈ s, ContDiffAt ℝ ∞ P w)
    (hΔ : ∀ w ∈ s, Δ U w = (Real.exp (2 * U w) * P w - 1) / 8) {ε C Q : ℝ} (hε : |U y| ≤ ε)
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i U y‖ ≤ C) (hQ : ∀ i ≤ n, ‖iteratedFDeriv ℝ i P y‖ ≤ Q) :
    ‖iteratedFDeriv ℝ n (Δ U) y‖ ≤
      (2 ^ n * (n ! * Real.exp (2 * ε) * max 1 (2 * C) ^ (n + 1)) * Q + 1) / 8 := by
  rw [((Filter.eventuallyEq_of_mem (hs.mem_nhds hy) fun w hw ↦ hΔ w hw).iteratedFDeriv ℝ
    n).self_of_nhds]
  refine (norm_iteratedFDeriv_sub_one_div_eight_le
    (((Real.contDiff_exp.contDiffAt.comp y (contDiffAt_const.mul (hU y hy))).mul
      (hP y hy)).of_le (by simp))).trans ?_
  simp only [Function.comp_def]
  exact div_le_div_of_nonneg_right
    (by linarith [norm_iteratedFDeriv_exp_two_mul_mul_le hs hy hU hP hε hC hQ]) (by norm_num)

/-- **The bootstrap.** Let `U` be smooth on the disc of radius `4 R` about `z₀`, with
`Δ U = (exp (2 U) P - 1) / 8` there, `|U| ≤ ε` on the closed disc of radius `3 R`, and let the
derivatives of order at most `n` of `P` be at most `Q` on that closed disc. Then the derivatives of
order at most `n` of `U` are bounded on the closed disc of radius `2 R + R / 2 ^ n` by a constant
depending only on `n`, `R`, `ε` and `Q`. The step from `n` to `n + 1` is the interior estimate for
Poisson's equation (`TauCeti.norm_iteratedFDeriv_succ_le_of_norm_iteratedFDeriv_laplacian_le`) on
discs of radius `R / (3 · 2 ^ (n + 1))`, with the Leibniz and Faà di Bruno bounds for the derivative
of order `n` of the right side. -/
private theorem exists_norm_iteratedFDeriv_le_of_laplacian_eq (n : ℕ) {R : ℝ} (hR : 0 < R)
    (ε Q : ℝ) :
    ∃ C, ∀ (U P : ℂ → ℝ) (z₀ : ℂ),
      (∀ w ∈ ball z₀ (4 * R), ContDiffAt ℝ ∞ U w) →
      (∀ w ∈ ball z₀ (4 * R), ContDiffAt ℝ ∞ P w) →
      (∀ w ∈ ball z₀ (4 * R), Δ U w = (Real.exp (2 * U w) * P w - 1) / 8) →
      (∀ w ∈ closedBall z₀ (3 * R), |U w| ≤ ε) →
      (∀ i ≤ n, ∀ w ∈ closedBall z₀ (3 * R), ‖iteratedFDeriv ℝ i P w‖ ≤ Q) →
      ∀ i ≤ n, ∀ w ∈ closedBall z₀ (2 * R + R / 2 ^ n), ‖iteratedFDeriv ℝ i U w‖ ≤ C := by
  induction n with
  | zero =>
    refine ⟨ε, fun U P z₀ _ _ _ hU _ i hi w hw ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact hU w (closedBall_subset_closedBall (by norm_num; linarith) hw)
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih
    set ρ := R / (3 * 2 ^ (n + 1)) with hρ_def
    set K := (2 ^ n * (n ! * Real.exp (2 * ε) * max 1 (2 * C) ^ (n + 1)) * Q + 1) / 8
    refine ⟨max C (8 * C / ρ + 340 * K * ρ), fun U P z₀ hU hP hΔ hUε hPQ i hi w hw ↦ ?_⟩
    have hρ : 0 < ρ := by positivity
    have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hr : 2 * R + R / 2 ^ (n + 1) + 3 * ρ = 2 * R + R / 2 ^ n := by
      rw [hρ_def]
      field_simp
      ring
    have hr3 : 2 * R + R / 2 ^ n ≤ 3 * R := by
      have : R / 2 ^ n ≤ R := div_le_self hR.le h2n
      linarith
    have hsub : closedBall z₀ (2 * R + R / 2 ^ (n + 1)) ⊆ closedBall z₀ (2 * R + R / 2 ^ n) :=
      closedBall_subset_closedBall (by linarith)
    have hin (y : ℂ) (hy : y ∈ closedBall w (3 * ρ)) : y ∈ closedBall z₀ (2 * R + R / 2 ^ n) := by
      rw [mem_closedBall] at hy hw ⊢
      linarith [dist_triangle y w z₀]
    have h3 (y : ℂ) (hy : y ∈ closedBall z₀ (2 * R + R / 2 ^ n)) : y ∈ closedBall z₀ (3 * R) :=
      closedBall_subset_closedBall hr3 hy
    have h4 (y : ℂ) (hy : y ∈ closedBall z₀ (2 * R + R / 2 ^ n)) : y ∈ ball z₀ (4 * R) :=
      closedBall_subset_ball (by linarith) (h3 y hy)
    have hCn := hC U P z₀ hU hP hΔ hUε fun j hj ↦ hPQ j (by omega)
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · exact (hCn i (by omega) w (hsub hw)).trans (le_max_left _ _)
    refine (norm_iteratedFDeriv_succ_le_of_norm_iteratedFDeriv_laplacian_le (ρ := ρ) (ε := C)
      (K := K) (fun y hy ↦ (hU y (h4 y (hin y hy))).of_le (by simp)) hρ
      (fun y hy ↦ hCn n le_rfl y (hin y (ball_subset_ball (by linarith) hy |>
        ball_subset_closedBall))) (fun y hy ↦ ?_)).trans (le_max_right _ _)
    -- The derivative of order `n` of the right side of the equation at `y`.
    have hy := hin y (ball_subset_closedBall hy)
    exact norm_iteratedFDeriv_laplacian_le_of_eq isOpen_ball (h4 y hy) hU hP hΔ (hUε y (h3 y hy))
      (fun j hj ↦ hCn j hj y hy) fun j hj ↦ hPQ j (by omega) y (h3 y hy)

/-- **The local estimate of every order.** For a degree `m`, an order `n` and a radius `R ≥ 1` there
is a constant `B ≥ 0` with the following property. Let `u` solve the regularized scalar equation
`Δ u = (exp (2 u) |f|² - 1) / 8`, `f(w) = ∏_{a ∈ D} (w - a)`, `card D = m`, with `u + m log |z| → 0`
at infinity and `exp (2 u) |f|² ≤ 1`. If no point of `D` lies in the annulus
`R ≤ |z₀ - a| < 4 R`, then the derivative of order `n` of `exp (2 u) |f|²` at `z₀` is at most
`B`. -/
private theorem exists_norm_iteratedFDeriv_le_of_annulus (m n : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ B, 0 ≤ B ∧ ∀ (D : Multiset ℂ) (u : ℂ → ℝ) (z₀ : ℂ), Multiset.card D = m →
      ContDiff ℝ ∞ u →
      (∀ z, Δ u z = (Real.exp (2 * u z) * ‖(D.map fun a ↦ z - a).prod‖ ^ 2 - 1) / 8) →
      Tendsto (fun z ↦ u z + Multiset.card D * Real.log ‖z‖) (cocompact ℂ) (𝓝 0) →
      (∀ z, Real.exp (2 * u z) * ‖(D.map fun a ↦ z - a).prod‖ ^ 2 ≤ 1) →
      (∀ a ∈ D, ¬(R ≤ ‖z₀ - a‖ ∧ ‖z₀ - a‖ < 4 * R)) →
      ‖iteratedFDeriv ℝ n (fun w ↦ Real.exp (2 * u w) * ‖(D.map fun a ↦ w - a).prod‖ ^ 2) z₀‖ ≤
        B := by
  have hR₀ : 0 < R := by linarith
  obtain ⟨Q₀, hQ₀, hQ₀b⟩ := exists_norm_iteratedFDeriv_sq_norm_prod_sub_le n (4 * R)
  set ε := amplitudeBound m R
  set Q := Q₀ ^ m
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_le_of_laplacian_eq n hR₀ ε Q
  refine ⟨2 ^ n * (n ! * Real.exp (2 * ε) * max 1 (2 * C) ^ (n + 1)) * Q, by positivity,
    fun D u z₀ hm hu hΔ hbc hle hann ↦ ?_⟩
  -- Split the zeros into the near ones, within `R` of `z₀`, and the far ones, beyond `4 R`.
  obtain ⟨N, F, rfl, hN, hF⟩ := exists_eq_add_of_annulus hann
  set U : ℂ → ℝ := u + fun w ↦ Real.log ‖(F.map fun a ↦ w - a).prod‖ with hU_def
  set P : ℂ → ℝ := fun w ↦ ‖(N.map fun a ↦ w - a).prod‖ ^ 2
  have hF₀ (w : ℂ) (hw : w ∈ ball z₀ (4 * R)) := prod_sub_ne_zero_of_mem_ball hF hw
  have hz₀ : z₀ ∈ ball z₀ (4 * R) := mem_ball_self (by linarith)
  have hUs (w : ℂ) (hw : w ∈ ball z₀ (4 * R)) : ContDiffAt ℝ ∞ U w :=
    hu.contDiffAt.add (contDiffAt_log_norm_prod_sub (hF₀ w hw))
  have hPs : ContDiff ℝ ∞ P :=
    (((differentiable_prod_sub N).contDiff (n := ∞)).restrict_scalars ℝ).norm_sq ℝ
  -- On the disc of radius `4 R`, `exp (2 u) |f|² = exp (2 U) P`, and `Δ U = (exp (2 U) P - 1) / 8`.
  have hsplit (w : ℂ) (hw : w ∈ ball z₀ (4 * R)) :
      Real.exp (2 * u w) * ‖((N + F).map fun a ↦ w - a).prod‖ ^ 2 = Real.exp (2 * U w) * P w :=
    (exp_two_mul_add_log_norm_prod_sub_mul_sq (hF₀ w hw)).symm
  have hΔU (w : ℂ) (hw : w ∈ ball z₀ (4 * R)) :
      Δ U w = (Real.exp (2 * U w) * P w - 1) / 8 := by
    rw [hU_def, laplacian_add_log_norm_prod_sub_eq hu hΔ (hF₀ w hw), hsplit w hw]
  have hUε (w : ℂ) (hw : w ∈ closedBall z₀ (3 * R)) : |U w| ≤ ε := by
    have h := abs_add_log_norm_prod_sub_le hu hΔ hbc hle hR hN hF hw
    rw [hm] at h
    exact h
  have hPQ (i : ℕ) (hi : i ≤ n) (w : ℂ) (hw : w ∈ closedBall z₀ (3 * R)) :
      ‖iteratedFDeriv ℝ i P w‖ ≤ Q := by
    refine (hQ₀b N w (fun a ha ↦ ?_) i hi).trans (pow_le_pow_right₀ hQ₀
      (hm ▸ Multiset.card_le_card (Multiset.le_add_right N F)))
    have := norm_sub_le_norm_sub_add_norm_sub w z₀ a
    rw [← dist_eq_norm w z₀] at this
    linarith [mem_closedBall.1 hw, hN a ha]
  have hCz := hC U P z₀ hUs (fun w _ ↦ hPs.contDiffAt) hΔU hUε hPQ
  have heq : (fun w ↦ Real.exp (2 * u w) * ‖((N + F).map fun a ↦ w - a).prod‖ ^ 2) =ᶠ[𝓝 z₀]
      fun w ↦ Real.exp (2 * U w) * P w :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz₀) hsplit
  rw [(heq.iteratedFDeriv ℝ n).self_of_nhds]
  exact norm_iteratedFDeriv_exp_two_mul_mul_le isOpen_ball hz₀ hUs (fun w _ ↦ hPs.contDiffAt)
    (hUε z₀ (mem_closedBall_self (by linarith)))
    (fun j hj ↦ hCz j hj z₀ (mem_closedBall_self (by positivity)))
    fun j hj ↦ hPQ j hj z₀ (mem_closedBall_self (by linarith))

/-- **Uniform bounds on the derivatives of `|α|²` of every order.** For every degree `m` and order
`n` there is a constant `K ≥ 0` such that every smooth plane vortex with the degree-`m` end framing
satisfies `‖Dⁿ |α|²‖ ≤ K` on the whole plane. -/
theorem exists_norm_iteratedFDeriv_normSq_le (m n : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ x : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      ∀ z, ‖iteratedFDeriv ℝ n (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) z‖ ≤ K := by
  have h (k : ℕ) := exists_norm_iteratedFDeriv_le_of_annulus m n
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) : (1 : ℝ) ≤ 4 ^ k)
  choose B hB₀ hB using h
  refine ⟨∑ k ∈ Finset.range (m + 1), B k, Finset.sum_nonneg fun k _ ↦ hB₀ k,
    fun x hx hsol hframe z ↦ ?_⟩
  obtain ⟨D, u, rfl, hu, hΔ, hbc, hle, -, hs, -⟩ := exists_amplitude_of_framed hx hsol hframe
  obtain ⟨k, hk, hann⟩ := exists_le_card_forall_not_annulus D z
  have h := hB k D u z rfl hu hΔ hbc hle hann
  rw [funext hs]
  exact h.trans (Finset.single_le_sum (f := B) (fun j _ ↦ hB₀ j)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))

/-! ### The section in the amplitude gauge -/

/-- **Cauchy's estimates for the normalized polynomial.** Let `R ≥ 1`, let the points of `N` be
within `R` of `z₀` and those of `F` at distance at least `4 R`, and put
`G(w) = c₀⁻¹ ∏_{a ∈ N + F} (w - a)` with `c₀ = ∏_{a ∈ F} (z₀ - a)`. On the closed disc of radius
`4 R`, `|G| ≤ (5 R) ^ card (N + F)`, since each near factor is at most `5 R` and each far factor at
most twice its value at `z₀`. So on the closed disc of radius `3 R` the derivatives of `G` of
order `i ≤ n` are at most `n! (5 R) ^ card (N + F)`. -/
private theorem norm_iteratedFDeriv_inv_mul_prod_sub_le {N F : Multiset ℂ} {z₀ w : ℂ} {R : ℝ}
    (hR : 1 ≤ R) (hN : ∀ a ∈ N, ‖z₀ - a‖ < R) (hF : ∀ a ∈ F, 4 * R ≤ ‖z₀ - a‖)
    (hw : w ∈ closedBall z₀ (3 * R)) {n i : ℕ} (hi : i ≤ n) :
    ‖iteratedFDeriv ℝ i
        (fun v ↦ (F.map fun a ↦ z₀ - a).prod⁻¹ * ((N + F).map fun a ↦ v - a).prod) w‖ ≤
      n ! * (5 * R) ^ Multiset.card (N + F) := by
  set c₀ := (F.map fun a ↦ z₀ - a).prod with hc₀_def
  have hR₀ : 0 < R := by linarith
  have hc₀ : 0 < ‖c₀‖ :=
    norm_pos_iff.2 (prod_sub_ne_zero_of_mem_ball hF (mem_ball_self (by linarith)))
  have hGd : Differentiable ℂ fun v ↦ c₀⁻¹ * ((N + F).map fun a ↦ v - a).prod :=
    (differentiable_prod_sub (N + F)).const_mul _
  -- The bound on the closed disc of radius `4 R`.
  have hGb (v : ℂ) (hv : v ∈ closedBall z₀ (4 * R)) :
      ‖c₀⁻¹ * ((N + F).map fun a ↦ v - a).prod‖ ≤ (5 * R) ^ Multiset.card (N + F) := by
    have hv' : ‖v - z₀‖ ≤ 4 * R := by rw [← dist_eq_norm]; exact mem_closedBall.1 hv
    have hNb : ‖(N.map fun a ↦ v - a).prod‖ ≤ (5 * R) ^ Multiset.card N :=
      N.norm_prod_map_le_pow_card (fun a ↦ v - a) fun a ha ↦ by
        have := norm_sub_le_norm_sub_add_norm_sub v z₀ a
        linarith [hN a ha]
    have hFb : ‖(F.map fun a ↦ v - a).prod‖ ≤ 2 ^ Multiset.card F * ‖c₀‖ := by
      rw [hc₀_def, Multiset.norm_prod, Multiset.map_map, Multiset.norm_prod, Multiset.map_map]
      refine Multiset.prod_map_le_pow_mul_prod_map (fun a _ ↦ norm_nonneg _) fun a ha ↦ ?_
      have := norm_sub_le_norm_sub_add_norm_sub v z₀ a
      simp only [Function.comp_apply]
      linarith [hF a ha]
    have h2 : (2 : ℝ) ^ Multiset.card F ≤ (5 * R) ^ Multiset.card F :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    rw [norm_mul, norm_inv, Multiset.map_add, Multiset.prod_add, norm_mul, Multiset.card_add,
      pow_add, inv_mul_le_iff₀ hc₀]
    calc ‖(N.map fun a ↦ v - a).prod‖ * ‖(F.map fun a ↦ v - a).prod‖
        ≤ (5 * R) ^ Multiset.card N * (2 ^ Multiset.card F * ‖c₀‖) :=
          mul_le_mul hNb hFb (norm_nonneg _) (by positivity)
      _ ≤ (5 * R) ^ Multiset.card N * ((5 * R) ^ Multiset.card F * ‖c₀‖) := by gcongr
      _ = _ := by ring
  -- Cauchy's estimates on the circles of radius `R` about the points of the smaller disc.
  rw [← (hGd.contDiff (n := i)).contDiffAt.restrictScalars_iteratedFDeriv (𝕜 := ℝ),
    Function.comp_apply, ContinuousMultilinearMap.norm_restrictScalars,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i hR₀ hGd.diffContOnCl
    fun v hv ↦ hGb v ?_).trans ?_
  · rw [mem_closedBall]
    linarith [dist_triangle v w z₀, mem_sphere.1 hv, mem_closedBall.1 hw]
  · rw [div_le_iff₀ (by positivity)]
    calc (i ! : ℝ) * (5 * R) ^ Multiset.card (N + F) ≤ n ! * (5 * R) ^ Multiset.card (N + F) := by
          gcongr
      _ ≤ n ! * (5 * R) ^ Multiset.card (N + F) * R ^ i :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR)

/-- **The recentred amplitude is bounded.** Under the hypotheses of `abs_add_log_norm_prod_sub_le`,
on the closed disc of radius `3 R` about `z₀` the amplitude shifted by `log |c₀|`,
`c₀ = ∏_{a ∈ F} (z₀ - a)`, is bounded: it differs from the absorbed amplitude
`u + log |∏_{a ∈ F} (w - a)|` by at most `card F · log 4`
(`TauCeti.abs_log_norm_prod_sub_sub_log_norm_prod_sub_le`). -/
private theorem abs_add_log_norm_prod_center_sub_le {N F : Multiset ℂ} {u : ℂ → ℝ}
    (hu : ContDiff ℝ ∞ u)
    (hΔ : ∀ z, Δ u z =
      (Real.exp (2 * u z) * ‖((N + F).map fun a ↦ z - a).prod‖ ^ 2 - 1) / 8)
    (hbc : Tendsto (fun z ↦ u z + Multiset.card (N + F) * Real.log ‖z‖) (cocompact ℂ) (𝓝 0))
    (hle : ∀ z, Real.exp (2 * u z) * ‖((N + F).map fun a ↦ z - a).prod‖ ^ 2 ≤ 1)
    {z₀ : ℂ} {R : ℝ} (hR : 1 ≤ R) (hN : ∀ a ∈ N, ‖z₀ - a‖ < R)
    (hF : ∀ a ∈ F, 4 * R ≤ ‖z₀ - a‖) {w : ℂ} (hw : w ∈ closedBall z₀ (3 * R)) :
    |u w + Real.log ‖(F.map fun a ↦ z₀ - a).prod‖| ≤
      amplitudeBound (Multiset.card (N + F)) R + Multiset.card (N + F) * Real.log 4 := by
  have h₁ := abs_add_log_norm_prod_sub_le hu hΔ hbc hle hR hN hF hw
  have h₂ := abs_log_norm_prod_sub_sub_log_norm_prod_sub_le hF hw
  have h₃ : (Multiset.card F : ℝ) * Real.log 4 ≤ Multiset.card (N + F) * Real.log 4 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Multiset.card_le_card (Multiset.le_add_left F N))
      (Real.log_nonneg (by norm_num))
  rw [amplitudeBound]
  have heq : u w + Real.log ‖(F.map fun a ↦ z₀ - a).prod‖ =
      (u w + Real.log ‖(F.map fun a ↦ w - a).prod‖) -
        (Real.log ‖(F.map fun a ↦ w - a).prod‖ - Real.log ‖(F.map fun a ↦ z₀ - a).prod‖) := by
    ring
  rw [heq]
  exact (abs_sub _ _).trans (by linarith)

/-- Renormalizing by a nonzero constant `c`: `exp r · v = (c / |c|) (exp (r + log |c|) (c⁻¹ v))`. -/
private theorem exp_mul_eq_smul_exp_add_log_norm_smul {c : ℂ} (hc : c ≠ 0) (r : ℝ) (v : ℂ) :
    (Real.exp r : ℂ) * v = (c / ‖c‖) • (Real.exp (r + Real.log ‖c‖) • (c⁻¹ * v)) := by
  have hc' : (‖c‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc)
  simp only [Real.exp_add, Real.exp_log (norm_pos_iff.2 hc), smul_eq_mul, real_smul, ofReal_mul]
  field_simp

/-- **The section in the amplitude gauge at a point.** For a degree `m`, an order `n` and a radius
`R ≥ 1` there is a constant `B ≥ 0` with the following property. Let `u` solve the regularized
scalar equation `Δ u = (exp (2 u) |f|² - 1) / 8`, `f(w) = ∏_{a ∈ D} (w - a)`, `card D = m`, with
`u + m log |z| → 0` at infinity and `exp (2 u) |f|² ≤ 1`. If no point of `D` lies in the annulus
`R ≤ |z₀ - a| < 4 R`, then the derivative of order `n` of the section `exp u · f` at `z₀` is at
most `B`.

Let `F` be the points of `D` at distance at least `4 R` from `z₀` and `c₀ = ∏_{a ∈ F} (z₀ - a)`.
Then `exp u · f = (c₀ / |c₀|) exp V · G` with `V = u + log |c₀|` and the polynomial `G = f / c₀`.
On the closed disc of radius `4 R`, `|G| ≤ (5 R) ^ m`, so Cauchy's estimates bound the derivatives
of `G` on the disc of radius `3 R`. There `V` differs from the absorbed amplitude
`u + log |∏_{a ∈ F} (w - a)|` by at most `m log 4`, so it is bounded, and it solves
`Δ V = (exp (2 V) |G|² - 1) / 8`, so the bootstrap bounds its derivatives at `z₀`. -/
private theorem exists_norm_iteratedFDeriv_exp_mul_prod_sub_le_of_annulus (m n : ℕ) {R : ℝ}
    (hR : 1 ≤ R) :
    ∃ B, 0 ≤ B ∧ ∀ (D : Multiset ℂ) (u : ℂ → ℝ) (z₀ : ℂ), Multiset.card D = m →
      ContDiff ℝ ∞ u →
      (∀ z, Δ u z = (Real.exp (2 * u z) * ‖(D.map fun a ↦ z - a).prod‖ ^ 2 - 1) / 8) →
      Tendsto (fun z ↦ u z + Multiset.card D * Real.log ‖z‖) (cocompact ℂ) (𝓝 0) →
      (∀ z, Real.exp (2 * u z) * ‖(D.map fun a ↦ z - a).prod‖ ^ 2 ≤ 1) →
      (∀ a ∈ D, ¬(R ≤ ‖z₀ - a‖ ∧ ‖z₀ - a‖ < 4 * R)) →
      ‖iteratedFDeriv ℝ n (fun w ↦ (Real.exp (u w) : ℂ) * (D.map fun a ↦ w - a).prod) z₀‖ ≤ B := by
  have hR₀ : 0 < R := by linarith
  set BG : ℝ := n ! * (5 * R) ^ m
  set ε : ℝ := amplitudeBound m R + m * Real.log 4
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_le_of_laplacian_eq n hR₀ ε (2 ^ n * (BG * BG))
  refine ⟨2 ^ n * (n ! * Real.exp ε * max 1 C ^ (n + 1)) * BG, by positivity,
    fun D u z₀ hm hu hΔ hbc hle hann ↦ ?_⟩
  -- Split the zeros into the near ones, within `R` of `z₀`, and the far ones, beyond `4 R`.
  obtain ⟨N, F, rfl, hN, hF⟩ := exists_eq_add_of_annulus hann
  subst hm
  set c₀ : ℂ := (F.map fun a ↦ z₀ - a).prod
  have hc₀ : 0 < ‖c₀‖ :=
    norm_pos_iff.2 (prod_sub_ne_zero_of_mem_ball hF (mem_ball_self (by linarith)))
  set V : ℂ → ℝ := u + fun _ ↦ Real.log ‖c₀‖ with hV_def
  set G : ℂ → ℂ := fun w ↦ c₀⁻¹ * ((N + F).map fun a ↦ w - a).prod with hG_def
  have hGs : ContDiff ℝ ∞ G :=
    (((differentiable_prod_sub (N + F)).const_mul _).contDiff (n := ∞)).restrict_scalars ℝ
  have hVs : ContDiff ℝ ∞ V := hu.add contDiff_const
  have hz₀ : z₀ ∈ closedBall z₀ (3 * R) := mem_closedBall_self (by linarith)
  have hGb (i : ℕ) (hi : i ≤ n) (w : ℂ) (hw : w ∈ closedBall z₀ (3 * R)) :
      ‖iteratedFDeriv ℝ i G w‖ ≤ BG := norm_iteratedFDeriv_inv_mul_prod_sub_le hR hN hF hw hi
  -- `V` solves the regularized equation for `G`, and the bootstrap bounds its derivatives.
  have hΔV (w : ℂ) (_ : w ∈ ball z₀ (4 * R)) :
      Δ V w = (Real.exp (2 * V w) * ‖G w‖ ^ 2 - 1) / 8 := by
    rw [hV_def, (hu.contDiffAt.of_le (by simp)).laplacian_add contDiffAt_const, laplacian_const,
      Pi.add_apply, Pi.zero_apply, add_zero, hΔ]
    simp only [hG_def, norm_mul, norm_inv]
    rw [mul_add, Real.exp_add, two_mul (Real.log _), Real.exp_add, Real.exp_log hc₀]
    field_simp
  have hPb (i : ℕ) (hi : i ≤ n) (w : ℂ) (hw : w ∈ closedBall z₀ (3 * R)) :
      ‖iteratedFDeriv ℝ i (fun w ↦ ‖G w‖ ^ 2) w‖ ≤ 2 ^ n * (BG * BG) := by
    rw [show (fun w ↦ ‖G w‖ ^ 2) = fun w ↦ innerSL ℝ (G w) (G w) from
      funext fun w ↦ by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]]
    exact ((innerSL ℝ).norm_iteratedFDeriv_le_two_pow_mul_of_bilinear (norm_innerSL_le ℝ)
      (hGs.of_le (by simp)) (hGs.of_le (by simp)) (fun p hp ↦ hGb p hp w hw)
      (fun p hp ↦ hGb p hp w hw) hi).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi) (by positivity))
  have hVε (w : ℂ) (hw : w ∈ closedBall z₀ (3 * R)) : |V w| ≤ ε :=
    abs_add_log_norm_prod_center_sub_le hu hΔ hbc hle hR hN hF hw
  have hCz := hC V (fun w ↦ ‖G w‖ ^ 2) z₀ (fun w _ ↦ hVs.contDiffAt)
    (fun w _ ↦ (hGs.norm_sq ℝ).contDiffAt) hΔV hVε hPb
  -- `exp u · f = (c₀ / |c₀|) • (exp V • G)`, and the Leibniz rule for `exp V • G`.
  have heq : (fun w ↦ (Real.exp (u w) : ℂ) * ((N + F).map fun a ↦ w - a).prod) =
      fun w ↦ (c₀ / ‖c₀‖) • (Real.exp (V w) • G w) :=
    funext fun w ↦ exp_mul_eq_smul_exp_add_log_norm_smul (norm_pos_iff.1 hc₀) _ _
  have hE : ContDiff ℝ n fun w ↦ Real.exp (V w) := (Real.contDiff_exp.comp hVs).of_le (by simp)
  have hGn : ContDiff ℝ n G := hGs.of_le (by simp)
  rw [heq, iteratedFDeriv_const_smul_apply' (f := fun w ↦ Real.exp (V w) • G w)
    (hE.smul hGn).contDiffAt, norm_smul, norm_div, norm_real, norm_norm, div_self hc₀.ne', one_mul]
  exact norm_iteratedFDeriv_smul_le_of_uniform_bounds isOpen_univ (Set.mem_univ z₀)
    hE.contDiffOn hGn.contDiffOn
    (norm_iteratedFDeriv_exp_le (hVs.contDiffAt.of_le (by simp)) (hVε z₀ hz₀) fun i hi ↦
      hCz i hi z₀ (mem_closedBall_self (by positivity)))
    (fun i hi ↦ hGb i hi z₀ hz₀) n le_rfl

/-- **Uniform bounds on the section in the amplitude gauge.** For every degree `m` there are
constants `K n ≥ 0`, one for each order `n`, such that every smooth plane vortex `x` with the
degree-`m` end framing has a smooth framed gauge transform whose section `α` satisfies
`‖Dⁿ α‖ ≤ K n` on the whole plane, for every order `n` at once. The gauge is the one in which
`α = exp u · ∏_{a ∈ D} (w - a)` (`TauCeti.Vortex.exists_framedGaugeGroup_smul_amplitudeField_eq`).
Unlike `|α|²`, the section depends on the gauge, and in a general framed gauge its derivatives are
not bounded uniformly. -/
theorem exists_framedGaugeGroup_norm_iteratedFDeriv_sectionValue_le (m : ℕ) :
    ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧ ∀ x : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      ∃ g ∈ framedGaugeGroup, ∀ n z,
        ‖iteratedFDeriv ℝ n (sectionValue (gaugeTransform g x)) z‖ ≤ K n := by
  have h (k n : ℕ) := exists_norm_iteratedFDeriv_exp_mul_prod_sub_le_of_annulus m n
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) : (1 : ℝ) ≤ 4 ^ k)
  choose B hB₀ hB using h
  refine ⟨fun n ↦ ∑ k ∈ Finset.range (m + 1), B k n,
    fun n ↦ Finset.sum_nonneg fun k _ ↦ hB₀ k n, fun x hx hsol hframe ↦ ?_⟩
  obtain ⟨D, u, rfl, hu, hΔ, hbc, hle, -, -, g, hg⟩ := exists_amplitude_of_framed hx hsol hframe
  refine ⟨(g⁻¹ : framedGaugeGroup), (g⁻¹ : framedGaugeGroup).property, fun n z ↦ ?_⟩
  have hsec : sectionValue (gaugeTransform (g⁻¹ : framedGaugeGroup) x) =
      fun w ↦ (Real.exp (u w) : ℂ) * (D.map fun a ↦ w - a).prod := by
    rw [← framedGaugeGroup_smul, ← hg, inv_smul_smul]
    exact funext fun w ↦ sectionValue_amplitudeField _ _ w
  obtain ⟨k, hk, hann⟩ := exists_le_card_forall_not_annulus D z
  rw [hsec]
  exact (hB k n D u z rfl hu hΔ hbc hle hann).trans (Finset.single_le_sum (f := fun j ↦ B j n)
    (fun j _ ↦ hB₀ j n) (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))

end TauCeti.Vortex
