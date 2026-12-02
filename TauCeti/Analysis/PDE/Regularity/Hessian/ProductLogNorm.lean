/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Projection
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Bounded data do not give `C^{1,1}` solutions of Poisson's equation

The Calderón–Zygmund estimate bounds `D²u` in `Lᵖ` by `Δu` for `1 < p < ∞`, and a bounded
Laplacian gives `W^{2,p}` regularity for every finite `p`, but not `p = ∞`: a bounded `Δu` does not
make `D²u` bounded. This file exhibits one bounded function `f` such that Poisson's equation
`Δv = f` has no solution with Lipschitz gradient on any neighbourhood of the origin.

Let `E` be a finite-dimensional real inner product space and let `e₀, e₁` be orthonormal, so that
`n = dim E ≥ 2`. The function

`u(x) = ⟪e₀, x⟫ ⟪e₁, x⟫ log ‖x‖` (`TauCeti.PDE.productLogNorm`)

is smooth away from the origin (`TauCeti.PDE.contDiffAt_productLogNorm`) and continuous everywhere,
with `|u(x)| ≤ ‖x‖ + ‖x‖³` (`TauCeti.PDE.abs_productLogNorm_le`). Since the quadratic factor
`h(x) = ⟪e₀, x⟫ ⟪e₁, x⟫` is harmonic and homogeneous of degree `2`, and
`Δ log ‖x‖ = (n - 2) / ‖x‖²`, its Laplacian away from the origin is

`Δu(x) = (n + 2) ⟪e₀, x⟫ ⟪e₁, x⟫ / ‖x‖²` (`TauCeti.PDE.laplacian_productLogNorm`).

This is the function `f = TauCeti.PDE.laplacianProductLogNorm e`, with the value `0` at the origin.
It is bounded, `|f| ≤ (n + 2) / 2` (`TauCeti.PDE.abs_laplacianProductLogNorm_le`); being
homogeneous of degree `0` and not constant, it is discontinuous at the origin. The equation
`Δu = f` also holds across the origin, in the sense of distributions
(`TauCeti.PDE.integral_laplacian_smul_productLogNorm`).

The gradient of `u` is not Lipschitz near the origin
(`TauCeti.PDE.not_lipschitzOnWith_fderiv_productLogNorm`): `∂u/∂e₀ (t e₁) = t log |t|`, so the
gradients at `t e₁` and `-t e₁` differ by `2 t |log t|` in the direction `e₀`, while the points are
`2 t` apart. Any distributional solution `v` of `Δv = f` near the origin differs from
`u` by a weakly harmonic function, which is smooth by Weyl's lemma, so `v` cannot have a Lipschitz
gradient near the origin either
(`TauCeti.PDE.not_exists_lipschitzOnWith_fderiv_of_integral_laplacian_smul_eq`).

So the `W^{2,p}` theory of strong solutions stops short of `p = ∞` for a single datum, not only in
the failure of a uniform estimate
(`TauCeti.not_exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_laplacian_add_eLpNorm_top`). It is the
counterpart one derivative lower of the failure of the Schauder theory for continuous data
(`TauCeti.PDE.not_exists_contDiffOn_laplacian_eq_laplacianQuadraticSqrtNegLog`).

## The distributional Laplacian across the origin

The approximants `uₜ(x) = h(x) G(‖x‖² + t)`, `t > 0`, with `G(s) = log s / 2`, are smooth on all of
`E`, and `u₀ = u`. Since `Δh = 0` and `⟪∇h, x⟫ = 2h`,

`Δuₜ(x) = h(x) (4 ‖x‖² G''(s) + (2n + 8) G'(s)) = h(x) ((n + 4) / s - 2 ‖x‖² / s²)`,
`s = ‖x‖² + t`,

and since `|h(x)| ≤ ‖x‖² / 2 ≤ s / 2`, this is bounded by `(n + 6) / 2` uniformly in `t` and `x`.
Green's identity for `uₜ` and dominated convergence as `t → 0` give `∫ Δφ u = ∫ φ f` for every test
function `φ`.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Chapter 9 (the `Lᵖ` theory of strong solutions and its endpoints).
-/

public section

noncomputable section

namespace TauCeti.PDE

open InnerProductSpace MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped Laplacian Gradient Distributions NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The radial profile `G(s) = log s / 2` -/

/-- The radial profile `G(s) = log s / 2`, so that `log ‖x‖ = G (‖x‖²)`. -/
private def G (s : ℝ) : ℝ := Real.log s / 2

private theorem G_sq (r : ℝ) : G (r ^ 2) = Real.log r := by
  simp only [G, Real.log_pow]
  push_cast
  ring

private theorem hasDerivAt_G {s : ℝ} (hs : s ≠ 0) : HasDerivAt G (1 / (2 * s)) s :=
  ((Real.hasDerivAt_log hs).div_const 2).congr_deriv (by field_simp)

private theorem deriv_G (s : ℝ) : deriv G s = 1 / (2 * s) := by
  unfold G
  rw [deriv_div_const, Real.deriv_log]
  ring

private theorem deriv_deriv_G (s : ℝ) : deriv (deriv G) s = -1 / (2 * s ^ 2) := by
  have : deriv G = fun s : ℝ ↦ s⁻¹ / 2 := by
    funext s
    rw [deriv_G]
    ring
  rw [this, deriv_div_const, deriv_inv]
  ring

private theorem contDiffAt_G {n : WithTop ℕ∞} {s : ℝ} (hs : s ≠ 0) : ContDiffAt ℝ n G s :=
  (Real.contDiffAt_log.2 hs).div_const 2

/-! ### The harmonic quadratic factor -/

/-- The harmonic quadratic polynomial `⟪e₀, x⟫ ⟪e₁, x⟫`. -/
private def cross (e : Fin 2 → E) (x : E) : ℝ := ⟪e 0, x⟫_ℝ * ⟪e 1, x⟫_ℝ

private theorem contDiff_cross {n : WithTop ℕ∞} (e : Fin 2 → E) : ContDiff ℝ n (cross e) :=
  (innerSL ℝ (e 0)).contDiff.mul (innerSL ℝ (e 1)).contDiff

private theorem hasFDerivAt_cross (e : Fin 2 → E) (x : E) : HasFDerivAt (cross e)
    (⟪e 0, x⟫_ℝ • innerSL ℝ (e 1) + ⟪e 1, x⟫_ℝ • innerSL ℝ (e 0)) x :=
  (innerSL ℝ (e 0)).hasFDerivAt.mul (innerSL ℝ (e 1)).hasFDerivAt

/-- Euler's identity for the homogeneous quadratic `cross e`. -/
private theorem fderiv_cross_self (e : Fin 2 → E) (x : E) :
    fderiv ℝ (cross e) x x = 2 * cross e x := by
  rw [(hasFDerivAt_cross e x).fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, cross]
  ring

private theorem abs_cross_le {e : Fin 2 → E} (he : Orthonormal ℝ e) (x : E) :
    |cross e x| ≤ ‖x‖ ^ 2 / 2 := by
  have := he.sum_inner_products_le (s := Finset.univ) (x := x)
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at this
  rw [cross, abs_le]
  constructor <;> nlinarith [sq_nonneg (⟪e 0, x⟫_ℝ + ⟪e 1, x⟫_ℝ),
    sq_nonneg (⟪e 0, x⟫_ℝ - ⟪e 1, x⟫_ℝ)]

@[simp]
private theorem cross_zero (e : Fin 2 → E) : cross e 0 = 0 := by
  simp [cross]

/-! ### The function and its Laplacian -/

/-- The function `u(x) = ⟪e₀, x⟫ ⟪e₁, x⟫ log ‖x‖`. For orthonormal `e₀, e₁` it is smooth away from
the origin and continuous everywhere, its Laplacian `TauCeti.PDE.laplacianProductLogNorm e` is
bounded, but its gradient is not Lipschitz near the origin. -/
def productLogNorm (e : Fin 2 → E) (x : E) : ℝ :=
  ⟪e 0, x⟫_ℝ * ⟪e 1, x⟫_ℝ * Real.log ‖x‖

theorem productLogNorm_apply (e : Fin 2 → E) (x : E) :
    productLogNorm e x = ⟪e 0, x⟫_ℝ * ⟪e 1, x⟫_ℝ * Real.log ‖x‖ :=
  (rfl)

@[simp]
theorem productLogNorm_zero (e : Fin 2 → E) : productLogNorm e 0 = 0 := by
  simp [productLogNorm]

/-- The Laplacian of `TauCeti.PDE.productLogNorm e` away from the origin,
`(n + 2) ⟪e₀, x⟫ ⟪e₁, x⟫ / ‖x‖²` with `n = dim E`. The formula takes the value `0` at the origin. -/
def laplacianProductLogNorm (e : Fin 2 → E) (x : E) : ℝ :=
  (Module.finrank ℝ E + 2) * (⟪e 0, x⟫_ℝ * ⟪e 1, x⟫_ℝ) / ‖x‖ ^ 2

theorem laplacianProductLogNorm_apply (e : Fin 2 → E) (x : E) :
    laplacianProductLogNorm e x =
      (Module.finrank ℝ E + 2) * (⟪e 0, x⟫_ℝ * ⟪e 1, x⟫_ℝ) / ‖x‖ ^ 2 :=
  (rfl)

@[simp]
theorem laplacianProductLogNorm_zero (e : Fin 2 → E) : laplacianProductLogNorm e 0 = 0 := by
  simp [laplacianProductLogNorm]

/-- The datum `f = TauCeti.PDE.laplacianProductLogNorm e` is bounded: `|f| ≤ (n + 2) / 2`. -/
theorem abs_laplacianProductLogNorm_le {e : Fin 2 → E} (he : Orthonormal ℝ e) (x : E) :
    |laplacianProductLogNorm e x| ≤ (Module.finrank ℝ E + 2) / 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [laplacianProductLogNorm_zero, abs_zero]
    positivity
  have hr : 0 < ‖x‖ ^ 2 := by
    have := norm_pos_iff.2 hx
    positivity
  have hc := abs_cross_le he x
  rw [cross] at hc
  rw [laplacianProductLogNorm, abs_div, abs_mul, abs_of_pos hr, abs_of_pos (by positivity),
    div_le_iff₀ hr]
  calc (Module.finrank ℝ E + 2 : ℝ) * |⟪e 0, x⟫_ℝ * ⟪e 1, x⟫_ℝ|
      ≤ (Module.finrank ℝ E + 2) * (‖x‖ ^ 2 / 2) := by gcongr
    _ = _ := by ring

/-- The approximants `uₜ(x) = h(x) G(‖x‖² + t)`; `u₀` is `TauCeti.PDE.productLogNorm e`. -/
private def approx (e : Fin 2 → E) (t : ℝ) (x : E) : ℝ := cross e x * G (‖x‖ ^ 2 + t)

private theorem approx_zero (e : Fin 2 → E) : approx e 0 = productLogNorm e := by
  funext x
  simp [approx, productLogNorm, cross, G_sq]

/-- The explicit Laplacian of the approximant `uₜ`. -/
private def approxLaplacian (e : Fin 2 → E) (t : ℝ) (x : E) : ℝ :=
  cross e x * ((Module.finrank ℝ E + 4) / (‖x‖ ^ 2 + t) - 2 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + t) ^ 2)

private theorem approxLaplacian_zero (e : Fin 2 → E) :
    approxLaplacian e 0 = laplacianProductLogNorm e := by
  funext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp [approxLaplacian]
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  simp only [approxLaplacian, laplacianProductLogNorm, cross, add_zero]
  field_simp
  ring

private theorem contDiffAt_approx {n : WithTop ℕ∞} (e : Fin 2 → E) {t : ℝ} {x : E}
    (hs : 0 < ‖x‖ ^ 2 + t) : ContDiffAt ℝ n (approx e t) x := by
  have hq : ContDiffAt ℝ n (fun y : E ↦ ‖y‖ ^ 2 + t) x :=
    ((contDiff_norm_sq ℝ).add contDiff_const).contDiffAt
  have hG : ContDiffAt ℝ n (G ∘ fun y : E ↦ ‖y‖ ^ 2 + t) x := (contDiffAt_G hs.ne').comp x hq
  exact (contDiff_cross e).contDiffAt.mul hG

private theorem contDiff_approx {n : WithTop ℕ∞} (e : Fin 2 → E) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ n (approx e t) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_approx e (by positivity)

/-- `u` is smooth away from the origin. -/
theorem contDiffAt_productLogNorm {n : WithTop ℕ∞} (e : Fin 2 → E) {x : E} (hx0 : x ≠ 0) :
    ContDiffAt ℝ n (productLogNorm e) x := by
  rw [← approx_zero]
  have := norm_pos_iff.2 hx0
  exact contDiffAt_approx e (by positivity)

/-! ### Continuity -/

/-- `u` is small at the origin: `|u(x)| ≤ ‖e₀‖ ‖e₁‖ (‖x‖ + ‖x‖³)`. -/
theorem abs_productLogNorm_le (e : Fin 2 → E) (x : E) :
    |productLogNorm e x| ≤ ‖e 0‖ * ‖e 1‖ * (‖x‖ + ‖x‖ ^ 3) := by
  have h0 := abs_real_inner_le_norm (e 0) x
  have h1 := abs_real_inner_le_norm (e 1) x
  have hl := Real.abs_mul_log_le_one_add_sq ‖x‖
  rw [productLogNorm, abs_mul, abs_mul]
  calc |⟪e 0, x⟫_ℝ| * |⟪e 1, x⟫_ℝ| * |Real.log ‖x‖|
      ≤ ‖e 0‖ * ‖x‖ * (‖e 1‖ * ‖x‖) * |Real.log ‖x‖| := by gcongr
    _ = ‖e 0‖ * ‖e 1‖ * ‖x‖ * |‖x‖ * Real.log ‖x‖| := by
        rw [abs_mul, abs_of_nonneg (norm_nonneg x)]
        ring
    _ ≤ ‖e 0‖ * ‖e 1‖ * ‖x‖ * (1 + ‖x‖ ^ 2) := by gcongr
    _ = ‖e 0‖ * ‖e 1‖ * (‖x‖ + ‖x‖ ^ 3) := by ring

/-- `u` is continuous, also at the origin, where `|u(x)| ≤ ‖e₀‖ ‖e₁‖ (‖x‖ + ‖x‖³)`. -/
theorem continuous_productLogNorm (e : Fin 2 → E) : Continuous (productLogNorm e) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt, productLogNorm_zero, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ abs_productLogNorm_le e y) ?_
    have hc : Continuous fun y : E ↦ ‖e 0‖ * ‖e 1‖ * (‖y‖ + ‖y‖ ^ 3) := by fun_prop
    simpa using hc.tendsto (0 : E)
  · exact (contDiffAt_productLogNorm (n := 0) e hx).continuousAt

/-! ### The gradient is not Lipschitz at the origin -/

/-- On the line through `e₁`, the derivative of `u` in the direction `e₀` is
`∂u/∂e₀ (t e₁) = t log |t|`. -/
private theorem fderiv_productLogNorm_smul_apply {e : Fin 2 → E} (he : Orthonormal ℝ e) {t : ℝ}
    (ht : t ≠ 0) : fderiv ℝ (productLogNorm e) (t • e 1) (e 0) = t * Real.log |t| := by
  have h01 : ⟪e 0, e 1⟫_ℝ = 0 := he.2 (by decide)
  have h10 : ⟪e 1, e 0⟫_ℝ = 0 := he.2 (by decide)
  have hnorm : ‖t • e 1‖ = |t| := by rw [norm_smul, he.1 1, Real.norm_eq_abs, mul_one]
  have hs : ‖t • e 1‖ ^ 2 + 0 ≠ 0 := by
    rw [hnorm, add_zero]
    positivity
  have hq : DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ 2 + 0) (t • e 1) :=
    ((contDiff_norm_sq ℝ (n := 1)).add contDiff_const).differentiable one_ne_zero _
  have hG : DifferentiableAt ℝ (G ∘ fun y : E ↦ ‖y‖ ^ 2 + 0) (t • e 1) :=
    ((contDiffAt_G (n := 1) hs).differentiableAt one_ne_zero).comp (t • e 1) hq
  have hd : HasFDerivAt (approx e 0) _ (t • e 1) :=
    (hasFDerivAt_cross e (t • e 1)).mul hG.hasFDerivAt
  rw [← approx_zero, hd.fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, cross, inner_smul_right, h01, h10, real_inner_self_eq_norm_sq, he.1 0, he.1 1,
    hnorm, add_zero, G_sq]
  ring

/-- **The gradient of `u` is not Lipschitz near the origin**: on no neighbourhood `U` of the
origin is `fderiv ℝ (TauCeti.PDE.productLogNorm e)` Lipschitz. Indeed `∂u/∂e₀ (±t e₁) = ±t log t`
for `t > 0`, so the gradients at the points `±t e₁`, which are `2t` apart, differ by at least
`2 t |log t|`. -/
theorem not_lipschitzOnWith_fderiv_productLogNorm {e : Fin 2 → E} (he : Orthonormal ℝ e)
    {U : Set E} (hU : U ∈ 𝓝 (0 : E)) (K : ℝ≥0) :
    ¬ LipschitzOnWith K (fderiv ℝ (productLogNorm e)) U := by
  intro hL
  -- The points `±t e₁` lie in `U` for small `t`, and `log t < -K` for small `t > 0`.
  have hplus : ∀ᶠ t in 𝓝 (0 : ℝ), t • e 1 ∈ U :=
    (Continuous.tendsto' (f := fun t : ℝ ↦ t • e 1) (by fun_prop) 0 0 (by simp)).eventually hU
  have hminus : ∀ᶠ t in 𝓝 (0 : ℝ), (-t) • e 1 ∈ U :=
    (Continuous.tendsto' (f := fun t : ℝ ↦ (-t) • e 1) (by fun_prop) 0 0 (by simp)).eventually hU
  obtain ⟨t, ⟨htU, htU'⟩, hlog : Real.log t < -(K : ℝ), ht0 : 0 < t⟩ :=
    (((hplus.and hminus).filter_mono nhdsWithin_le_nhds).and
      ((Real.tendsto_log_nhdsGT_zero.eventually_lt_atBot (-(K : ℝ))).and
        self_mem_nhdsWithin)).exists
  -- The Lipschitz bound, tested in the direction `e₀`.
  have hb := hL.dist_le_mul _ htU _ htU'
  rw [dist_eq_norm, dist_eq_norm, ← sub_smul, sub_neg_eq_add, norm_smul, he.1 1, mul_one,
    Real.norm_eq_abs, abs_of_pos (by linarith)] at hb
  have happ := (fderiv ℝ (productLogNorm e) (t • e 1) -
    fderiv ℝ (productLogNorm e) ((-t) • e 1)).le_opNorm (e 0)
  rw [sub_apply, fderiv_productLogNorm_smul_apply he ht0.ne',
    fderiv_productLogNorm_smul_apply he (neg_ne_zero.2 ht0.ne'), he.1 0, mul_one, abs_neg,
    abs_of_pos ht0, Real.norm_eq_abs] at happ
  have h2 : 2 * t * -Real.log t ≤ K * (t + t) := by
    have hneg : Real.log t < 0 := by linarith [NNReal.coe_nonneg K]
    have : |t * Real.log t - -t * Real.log t| = 2 * t * -Real.log t := by
      rw [abs_of_nonpos (by nlinarith)]
      ring
    linarith [happ, hb, this]
  nlinarith [NNReal.coe_nonneg K]

/-! ### Bounds on the approximants -/

/-- The approximants are dominated, for `0 ≤ t ≤ 1`, by `(1 + (‖x‖² + 1)²) / 4`. -/
private theorem abs_approx_le {e : Fin 2 → E} (he : Orthonormal ℝ e) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (x : E) : |approx e t x| ≤ (1 + (‖x‖ ^ 2 + 1) ^ 2) / 4 := by
  set s := ‖x‖ ^ 2 + t
  have hs : 0 ≤ s := by positivity
  have hc : |cross e x| ≤ s / 2 := (abs_cross_le he x).trans (by simp only [s]; linarith)
  have hl := Real.abs_mul_log_le_one_add_sq s
  have hss : s ≤ ‖x‖ ^ 2 + 1 := by simp only [s]; linarith
  rw [approx, abs_mul, G, abs_div, abs_two]
  calc |cross e x| * (|Real.log s| / 2) ≤ s / 2 * (|Real.log s| / 2) := by gcongr
    _ = |s * Real.log s| / 4 := by
        rw [abs_mul, abs_of_nonneg hs]
        ring
    _ ≤ (1 + s ^ 2) / 4 := by gcongr
    _ ≤ (1 + (‖x‖ ^ 2 + 1) ^ 2) / 4 := by gcongr

/-- The Laplacians of the approximants are bounded by `(n + 6) / 2`, uniformly in `t ≥ 0`. -/
private theorem abs_approxLaplacian_le {e : Fin 2 → E} (he : Orthonormal ℝ e) {t : ℝ}
    (ht : 0 ≤ t) (x : E) : |approxLaplacian e t x| ≤ (Module.finrank ℝ E + 6) / 2 := by
  set s := ‖x‖ ^ 2 + t with hs_def
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  rcases (show 0 ≤ s by positivity).eq_or_lt with hs0 | hs0
  · have hx : x = 0 := by
      have : ‖x‖ ^ 2 = 0 := by linarith [sq_nonneg ‖x‖]
      simpa using this
    subst hx
    simp only [approxLaplacian, cross_zero, zero_mul, abs_zero]
    positivity
  have hA : |cross e x / s| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
    exact (abs_cross_le he x).trans (by simp only [s]; linarith)
  have hB0 : 0 ≤ ‖x‖ ^ 2 / s := by positivity
  have hB1 : ‖x‖ ^ 2 / s ≤ 1 := div_le_one_of_le₀ (by simp only [s]; linarith) hs0.le
  have heq : approxLaplacian e t x = cross e x / s * ((n + 4) - 2 * (‖x‖ ^ 2 / s)) := by
    simp only [approxLaplacian, n]
    rw [← hs_def]
    field_simp
  rw [heq, abs_mul]
  have hinner : |(n + 4) - 2 * (‖x‖ ^ 2 / s)| ≤ n + 6 := by
    rw [abs_le]
    constructor <;> linarith
  calc |cross e x / s| * |(n + 4) - 2 * (‖x‖ ^ 2 / s)| ≤ 1 / 2 * (n + 6) :=
        mul_le_mul hA hinner (abs_nonneg _) (by norm_num)
    _ = (n + 6) / 2 := by ring

/-- At a point `x ≠ 0` the approximants and their Laplacians are continuous in `t` at `t = 0`; at
the origin they vanish. -/
private theorem tendsto_approx {e : Fin 2 → E} (x : E) :
    Tendsto (fun t ↦ approx e t x) (𝓝 0) (𝓝 (approx e 0 x)) ∧
      Tendsto (fun t ↦ approxLaplacian e t x) (𝓝 0) (𝓝 (approxLaplacian e 0 x)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [approx, approxLaplacian]
  have hs : ‖x‖ ^ 2 + 0 ≠ 0 := by
    have := norm_pos_iff.2 hx
    positivity
  have hshift : ContinuousAt (fun t : ℝ ↦ ‖x‖ ^ 2 + t) 0 :=
    continuousAt_const.add continuousAt_id
  refine ⟨(continuousAt_const.mul
    ((contDiffAt_G (n := 0) hs).continuousAt.comp hshift)).tendsto, ?_⟩
  exact (continuousAt_const.mul ((continuousAt_const.div hshift hs).sub
    (continuousAt_const.div (hshift.pow 2) (pow_ne_zero 2 hs)))).tendsto

section Measurable

variable [MeasurableSpace E] [BorelSpace E]

private theorem measurable_approx (e : Fin 2 → E) (t : ℝ) : Measurable (approx e t) := by
  have hc : Measurable (cross e) := (contDiff_cross (n := 0) e).continuous.measurable
  unfold approx G
  fun_prop

private theorem measurable_approxLaplacian (e : Fin 2 → E) (t : ℝ) :
    Measurable (approxLaplacian e t) := by
  have hc : Measurable (cross e) := (contDiff_cross (n := 0) e).continuous.measurable
  unfold approxLaplacian
  fun_prop

end Measurable

/-! ### The Laplacian away from the origin -/

variable [FiniteDimensional ℝ E]

private theorem laplacian_cross {e : Fin 2 → E} (he : Orthonormal ℝ e) (x : E) :
    Δ (cross e) x = 0 := by
  -- Polarization: `⟪e₀, x⟫ ⟪e₁, x⟫ = (⟪e₀ + e₁, x⟫² - ⟪e₀ - e₁, x⟫²) / 4`.
  have h : cross e = (1 / 4 : ℝ) • fun y : E ↦ ⟪e 0 + e 1, y⟫_ℝ ^ 2 - ⟪e 0 - e 1, y⟫_ℝ ^ 2 := by
    funext y
    simp only [cross, Pi.smul_apply, smul_eq_mul, inner_add_left, inner_sub_left]
    ring
  have h01 : ⟪e 0, e 1⟫_ℝ = 0 := he.2 (by decide)
  rw [h, laplacian_smul _ ((contDiff_inner_sq _).sub (contDiff_inner_sq _)).contDiffAt,
    laplacian_inner_sq_sub_inner_sq, norm_add_sq_real, norm_sub_sq_real, h01]
  simp

/-- **The Laplacian of the approximant** `uₜ(x) = h(x) G(‖x‖² + t)`: since `h` is harmonic and
homogeneous of degree `2`, `Δuₜ = h (4 ‖x‖² G''(s) + (2n + 8) G'(s))` with `s = ‖x‖² + t`. -/
private theorem laplacian_approx {e : Fin 2 → E} (he : Orthonormal ℝ e) {t : ℝ} {x : E}
    (hs : 0 < ‖x‖ ^ 2 + t) : Δ (approx e t) x = approxLaplacian e t x := by
  -- The radial factor is `ρ (‖y‖²)` with `ρ (r) = G (r + t)`.
  set ρ : ℝ → ℝ := fun r ↦ G (r + t)
  have hρ : ContDiffAt ℝ 2 ρ (‖x‖ ^ 2) :=
    (contDiffAt_G hs.ne').comp (‖x‖ ^ 2) (contDiffAt_id.add contDiffAt_const)
  have hρ' : deriv ρ = fun r ↦ deriv G (r + t) := funext fun r ↦ deriv_comp_add_const G t r
  have hR : ContDiffAt ℝ 2 (fun y : E ↦ ρ (‖y‖ ^ 2)) x :=
    hρ.comp x (contDiff_norm_sq ℝ).contDiffAt
  have hRd : HasFDerivAt (fun y : E ↦ ρ (‖y‖ ^ 2)) (deriv ρ (‖x‖ ^ 2) • (2 : ℝ) • innerSL ℝ x)
      x := by
    have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    rw [← ofNat_smul_eq_nsmul ℝ 2] at hn
    exact (hρ.differentiableAt two_ne_zero).hasDerivAt.comp_hasFDerivAt x hn
  -- The cross term, by Euler's identity `⟪∇h, x⟫ = 2 h`.
  have hinner : ⟪∇ (cross e) x, ∇ (fun y : E ↦ ρ (‖y‖ ^ 2)) x⟫_ℝ =
      4 * deriv ρ (‖x‖ ^ 2) * cross e x := by
    rw [real_inner_comm, inner_gradient_left, hRd.fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm, inner_gradient_left, fderiv_cross_self]
    ring
  have happrox : approx e t = fun y ↦ cross e y * ρ (‖y‖ ^ 2) := rfl
  rw [happrox, (contDiff_cross e).contDiffAt.laplacian_fun_mul hR, hρ.laplacian_comp_norm_sq,
    hinner, laplacian_cross he, hρ', deriv_comp_add_const, deriv_deriv_G]
  simp only [deriv_G, approxLaplacian]
  field_simp
  ring

/-- **The Laplacian of `u`** away from the origin is `TauCeti.PDE.laplacianProductLogNorm e`. -/
theorem laplacian_productLogNorm {e : Fin 2 → E} (he : Orthonormal ℝ e) {x : E} (hx0 : x ≠ 0) :
    Δ (productLogNorm e) x = laplacianProductLogNorm e x := by
  have := norm_pos_iff.2 hx0
  rw [← approx_zero, laplacian_approx he (by positivity), approxLaplacian_zero]

/-! ### The distributional Laplacian across the origin -/

section Distribution

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- Dominated convergence for `∫ Δφ uₜ` as `t → 0⁺`. -/
private theorem tendsto_integral_laplacian_smul_approx {e : Fin 2 → E} (he : Orthonormal ℝ e)
    (φ : 𝓓(Ω, ℝ)) : Tendsto (fun t ↦ ∫ x, Δ (φ : E → ℝ) x • approx e t x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, Δ (φ : E → ℝ) x • productLogNorm e x ∂μ)) := by
  have hΔφc : Continuous (Δ (φ : E → ℝ)) := (φ.contDiff.of_le (by simp)).continuous_laplacian
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ ‖Δ (φ : E → ℝ) x‖ * ((1 + (‖x‖ ^ 2 + 1) ^ 2) / 4))
    (Eventually.of_forall fun t ↦
      (hΔφc.aestronglyMeasurable.smul (measurable_approx e t).aestronglyMeasurable))
    ?_ ?_ (Eventually.of_forall fun x ↦ ?_)
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    refine Eventually.of_forall fun x ↦ ?_
    rw [norm_smul, Real.norm_eq_abs (approx e t x)]
    gcongr
    exact abs_approx_le he ht.1.le ht.2.le x
  · exact (hΔφc.norm.mul (by fun_prop)).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.laplacian.norm.mul_right)
  · rw [← approx_zero]
    exact ((tendsto_approx x).1.mono_left nhdsWithin_le_nhds).const_smul _

omit [FiniteDimensional ℝ E] in
/-- Dominated convergence for `∫ φ Δuₜ` as `t → 0⁺`. -/
private theorem tendsto_integral_smul_approxLaplacian {e : Fin 2 → E} (he : Orthonormal ℝ e)
    (φ : 𝓓(Ω, ℝ)) : Tendsto (fun t ↦ ∫ x, (φ : E → ℝ) x • approxLaplacian e t x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, (φ : E → ℝ) x • laplacianProductLogNorm e x ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ ‖(φ : E → ℝ) x‖ * ((Module.finrank ℝ E + 6) / 2))
    (Eventually.of_forall fun t ↦
      (φ.continuous.aestronglyMeasurable.smul
        (measurable_approxLaplacian e t).aestronglyMeasurable))
    ?_ ?_ (Eventually.of_forall fun x ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine Eventually.of_forall fun x ↦ ?_
    rw [norm_smul, Real.norm_eq_abs (approxLaplacian e t x)]
    gcongr
    exact abs_approxLaplacian_le he (le_of_lt ht) x
  · exact (φ.continuous.norm.mul continuous_const).integrable_of_hasCompactSupport
      φ.hasCompactSupport.norm.mul_right
  · rw [← approxLaplacian_zero]
    exact ((tendsto_approx x).2.mono_left nhdsWithin_le_nhds).const_smul _

variable (μ) in
/-- **`Δu = f` in the sense of distributions**, also across the origin: for every test function
`φ` on an open set `Ω`, `∫ Δφ u = ∫ φ f`, where `f` is `TauCeti.PDE.laplacianProductLogNorm e`. -/
theorem integral_laplacian_smul_productLogNorm {e : Fin 2 → E} (he : Orthonormal ℝ e)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x • productLogNorm e x ∂μ =
      ∫ x, (φ : E → ℝ) x • laplacianProductLogNorm e x ∂μ := by
  -- Green's identity for each smooth approximant, then pass to the limit `t → 0⁺` on both sides.
  have hgreen : ∀ t > 0, ∫ x, Δ (φ : E → ℝ) x • approx e t x ∂μ =
      ∫ x, (φ : E → ℝ) x • approxLaplacian e t x ∂μ := by
    intro t ht
    rw [(contDiff_approx e ht).contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian φ]
    exact φ.integral_smul_congr_of_eqOn fun x _ ↦ laplacian_approx he (by positivity)
  exact tendsto_nhds_unique ((tendsto_integral_laplacian_smul_approx he φ).congr'
      (by filter_upwards [self_mem_nhdsWithin] with t ht using hgreen t ht))
    (tendsto_integral_smul_approxLaplacian he φ)

end Distribution

/-! ### No solution with Lipschitz gradient -/

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Bounded data do not give `C^{1,1}` solutions of Poisson's equation.** The function
`f = TauCeti.PDE.laplacianProductLogNorm e` is bounded
(`TauCeti.PDE.abs_laplacianProductLogNorm_le`), but if `Ω` is an open set containing the origin,
no distributional solution `v` of `Δv = f` on `Ω` is differentiable with Lipschitz derivative on a
neighbourhood of the origin. Hence a bounded Laplacian does not give `W^{2,∞}` regularity. -/
theorem not_exists_lipschitzOnWith_fderiv_of_integral_laplacian_smul_eq {e : Fin 2 → E}
    (he : Orthonormal ℝ e) {Ω : Opens E} (h0 : (0 : E) ∈ Ω) :
    ¬ ∃ v : E → ℝ, (∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x • v x ∂μ =
        ∫ x, (φ : E → ℝ) x • laplacianProductLogNorm e x ∂μ) ∧
      ∃ K : ℝ≥0, ∃ U ∈ 𝓝 (0 : E), DifferentiableOn ℝ v U ∧ LipschitzOnWith K (fderiv ℝ v) U := by
  rintro ⟨v, hv, K, U, hU, hvd, hvL⟩
  set u := productLogNorm e
  -- A ball `B` around the origin inside `Ω` and the interior of `U`.
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1
    (inter_mem (Ω.isOpen.mem_nhds h0) (interior_mem_nhds.2 hU))
  let B : Opens E := ⟨ball 0 ρ, isOpen_ball⟩
  have h0B : (0 : E) ∈ (B : Set E) := mem_ball_self hρ
  have hBU : (B : Set E) ⊆ interior U := fun x hx ↦ (hρU hx).2
  have hvB : ContinuousOn v B := (hvd.mono (hBU.trans interior_subset)).continuousOn
  have hu : Continuous u := continuous_productLogNorm e
  -- `v - u` is weakly harmonic on `B`, since `Δv = f = Δu` in the sense of distributions.
  have hw : WeaklyHarmonicOn μ B (v - u) := by
    refine weaklyHarmonicOn_sub_of_integral_laplacian_smul_eq
      (hvB.locallyIntegrableOn B.isOpen.measurableSet)
      (hu.continuousOn.locallyIntegrableOn B.isOpen.measurableSet) fun φ ↦ ?_
    let ψ : 𝓓(Ω, ℝ) :=
      ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans fun x hx ↦ (hρU hx).1⟩
    have hψ : (ψ : E → ℝ) = φ := TestFunction.coe_mk
    rw [← hψ, hv ψ, integral_laplacian_smul_productLogNorm μ he ψ]
  -- By Weyl's lemma `v - u` is harmonic on `B`, so its derivative is Lipschitz near the origin.
  have hharm := (harmonicOnNhd_iff_weaklyHarmonicOn (hvB.sub hu.continuousOn)).2 hw
  obtain ⟨K', V, hV, hwL⟩ :=
    ((hharm 0 h0B).1.fderiv_right (m := 1) le_rfl).exists_lipschitzOnWith
  -- On `B ∩ V`, `fderiv u = fderiv v - fderiv (v - u)` is Lipschitz, which it is not.
  have hfd : ∀ x ∈ (B : Set E) ∩ V, fderiv ℝ u x = fderiv ℝ v x - fderiv ℝ (v - u) x := by
    intro x hx
    have hvx : DifferentiableAt ℝ v x :=
      hvd.differentiableAt (mem_interior_iff_mem_nhds.1 (hBU hx.1))
    have hwx : DifferentiableAt ℝ (v - u) x := (hharm x hx.1).1.differentiableAt (by norm_num)
    have hu_eq : u = v - (v - u) := by abel
    calc fderiv ℝ u x = fderiv ℝ (v - (v - u)) x := by rw [← hu_eq]
      _ = fderiv ℝ v x - fderiv ℝ (v - u) x := fderiv_sub hvx hwx
  have hsub := (hvL.mono ((inter_subset_left.trans hBU).trans interior_subset)).sub
    (hwL.mono (inter_subset_right : (B : Set E) ∩ V ⊆ V))
  refine not_lipschitzOnWith_fderiv_productLogNorm he
    (inter_mem (B.isOpen.mem_nhds h0B) hV) (K + K') (lipschitzOnWith_iff_dist_le_mul.2 ?_)
  intro x hx y hy
  rw [hfd x hx, hfd y hy]
  exact hsub.dist_le_mul x hx y hy

end TauCeti.PDE
