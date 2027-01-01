/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import TauCeti.Analysis.InnerProductSpace.CompleteSquare
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# The heat kernel on a Euclidean space

On a finite-dimensional real inner product space `E` of dimension `n`, the **heat kernel**
(Gauss–Weierstrass kernel) at time `t > 0` is the Gaussian

`K_t(x) = (4πt)^(-n/2) exp(-‖x‖² / (4t))`.

It is the fundamental solution of the heat equation `∂ₜu = Δu` on `ℝⁿ`: the solution of the Cauchy
problem with initial datum `g` is `u(t, ·) = K_t ⋆ g`, and the heat semigroup is convolution with
`K_t`. This file records the basic properties of the kernel itself on which that theory rests:

* `K_t` is smooth in `x`, positive, and has total mass one;
* `K` solves the heat equation: `∂ₜ K_t(x) = Δ K_t(x)` for `t > 0`;
* the semigroup (Chapman–Kolmogorov) identity `K_t ⋆ K_s = K_{t+s}`;
* its Fourier transform, in Mathlib's convention `𝓕 f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`, is
  `𝓕 K_t(ξ) = exp(-4π² t ‖ξ‖²)`.

The value of `heatKernel t x` for `t ≤ 0` carries no meaning: it is whatever Mathlib's conventions
for real powers and division by zero give. Statements that use the kernel as a heat kernel
(positivity, mass one, the heat equation, the semigroup and Fourier identities) assume `0 < t`.
Identities that follow formally from the defining formula, such as the parabolic scaling (stated
for `0 ≤ t`) or the formula for the Laplacian (stated for every `t`), carry no such hypothesis and
hold in the degenerate cases only through those conventions.

## Main declarations

* `TauCeti.heatKernel`: the heat kernel `K_t(x)`.
* `TauCeti.heatKernel_real_of_nonpos`, `TauCeti.heatKernel_real_zero`: on the line, the kernel
  vanishes for `t ≤ 0`, and its value at the origin is `(√(4πt))⁻¹`.
* `TauCeti.heatKernel_pos`: `K_t > 0` for `t > 0`.
* `TauCeti.heatKernel_le`: the pointwise bound by `(4πt)^(-n/2)`.
* `TauCeti.heatKernel_mul_eq_mul_heatKernel_smul`: the parabolic scaling between two times,
  `K_{ts}(x) = (√t)⁻¹ ^ n K_s((√t)⁻¹ • x)` for `t ≥ 0`.
* `TauCeti.heatKernel_eq_mul_heatKernel_one_smul`: its case `s = 1`,
  `K_t(x) = (√t)⁻¹ ^ n K_1((√t)⁻¹ • x)` for `t ≥ 0`.
* `TauCeti.contDiff_heatKernel`: `K_t` is smooth.
* `TauCeti.continuous_heatKernel_sub`: `y ↦ K_t(x - y)` is continuous.
* `Measurable.heatKernel_sub`: `(t, x, y) ↦ K_t(x - y)` is measurable, stated for measurable
  functions `t`, `x`, `y` of a parameter.
* `Continuous.heatKernel`: `K_(t a)(x a)` is continuous in a parameter `a` if `t a > 0` and `x a`
  are.
* `TauCeti.contDiffAt_heatKernel_uncurry`, `TauCeti.differentiableAt_heatKernel_uncurry`: joint
  smoothness and differentiability in time and space for `t > 0`.
* `TauCeti.hasGradientAt_heatKernel`: the gradient of `K_t` at `x` is `-(2t)⁻¹ K_t(x) x`.
* `TauCeti.norm_fderiv_heatKernel`: its size, `‖∇K_t(x)‖ = ‖x‖ / (2t) K_t(x)` for `t ≥ 0`.
* `TauCeti.heatKernel_sub_mul_heatKernel_sub`: for `s, t > 0` the product `K_s(x - y) K_t(y - z)` is
  `K_{s+t}(x - z)` times a heat kernel in `y`.
* `TauCeti.integral_heatKernel`: `∫ K_t = 1` for `t > 0`.
* `TauCeti.eLpNorm_heatKernel_le`: an explicit `Lᵠ` bound for `1 ≤ q ≤ ∞`.
* `TauCeti.memLp_heatKernel`: for `t > 0`, `K_t` belongs to every `Lᵠ`, `0 < q ≤ ∞`.
* `TauCeti.laplacian_heatKernel`: `Δ K_t(x) = (‖x‖² / (4t²) - n / (2t)) K_t(x)`.
* `TauCeti.fderiv_heatKernel_apply_self`: the radial derivative in terms of the kernel and its
  Laplacian, `D K_t(x) x = -n K_t(x) - 2t Δ K_t(x)`.
* `TauCeti.hasDerivAt_heatKernel`: the heat equation `∂ₜ K_t(x) = Δ K_t(x)` for `t > 0`.
* `TauCeti.heatKernel_convolution_heatKernel`: the semigroup identity `K_t ⋆ K_s = K_{t+s}`, and
  `TauCeti.lintegral_heatKernel_mul_heatKernel_sub` its form as a lower integral.
* `TauCeti.integral_heatKernel_sub_mul_heatKernel_sub`: the semigroup identity between two points,
  `∫ K_s(z - x) K_t(y - z) dz = K_{s+t}(y - x)`.
* `TauCeti.integral_heatKernel_sub_mul_heatKernel_sub_of_lt`: on the line, its form
  for the transition densities of diffusivity `κ` between the times `s < r < t`, for every real `κ`.
* `TauCeti.lintegral_enorm_heatKernel_sub_sq`: `∫ K_t(x - y)² dy = K_{2t}(0)`.
* `TauCeti.lintegral_enorm_heatKernel_sub_mul_heatKernel_sub_sq`: the squared `L²` norm of
  `y ↦ K_s(x - y) K_t(y - z)`.
* `TauCeti.integral_heatKernel_sub_mul_exp_inner`: the heat flow of `y ↦ exp ⟪b, y⟫`.
* `TauCeti.fourier_heatKernel`: `𝓕 K_t(ξ) = exp(-4π² t ‖ξ‖²)`.
* `TauCeti.heatKernel_convolution_cexp_inner`, `TauCeti.heatKernel_convolution_sin_inner`,
  `TauCeti.heatKernel_convolution_cos_inner`: the plane waves are eigenfunctions of the heat flow,
  `K_t ⋆ exp (i ⟪ξ, ·⟫) = exp (-t ‖ξ‖²) exp (i ⟪ξ, ·⟫)`, and likewise for `sin ⟪ξ, ·⟫` and
  `cos ⟪ξ, ·⟫`.
* `TauCeti.fourierInv_exp_neg_mul_norm_sq`: the inverse Fourier transform of `exp(-4π² t ‖ξ‖²)`
  is `K_t`.
* `TauCeti.fourier_heatKernel_convolution`: `𝓕 (K_t ⋆ f)(ξ) = exp(-4π² t ‖ξ‖²) • 𝓕 f(ξ)` for
  integrable `f`.
* `TauCeti.heatKernel_convolution_eq_intervalIntegral`: on `ℝ`, the heat kernel smoothing of a
  function supported in `[a, b]` is an integral over `[a, b]` against a Gaussian.

## References

* L. C. Evans, *Partial Differential Equations*, Section 2.3.1.
* E. M. Stein, G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Chapter I,
  Theorem 1.13.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Real
open scoped RealInnerProductSpace Convolution FourierTransform ContDiff ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **heat kernel** (Gauss–Weierstrass kernel) on a finite-dimensional real inner product
space `E` of dimension `n`: `K_t(x) = (4πt)^(-n/2) exp(-‖x‖² / (4t))`. It is meaningful only for
`t > 0`. -/
def heatKernel (t : ℝ) (x : E) : ℝ :=
  (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖x‖ ^ 2 / (4 * t))

/-- The defining formula of the heat kernel. -/
theorem heatKernel_apply (t : ℝ) (x : E) :
    heatKernel t x = (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖x‖ ^ 2 / (4 * t)) :=
  (rfl)

/-- On a plane the heat kernel is `K_t(x) = exp(-‖x‖² / (4t)) / (4πt)`. -/
theorem heatKernel_apply_of_finrank_eq_two (hE : Module.finrank ℝ E = 2) (t : ℝ) (x : E) :
    heatKernel t x = exp (-‖x‖ ^ 2 / (4 * t)) / (4 * π * t) := by
  -- In dimension two the normalising exponent `-n / 2` is `-1`.
  have hexp : -((2 : ℕ) : ℝ) / 2 = -1 := by norm_num
  rw [heatKernel_apply, hE, hexp, rpow_neg_one, inv_mul_eq_div]

/-- On the line the heat kernel is `K_t(x) = (4πt)^(-1/2) exp(-x² / (4t))`. -/
theorem heatKernel_real_apply (t x : ℝ) :
    heatKernel t x = (4 * π * t) ^ (-(1 : ℝ) / 2) * exp (-x ^ 2 / (4 * t)) := by
  simp [heatKernel_apply, Module.finrank_self, sq_abs]

/-- On the line the formula for the heat kernel gives zero at nonpositive times, by the conventions
for real powers of nonpositive numbers. -/
@[simp]
theorem heatKernel_real_of_nonpos {t : ℝ} (ht : t ≤ 0) (y : ℝ) : heatKernel t y = 0 := by
  rw [heatKernel_real_apply, ← inv_sqrt_eq_rpow,
    sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht), inv_zero, zero_mul]

/-- On the line the heat kernel at the origin is `K_t(0) = (√(4πt))⁻¹`. For `t ≤ 0` both sides are
zero by convention. -/
theorem heatKernel_real_zero (t : ℝ) : heatKernel t (0 : ℝ) = (√(4 * π * t))⁻¹ := by
  simp [heatKernel_real_apply, ← inv_sqrt_eq_rpow]

/-- The heat kernel is positive at every positive time. -/
theorem heatKernel_pos {t : ℝ} (ht : 0 < t) (x : E) : 0 < heatKernel t x := by
  rw [heatKernel_apply]
  positivity

/-- The heat kernel is bounded by its value at the origin. -/
theorem heatKernel_le {t : ℝ} (ht : 0 < t) (x : E) :
    heatKernel t x ≤ (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  rw [heatKernel_apply]
  exact mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

/-- The heat kernel is radial; in particular it is even. -/
@[simp]
theorem heatKernel_neg (t : ℝ) (x : E) : heatKernel t (-x) = heatKernel t x := by
  simp [heatKernel_apply]

/-- The heat kernel is radial: it takes the same value at points of equal norm. -/
theorem heatKernel_eq_of_norm_eq (t : ℝ) {x y : E} (h : ‖x‖ = ‖y‖) :
    heatKernel t x = heatKernel t y := by
  rw [heatKernel_apply, heatKernel_apply, h]

/-- At a positive time the heat kernel is radially nonincreasing: it is no larger at the point
farther from the origin. -/
theorem heatKernel_le_heatKernel_of_norm_le {t : ℝ} (ht : 0 < t) {x y : E} (h : ‖x‖ ≤ ‖y‖) :
    heatKernel t y ≤ heatKernel t x := by
  rw [heatKernel_apply, heatKernel_apply]
  gcongr

/-- **Parabolic scaling of the heat kernel between two times.** For `t ≥ 0`,
`K_{ts}(x) = (√t)⁻¹ ^ n K_s((√t)⁻¹ • x)` with `n = dim E`. At `t = 0` both sides are the junk
values given by `(√0)⁻¹ = 0` and Mathlib's conventions for real powers and division by zero. -/
theorem heatKernel_mul_eq_mul_heatKernel_smul {t s : ℝ} (ht : 0 ≤ t) (x : E) :
    heatKernel (t * s) x = (√t)⁻¹ ^ Module.finrank ℝ E * heatKernel s ((√t)⁻¹ • x) := by
  have hnorm : ‖(√t)⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / t := by
    rw [norm_smul, norm_inv, norm_of_nonneg (sqrt_nonneg t), mul_pow, inv_pow, sq_sqrt ht]
    ring
  rw [heatKernel_apply, heatKernel_apply, hnorm, inv_sqrt_pow_eq_rpow ht,
    show 4 * π * (t * s) = t * (4 * π * s) by ring, mul_rpow_of_nonneg_left ht,
    show -‖x‖ ^ 2 / (4 * (t * s)) = -(‖x‖ ^ 2 / t) / (4 * s) by ring]
  ring

/-- **Parabolic scaling of the heat kernel.** For `t ≥ 0`,
`K_t(x) = (√t)⁻¹ ^ n K_1((√t)⁻¹ • x)` with `n = dim E`: for `t > 0`, `K_t` is the `L¹`-normalized
dilation of `K_1` by the factor `(√t)⁻¹`, and at `t = 0` both sides are junk values. This is the
case `s = 1` of `TauCeti.heatKernel_mul_eq_mul_heatKernel_smul`. -/
theorem heatKernel_eq_mul_heatKernel_one_smul {t : ℝ} (ht : 0 ≤ t) (x : E) :
    heatKernel t x = (√t)⁻¹ ^ Module.finrank ℝ E * heatKernel 1 ((√t)⁻¹ • x) := by
  simpa only [mul_one] using heatKernel_mul_eq_mul_heatKernel_smul (s := 1) ht x

/-- The heat kernel `K_t` is smooth in the space variable (for every `t`). -/
theorem contDiff_heatKernel (t : ℝ) {k : WithTop ℕ∞} : ContDiff ℝ k (heatKernel t : E → ℝ) :=
  contDiff_const.mul (((contDiff_norm_sq ℝ).neg.div_const _).exp)

/-- The translated and reflected kernel `y ↦ K_t(x - y)` is continuous in `y`. -/
theorem continuous_heatKernel_sub (t : ℝ) (x : E) : Continuous fun y : E ↦ heatKernel t (x - y) :=
  (contDiff_heatKernel t (k := 0)).continuous.comp (continuous_const.sub continuous_id)

/-- The kernel `(t, x, y) ↦ K_t(x - y)` is jointly measurable, at all real times: if `t`, `x` and
`y` are measurable functions of a parameter `a`, then so is `K_(t a)(x a - y a)`. -/
theorem _root_.Measurable.heatKernel_sub [SecondCountableTopology E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {α : Type*} [MeasurableSpace α] {t : α → ℝ} {x y : α → E}
    (ht : Measurable t) (hx : Measurable x) (hy : Measurable y) :
    Measurable fun a ↦ heatKernel (t a) (x a - y a) := by
  -- the distance is measurable for the product σ-algebra, while the difference need not be
  simp only [heatKernel_apply, ← dist_eq_norm]
  fun_prop

/-- The heat kernel is jointly smooth in time and space at every positive time. -/
theorem contDiffAt_heatKernel_uncurry {p : ℝ × E} (hp : 0 < p.1) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (fun q : ℝ × E ↦ heatKernel q.1 q.2) p := by
  simp only [heatKernel_apply]
  have htime : ContDiffAt ℝ k (fun q : ℝ × E ↦ 4 * q.1) p := contDiffAt_const.mul contDiffAt_fst
  have hradial : ContDiffAt ℝ k (fun q : ℝ × E ↦ -‖q.2‖ ^ 2 / (4 * q.1)) p :=
    ((contDiff_norm_sq ℝ).contDiffAt.comp p contDiffAt_snd).neg.div htime (by positivity)
  exact ((contDiffAt_const.mul contDiffAt_fst).rpow_const_of_ne (by positivity)).mul hradial.exp

/-- If the positive time `t a` and the point `x a` depend continuously on a parameter `a`, then so
does `K_(t a)(x a)`. -/
theorem _root_.Continuous.heatKernel {α : Type*} [TopologicalSpace α] {t : α → ℝ} {x : α → E}
    (ht : Continuous t) (hx : Continuous x) (hpos : ∀ a, 0 < t a) :
    Continuous fun a ↦ heatKernel (t a) (x a) :=
  continuous_iff_continuousAt.2 fun a ↦
    (contDiffAt_heatKernel_uncurry (p := (t a, x a)) (hpos a) (k := 0)).continuousAt.comp
      (f := fun a ↦ (t a, x a)) (by fun_prop)

/-- The heat kernel is jointly differentiable in time and space at every positive time. -/
theorem differentiableAt_heatKernel_uncurry {p : ℝ × E} (hp : 0 < p.1) :
    DifferentiableAt ℝ (fun q : ℝ × E ↦ heatKernel q.1 q.2) p :=
  (contDiffAt_heatKernel_uncurry hp (k := 1)).differentiableAt one_ne_zero

/-- The gradient of the heat kernel: `∇ K_t(x) = -(2t)⁻¹ K_t(x) x`. The formula holds for every `t`
(at `t = 0` both sides vanish through Mathlib's conventions for division by zero). -/
theorem hasGradientAt_heatKernel [CompleteSpace E] (t : ℝ) (x : E) :
    HasGradientAt (heatKernel t) (-(2 * t)⁻¹ • heatKernel t x • x) x := by
  have hfun : heatKernel t = fun z : E ↦
      (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (‖id z‖ ^ 2 * -(4 * t)⁻¹) := by
    funext z
    rw [heatKernel_apply, id]
    congr 2
    ring
  rw [hasGradientAt_iff_hasFDerivAt, hfun]
  refine ((((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq).mul_const _).exp.const_mul _).congr_fderiv ?_
  ext w
  simp only [id_eq, ContinuousLinearMap.comp_id, smul_apply,
    coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, map_smul, toDual_apply_apply]
  ring

/-- The derivative in space of the heat kernel on the line: `∂ₓK_t(y) = -(2t)⁻¹ K_t(y) y`. The
formula holds for every `t`, as in `TauCeti.hasGradientAt_heatKernel`. -/
theorem hasDerivAt_heatKernel_real_space (t y : ℝ) :
    HasDerivAt (heatKernel t) (-(2 * t)⁻¹ * (heatKernel t y * y)) y := by
  simpa using (hasGradientAt_heatKernel (E := ℝ) t y).hasDerivAt

/-- **The size of the gradient of the heat kernel.** For `t ≥ 0`,
`‖∇K_t(x)‖ = ‖x‖ / (2t) K_t(x)`. -/
theorem norm_fderiv_heatKernel [CompleteSpace E] {t : ℝ} (ht : 0 ≤ t) (x : E) :
    ‖fderiv ℝ (heatKernel t) x‖ = ‖x‖ / (2 * t) * heatKernel t x := by
  have hK : 0 ≤ heatKernel t x := by rw [heatKernel_apply]; positivity
  rw [(hasGradientAt_heatKernel t x).hasFDerivAt.fderiv]
  simp [norm_smul, abs_of_nonneg hK, abs_of_nonneg ht]
  ring

/-- **Completing the square in a product of heat kernels.** For `s, t > 0` the product
`K_s(x - y) K_t(y - z)` equals `K_{s+t}(x - z) K_{st/(s+t)}(m - y)`, where
`m = (t x + s z) / (s + t)`. As a function of `y`, the second factor is the density of a Brownian
bridge from `z` to `x` at one time. -/
theorem heatKernel_sub_mul_heatKernel_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y z : E) :
    heatKernel s (x - y) * heatKernel t (y - z) =
      heatKernel (s + t) (x - z) *
        heatKernel (s * t / (s + t)) ((s + t)⁻¹ • (t • x + s • z) - y) := by
  have hexp : -‖x - y‖ ^ 2 / (4 * s) + -‖y - z‖ ^ 2 / (4 * t) = -‖x - z‖ ^ 2 / (4 * (s + t)) +
      -‖(s + t)⁻¹ • (t • x + s • z) - y‖ ^ 2 / (4 * (s * t / (s + t))) := by
    have h := mul_norm_sq_add_mul_norm_sub_sq (a := (4 * t)⁻¹) (b := (4 * s)⁻¹) (by positivity)
      (x - z) (y - z)
    have hm : y - z - ((4 * s)⁻¹ / ((4 * t)⁻¹ + (4 * s)⁻¹)) • (x - z) =
        -((s + t)⁻¹ • (t • x + s • z) - y) := by
      match_scalars
      · ring
      · field_simp
        ring
      · field_simp
    rw [sub_sub_sub_cancel_right, hm, norm_neg] at h
    field_simp at h ⊢
    linear_combination -h
  simp only [heatKernel_apply]
  rw [mul_mul_mul_comm, ← exp_add, hexp, exp_add, ← mul_rpow (by positivity) (by positivity),
    show 4 * π * s * (4 * π * t) = 4 * π * (s + t) * (4 * π * (s * t / (s + t))) by field_simp,
    mul_rpow (by positivity) (by positivity), mul_mul_mul_comm]

section Laplacian

variable [FiniteDimensional ℝ E]

/-- The Laplacian of the heat kernel: `Δ K_t(x) = (‖x‖² / (4t²) - n / (2t)) K_t(x)`. -/
theorem laplacian_heatKernel (t : ℝ) (x : E) :
    Δ (heatKernel t : E → ℝ) x =
      (‖x‖ ^ 2 / (4 * t ^ 2) - Module.finrank ℝ E / (2 * t)) * heatKernel t x := by
  set c : ℝ := (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  -- `K_t` is the radial function `x ↦ ρ (‖x‖²)` for `ρ r = c exp(-r / (4t))`.
  set ρ : ℝ → ℝ := fun r => c * exp (-r / (4 * t))
  have hρ : ∀ r, HasDerivAt ρ (-(4 * t)⁻¹ * ρ r) r := fun r => by
    refine ((((hasDerivAt_id r).neg.div_const (4 * t)).exp).const_mul c).congr_deriv ?_
    simp only [ρ, Pi.neg_apply, id_eq]
    ring
  have hdρ : deriv ρ = fun r => -(4 * t)⁻¹ * ρ r := funext fun r => (hρ r).deriv
  have hddρ : deriv (deriv ρ) = fun r => (4 * t)⁻¹ ^ 2 * ρ r := by
    rw [hdρ]
    funext r
    rw [((hρ r).const_mul (-(4 * t)⁻¹)).deriv]
    ring
  have hK : heatKernel t = fun y : E => ρ (‖y‖ ^ 2) := funext fun y => heatKernel_apply t y
  have hρc : ContDiff ℝ 2 ρ := contDiff_const.mul ((contDiff_id.neg.div_const _).exp)
  rw [hK, hρc.contDiffAt.laplacian_comp_norm_sq, hddρ, hdρ]
  ring

/-- The derivative of the heat kernel in the radial direction is determined by its value and
Laplacian. -/
theorem fderiv_heatKernel_apply_self (t : ℝ) (x : E) :
    fderiv ℝ (heatKernel t) x x = -(Module.finrank ℝ E * heatKernel t x) -
      2 * t * Δ (heatKernel t : E → ℝ) x := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [(hasGradientAt_heatKernel 0 x).hasFDerivAt.fderiv]
    by_cases h : Module.finrank ℝ E = 0
    · simp [h]
    · have hd : (Module.finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast h
      simp [heatKernel_apply, Real.zero_rpow (div_ne_zero (neg_ne_zero.mpr hd) two_ne_zero)]
  · simp only [(hasGradientAt_heatKernel t x).hasFDerivAt.fderiv, toDual_apply_apply,
      real_inner_smul_left, real_inner_self_eq_norm_sq, laplacian_heatKernel]
    field_simp [ht]
    ring

/-- **The heat equation.** For `t > 0`, the heat kernel solves `∂ₜ K_t(x) = Δ K_t(x)`. -/
theorem hasDerivAt_heatKernel {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun s => heatKernel s x) (Δ (heatKernel t : E → ℝ) x) t := by
  set p : ℝ := -(Module.finrank ℝ E : ℝ) / 2
  have h4πt : 0 < 4 * π * t := by positivity
  have hpow : HasDerivAt (fun s : ℝ => (4 * π * s) ^ p)
      (4 * π * p * (4 * π * t) ^ p / (4 * π * t)) t := by
    refine (((hasDerivAt_id t).const_mul (4 * π)).rpow_const (p := p)
      (Or.inl h4πt.ne')).congr_deriv ?_
    rw [id, rpow_sub_one h4πt.ne']
    ring
  have hexp : HasDerivAt (fun s : ℝ => exp (-‖x‖ ^ 2 / (4 * s)))
      (exp (-‖x‖ ^ 2 / (4 * t)) * (‖x‖ ^ 2 / (4 * t ^ 2))) t := by
    have hfun : (fun s : ℝ => exp (-‖x‖ ^ 2 / (4 * s))) =
        fun s => exp (-‖x‖ ^ 2 / 4 * s⁻¹) := funext fun s => by ring_nf
    rw [hfun]
    refine ((hasDerivAt_inv ht.ne').const_mul (-‖x‖ ^ 2 / 4)).exp.congr_deriv ?_
    field_simp
  have hK : (fun s => heatKernel s x) = fun s => (4 * π * s) ^ p * exp (-‖x‖ ^ 2 / (4 * s)) :=
    funext fun s => heatKernel_apply s x
  rw [hK]
  refine (hpow.mul hexp).congr_deriv ?_
  rw [laplacian_heatKernel, heatKernel_apply]
  field_simp
  simp only [p, neg_div]
  ring

end Laplacian

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The heat kernel has mass one. -/
@[simp]
theorem integral_heatKernel {t : ℝ} (ht : 0 < t) : ∫ x : E, heatKernel t x = 1 := by
  have h4t : 0 < 4 * t := by positivity
  have hexp : ∀ x : E, -‖x‖ ^ 2 / (4 * t) = -(4 * t)⁻¹ * ‖x‖ ^ 2 := fun x => by ring
  simp_rw [heatKernel_apply, hexp, integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (inv_pos.2 h4t), div_inv_eq_mul, neg_div,
    rpow_neg (by positivity : 0 ≤ 4 * π * t)]
  rw [show π * (4 * t) = 4 * π * t by ring, inv_mul_cancel₀ (by positivity)]

/-- The heat kernel is integrable at every positive time. -/
theorem integrable_heatKernel {t : ℝ} (ht : 0 < t) : Integrable (heatKernel t : E → ℝ) :=
  Integrable.of_integral_ne_zero (by simp [integral_heatKernel ht])

/-- The heat kernel has finite `Lᵠ` norm for every `1 ≤ q ≤ ∞`, with the explicit bound
`‖K_t‖_q ≤ (4πt)^(-(n/2)(1 - 1/q))`. -/
theorem eLpNorm_heatKernel_le {t : ℝ} (ht : 0 < t) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm (heatKernel t : E → ℝ) q volume ≤
      ENNReal.ofReal ((4 * π * t) ^
        (-(Module.finrank ℝ E : ℝ) / 2 * (1 - 1 / q.toReal))) := by
  have hm : AEStronglyMeasurable (heatKernel t : E → ℝ) volume :=
    (contDiff_heatKernel (k := ⊤) t).continuous.aestronglyMeasurable
  set c : ℝ := (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hc : 0 < c := by positivity
  have hbound : ∀ x : E, ‖heatKernel t x‖ ≤ c := fun x => by
    rw [norm_of_nonneg (heatKernel_pos ht x).le]
    exact heatKernel_le ht x
  by_cases hqt : q = (∞ : ℝ≥0∞)
  · subst q
    rw [eLpNorm_exponent_top hm]
    simpa [c] using eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall hbound)
  have hq0 : q ≠ 0 := ne_of_gt (zero_lt_one.trans_le hq)
  have hqr : 1 ≤ q.toReal := by
    exact_mod_cast ENNReal.toReal_mono hqt hq
  have hpow (x : E) : ‖heatKernel t x‖ₑ ^ q.toReal ≤
      ENNReal.ofReal (c ^ (q.toReal - 1)) * ENNReal.ofReal (heatKernel t x) := by
    rw [Real.eNorm_eq_ofReal (heatKernel_pos ht x).le, ENNReal.ofReal_rpow_of_nonneg
      (heatKernel_pos ht x).le (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc (heatKernel t x) ^ q.toReal =
        (heatKernel t x) ^ (q.toReal - 1) * heatKernel t x := by
          rw [← rpow_add_one (heatKernel_pos ht x).ne', sub_add_cancel]
      _ ≤ c ^ (q.toReal - 1) * heatKernel t x :=
          mul_le_mul_of_nonneg_right
            (rpow_le_rpow (heatKernel_pos ht x).le (heatKernel_le ht x) (by linarith))
            (heatKernel_pos ht x).le
  have hint : ∫⁻ x : E, ‖heatKernel t x‖ₑ ^ q.toReal ≤
      ENNReal.ofReal (c ^ (q.toReal - 1)) := by
    calc (∫⁻ x : E, ‖heatKernel t x‖ₑ ^ q.toReal) ≤
        ∫⁻ x : E, ENNReal.ofReal (c ^ (q.toReal - 1)) * ENNReal.ofReal (heatKernel t x) :=
          lintegral_mono hpow
      _ = ENNReal.ofReal (c ^ (q.toReal - 1)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel ht)
              (Filter.Eventually.of_forall fun x => (heatKernel_pos ht x).le),
            integral_heatKernel ht, ENNReal.ofReal_one, mul_one]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt hm]
  refine (ENNReal.rpow_le_rpow hint (by positivity)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← rpow_mul hc.le]
  have he : (q.toReal - 1) * (1 / q.toReal) = 1 - 1 / q.toReal := by
    field_simp
  rw [he]
  simp only [c, ← rpow_mul (by positivity : 0 ≤ 4 * π * t)]

/-- At every positive time `t`, the heat kernel `K_t` belongs to every `Lᵠ`, `0 < q ≤ ∞`. -/
theorem memLp_heatKernel {t : ℝ} (ht : 0 < t) {q : ℝ≥0∞} (hq : q ≠ 0) :
    MemLp (heatKernel t : E → ℝ) q volume := by
  -- `K_t` is a constant multiple of the real part of the Schwartz Gaussian at `(4t)⁻¹`.
  have hb : 0 < (((4 * t)⁻¹ : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    positivity
  have h := ((SchwartzMap.gaussian (V := E) hb).memLp q hq volume).re
  rw [SchwartzMap.coe_gaussian_ofReal] at h
  convert h.const_mul ((4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) using 2 with x
  rw [heatKernel_apply, RCLike.re_to_complex, Complex.ofReal_re]
  ring_nf

/-- **The semigroup property of the heat kernel** (Chapman–Kolmogorov):
`K_t ⋆ K_s = K_{t+s}` for `t, s > 0`. -/
theorem heatKernel_convolution_heatKernel {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    heatKernel t ⋆ heatKernel s = (heatKernel (t + s) : E → ℝ) := by
  funext x
  have h (y : E) : heatKernel t y * heatKernel s (x - y) = heatKernel (t + s) x *
      heatKernel (s * t / (s + t)) ((s + t)⁻¹ • (t • x + s • (0 : E)) - y) := by
    simpa only [sub_zero, mul_comm (heatKernel t y), add_comm t s] using
      heatKernel_sub_mul_heatKernel_sub hs ht x y 0
  simp_rw [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, h, integral_const_mul]
  rw [integral_sub_left_eq_self (fun y : E ↦ heatKernel (s * t / (s + t)) y),
    integral_heatKernel (by positivity), mul_one]

/-- **The Chapman–Kolmogorov identity between two points**:
`∫ K_s(z - x) K_t(y - z) dz = K_{s+t}(y - x)` for `s, t > 0`. -/
theorem integral_heatKernel_sub_mul_heatKernel_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : E) :
    ∫ z, heatKernel s (z - x) * heatKernel t (y - z) = heatKernel (s + t) (y - x) := by
  have h := congrFun (heatKernel_convolution_heatKernel (E := E) hs ht) (y - x)
  rw [convolution_def, ← integral_sub_right_eq_self _ x] at h
  simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_sub_sub_cancel_right] using h

/-- On the line, the Chapman–Kolmogorov identity `∫ p_(r-s)(z, x) p_(t-r)(y, z) dz = p_(t-s)(y, x)`
for the heat kernel `p_t(x, y) = (2πκt)^(-1/2) exp (-(x - y)² / (2κt))` of diffusivity `κ` and times
`s < r < t`. For `κ ≤ 0` both sides are zero by convention. -/
theorem integral_heatKernel_sub_mul_heatKernel_sub_of_lt (κ : ℝ) {s r t : ℝ} (hsr : s < r)
    (hrt : r < t) (x y : ℝ) :
    ∫ z, heatKernel (κ * (r - s) / 2) (z - x) * heatKernel (κ * (t - r) / 2) (y - z) =
      heatKernel (κ * (t - s) / 2) (y - x) := by
  have hsr' := sub_pos.2 hsr
  have := sub_pos.2 hrt
  rcases le_or_gt κ 0 with hκ | hκ
  · have h₀ {u : ℝ} (hu : 0 < u) : κ * u / 2 ≤ 0 := by
      linarith [mul_nonpos_of_nonpos_of_nonneg hκ hu.le]
    simp [h₀ hsr', h₀ (hsr'.trans (sub_lt_sub_right hrt s))]
  rw [integral_heatKernel_sub_mul_heatKernel_sub (by positivity) (by positivity)]
  congr 1
  ring

/-- **The semigroup property of the heat kernel** as a lower integral:
`∫⁻ K_t(y) K_s(x - y) dy = K_{t+s}(x)` for `t, s > 0`. -/
theorem lintegral_heatKernel_mul_heatKernel_sub {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x : E) :
    ∫⁻ y, ENNReal.ofReal (heatKernel t y) * ENNReal.ofReal (heatKernel s (x - y)) =
      ENNReal.ofReal (heatKernel (t + s) x) := by
  have h := congrFun (heatKernel_convolution_heatKernel (E := E) ht hs) x
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] at h
  rw [← h, ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_integral_ne_zero (h ▸ (heatKernel_pos (add_pos ht hs) x).ne'))
    (Filter.Eventually.of_forall fun y ↦ (mul_pos (heatKernel_pos ht y)
      (heatKernel_pos hs (x - y))).le)]
  exact lintegral_congr fun y ↦ (ENNReal.ofReal_mul (heatKernel_pos ht y).le).symm

/-- The squared `L²` norm of `y ↦ K_t(x - y)` is `K_{2t}(0)`. -/
theorem lintegral_enorm_heatKernel_sub_sq {t : ℝ} (ht : 0 < t) (x : E) :
    ∫⁻ y, ‖heatKernel t (x - y)‖ₑ ^ 2 = ENNReal.ofReal (heatKernel (2 * t) (0 : E)) := by
  have h := lintegral_heatKernel_mul_heatKernel_sub ht ht (0 : E)
  simp only [zero_sub, heatKernel_neg, ← pow_two, ← two_mul] at h
  rw [lintegral_sub_left_eq_self (fun y ↦ ‖heatKernel t y‖ₑ ^ 2) x, ← h]
  simp only [Real.eNorm_of_nonneg (heatKernel_pos ht _).le]

/-- For `s, t > 0` the squared `L²` norm in `y` of the product `K_s(x - y) K_t(y - z)` of heat
kernels is `K_{s+t}(x - z)² K_{2st/(s+t)}(0)`. -/
theorem lintegral_enorm_heatKernel_sub_mul_heatKernel_sub_sq {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x z : E) :
    ∫⁻ y, ‖heatKernel s (x - y) * heatKernel t (y - z)‖ₑ ^ 2 =
      ‖heatKernel (s + t) (x - z)‖ₑ ^ 2 *
        ENNReal.ofReal (heatKernel (2 * (s * t / (s + t))) (0 : E)) := by
  simp only [heatKernel_sub_mul_heatKernel_sub hs ht, eNorm_mul, mul_pow]
  rw [lintegral_const_mul' _ _ (by finiteness), lintegral_enorm_heatKernel_sub_sq (by positivity)]

/-- **The heat flow of an exponential function.** For `t > 0`,
`∫ K_t(x - y) exp ⟪b, y⟫ dy = exp (⟪b, x⟫ + t ‖b‖²)`. -/
theorem integral_heatKernel_sub_mul_exp_inner {t : ℝ} (ht : 0 < t) (b x : E) :
    ∫ y, heatKernel t (x - y) * exp ⟪b, y⟫ = exp (⟪b, x⟫ + t * ‖b‖ ^ 2) := by
  -- the integrand is a multiple of a translated heat kernel
  have h (y : E) : heatKernel t (x - y) * exp ⟪b, y⟫ =
      exp (⟪b, x⟫ + t * ‖b‖ ^ 2) * heatKernel t (x + (2 * t) • b - y) := by
    rw [heatKernel_apply, heatKernel_apply, mul_assoc,
      mul_left_comm (exp (⟪b, x⟫ + t * ‖b‖ ^ 2)), ← exp_add, ← exp_add]
    congr 2
    rw [add_sub_right_comm, norm_add_sq_real, real_inner_smul_right,
      real_inner_comm b (x - y), inner_sub_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  simp only [h]
  rw [integral_const_mul, integral_sub_left_eq_self (fun y ↦ heatKernel t y),
    integral_heatKernel ht, mul_one]

/-- **The Fourier transform of the heat kernel.** In Mathlib's normalization
`𝓕 f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`, `𝓕 K_t(ξ) = exp(-4π² t ‖ξ‖²)` for `t > 0`. -/
theorem fourier_heatKernel {t : ℝ} (ht : 0 < t) (ξ : E) :
    𝓕 (fun x : E => (heatKernel t x : ℂ)) ξ = (exp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) := by
  set c : ℝ := (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hb : 0 < ((4 * t : ℝ)⁻¹ : ℂ).re := by
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
    positivity
  have hK : (fun x : E => (heatKernel t x : ℂ)) =
      (c : ℂ) • fun x => Complex.exp (-((4 * t : ℝ)⁻¹ : ℂ) * ‖x‖ ^ 2) := funext fun x => by
    rw [Pi.smul_apply, smul_eq_mul, heatKernel_apply, Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  -- The Fourier transform is homogeneous, and Mathlib computes it on a centred Gaussian.
  rw [hK, fourier_eq]
  simp_rw [Pi.smul_apply, smul_comm _ (c : ℂ), integral_smul, ← fourier_eq,
    fourier_gaussian_innerProductSpace hb, smul_eq_mul]
  -- Collect the normalizing constants: `(4πt)^(-n/2) (π / (4t)⁻¹)^(n/2) = 1`.
  have hpow : ((π : ℂ) / ((4 * t : ℝ) : ℂ)⁻¹) ^ ((Module.finrank ℝ E : ℂ) / 2) =
      ((4 * π * t) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) := by
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast
    congr 1
    field_simp
  have hexp : Complex.exp (-(π : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / ((4 * t : ℝ) : ℂ)⁻¹) =
      (exp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) := by
    rw [Complex.ofReal_exp]
    push_cast
    congr 1
    field_simp
  have hc : c * (4 * π * t) ^ ((Module.finrank ℝ E : ℝ) / 2) = 1 := by
    simp only [c, neg_div]
    rw [rpow_neg (by positivity), inv_mul_cancel₀ (by positivity)]
  rw [hpow, hexp, ← mul_assoc, ← Complex.ofReal_mul, hc, Complex.ofReal_one, one_mul]

/-- **The plane waves are eigenfunctions of the heat flow.** For `t > 0` and `ξ ∈ E`,
`K_t ⋆ exp (i ⟪ξ, ·⟫) = exp (-t ‖ξ‖²) exp (i ⟪ξ, ·⟫)`. -/
theorem heatKernel_convolution_cexp_inner {t : ℝ} (ht : 0 < t) (ξ x : E) :
    (heatKernel t ⋆ fun y ↦ Complex.exp (⟪ξ, y⟫ * Complex.I)) x =
      exp (-(t * ‖ξ‖ ^ 2)) • Complex.exp (⟪ξ, x⟫ * Complex.I) := by
  -- The integral is the Fourier transform of `K_t` at `ξ / 2π`.
  have hF := fourier_heatKernel ht ((2 * π)⁻¹ • ξ)
  rw [Real.fourier_eq'] at hF
  have hexp : -(4 * π ^ 2 * t * ‖(2 * π)⁻¹ • ξ‖ ^ 2) = -(t * ‖ξ‖ ^ 2) := by
    simp [norm_smul, mul_pow, abs_of_pos pi_pos]
    field_simp
    ring
  rw [hexp] at hF
  rw [convolution_lsmul, Complex.real_smul, ← hF, ← integral_mul_const]
  congr 1
  ext y
  have hphase : -2 * π * ⟪y, (2 * π)⁻¹ • ξ⟫ = -⟪ξ, y⟫ := by
    rw [inner_smul_right, real_inner_comm]
    field_simp
  simp only [hphase, Complex.real_smul, smul_eq_mul, inner_sub_right]
  push_cast
  rw [sub_mul, Complex.exp_sub]
  field_simp
  simp [mul_assoc, ← Complex.exp_add]

/-- **Real parts of the complex plane-wave identity.** If a real-linear functional `L` sends
`exp (i a)` to `φ a` for every `a`, then `K_t ⋆ φ ⟪ξ, ·⟫ = exp (-t ‖ξ‖²) φ ⟪ξ, ·⟫`: apply `L` to
`TauCeti.heatKernel_convolution_cexp_inner`. With `L = Im` and `L = Re` this gives the sine and
cosine plane waves. -/
private theorem heatKernel_convolution_comp_inner_of_clm {t : ℝ} (ht : 0 < t) (ξ x : E)
    (L : ℂ →L[ℝ] ℝ) {φ : ℝ → ℝ} (hφ : ∀ a : ℝ, L (Complex.exp (a * Complex.I)) = φ a) :
    (heatKernel t ⋆ fun y ↦ φ ⟪ξ, y⟫) x = exp (-(t * ‖ξ‖ ^ 2)) * φ ⟪ξ, x⟫ := by
  have hint : Integrable fun y ↦ heatKernel t y • Complex.exp (⟪ξ, x - y⟫ * Complex.I) :=
    (integrable_heatKernel ht).smul_of_top_left (memLp_top_of_bound
      (by fun_prop : Continuous fun y ↦ Complex.exp (⟪ξ, x - y⟫ * Complex.I)).aestronglyMeasurable
      1 (ae_of_all _ fun y ↦ by rw [Complex.norm_exp_ofReal_mul_I]))
  have h := congrArg L (heatKernel_convolution_cexp_inner ht ξ x)
  rw [convolution_lsmul, ← L.integral_comp_comm hint] at h
  simp only [map_smul, hφ, smul_eq_mul] at h
  rw [convolution_lsmul, ← h]
  simp only [smul_eq_mul]

/-- **The heat flow of a sine wave.** For `t > 0` and `ξ ∈ E`,
`K_t ⋆ sin ⟪ξ, ·⟫ = exp (-t ‖ξ‖²) sin ⟪ξ, ·⟫`. -/
theorem heatKernel_convolution_sin_inner {t : ℝ} (ht : 0 < t) (ξ x : E) :
    (heatKernel t ⋆ fun y ↦ sin ⟪ξ, y⟫) x = exp (-(t * ‖ξ‖ ^ 2)) * sin ⟪ξ, x⟫ :=
  heatKernel_convolution_comp_inner_of_clm ht ξ x Complex.imCLM fun a ↦ by
    rw [Complex.imCLM_apply, Complex.exp_ofReal_mul_I_im]

/-- **The cosine plane waves are eigenfunctions of the heat flow.** For `t > 0` and `ξ ∈ E`,
`K_t ⋆ cos ⟪ξ, ·⟫ = exp (-t ‖ξ‖²) cos ⟪ξ, ·⟫`. -/
theorem heatKernel_convolution_cos_inner {t : ℝ} (ht : 0 < t) (ξ x : E) :
    (heatKernel t ⋆ fun y ↦ cos ⟪ξ, y⟫) x = exp (-(t * ‖ξ‖ ^ 2)) * cos ⟪ξ, x⟫ :=
  heatKernel_convolution_comp_inner_of_clm ht ξ x Complex.reCLM fun a ↦ by
    rw [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re]

/-- **The heat kernel is the inverse Fourier transform of the heat symbol.** For `t > 0`,
`𝓕⁻ (ξ ↦ exp(-4π² t ‖ξ‖²)) = K_t`. This is Fourier inversion applied to
`TauCeti.fourier_heatKernel`. -/
theorem fourierInv_exp_neg_mul_norm_sq {t : ℝ} (ht : 0 < t) :
    𝓕⁻ (fun ξ : E ↦ ((exp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) : ℝ) : ℂ)) =
      fun x ↦ (heatKernel t x : ℂ) := by
  have hb : 0 < ((4 * π ^ 2 * t : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    positivity
  -- The symbol is the Fourier transform of `K_t`, and also the Schwartz Gaussian at `4π² t`.
  have hsym : (fun ξ : E ↦ ((exp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) : ℝ) : ℂ)) =
      𝓕 (fun x : E ↦ (heatKernel t x : ℂ)) :=
    funext fun ξ ↦ (fourier_heatKernel ht ξ).symm
  have hF : 𝓕 (fun x : E ↦ (heatKernel t x : ℂ)) =
      ⇑(SchwartzMap.gaussian (V := E) hb) := by
    rw [SchwartzMap.coe_gaussian_ofReal, hsym]
  rw [hsym]
  exact (Complex.continuous_ofReal.comp
    (contDiff_heatKernel (k := 0) t).continuous).fourierInv_fourier_eq
      (integrable_heatKernel ht).ofReal (hF ▸ (SchwartzMap.gaussian hb).integrable)

/-- **The Fourier transform of a heat convolution.** For integrable `f` and `t > 0`, the Fourier
integral of `K_t ⋆ f` is `exp(-4π² t ‖ξ‖²) • 𝓕 f ξ`. -/
theorem fourier_heatKernel_convolution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {t : ℝ} (ht : 0 < t) {f : E → F} (hf : Integrable f) (ξ : E) :
    𝓕 (heatKernel t ⋆ f) ξ = exp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) • 𝓕 f ξ := by
  rw [fourier_convolution_eq (integrable_heatKernel ht) hf, fourier_heatKernel ht,
    Complex.coe_smul]

/-- On `ℝ`, the heat kernel smoothing of a function supported in `[a, b]` is the Gaussian
transform `x ↦ ∫ y in a..b, (4πt)^(-1/2) g y exp (-(x - y)² / (4t))`. -/
theorem heatKernel_convolution_eq_intervalIntegral {t a b : ℝ} {g : ℝ → ℝ}
    (hgs : Function.support g ⊆ Set.Icc a b) (x : ℝ) :
    (heatKernel t ⋆ g) x =
      ∫ y in a..b, (4 * π * t) ^ (-(1 : ℝ) / 2) * g y * Real.exp (-(4 * t)⁻¹ * (x - y) ^ 2) := by
  rcases le_or_gt a b with hab | hab
  swap
  · -- An empty interval forces `g = 0`, and both sides vanish.
    have hg : g = 0 := Function.support_eq_empty_iff.1
      (Set.subset_empty_iff.1 ((hgs.trans (Set.Icc_eq_empty hab.not_ge).subset)))
    simp [hg]
  rw [convolution_lsmul_swap, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · congr 1
    funext y
    rw [heatKernel_apply, Module.finrank_self, Real.norm_eq_abs, sq_abs, smul_eq_mul,
      show -(x - y) ^ 2 / (4 * t) = -(4 * t)⁻¹ * (x - y) ^ 2 by ring, Nat.cast_one]
    ring
  · intro y hy
    rw [Function.notMem_support.1 fun h ↦ hy (hgs h), mul_zero, zero_mul]

end TauCeti
