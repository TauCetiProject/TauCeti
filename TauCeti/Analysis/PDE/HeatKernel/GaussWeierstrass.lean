/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# Gauss–Weierstrass integrals of measures of Gaussian growth

For a measure `ν` on a finite-dimensional real inner product space `E`, the
**Gauss–Weierstrass integral** of `ν` is `u(t, x) = ∫ K_t(x - y) dν(y)`, where `K_t` is the heat
kernel. For `ν = g dy` with a bounded density `g ≥ 0` this is the heat flow `K_t ⋆ g` of
`TauCeti.heatCauchyPotential`; here `ν` is only assumed to have Gaussian growth: the function
`y ↦ exp(-c ‖y‖²)` is `ν`-integrable for some real `c`. Such measures (and functions) are the
natural data of the Cauchy problem for the heat equation in Tychonoff's uniqueness class and of
Widder's representation of nonnegative solutions.

The basic estimate is that for `t > 0` and `4ct < 1` the quadratic
`y ↦ -‖x - y‖² / (4t) + c ‖y‖²` is bounded above by its maximum `c ‖x‖² / (1 - 4ct)`, so that

`K_t(x - y) ≤ (4πt)^(-n/2) exp(-c ‖y‖²) exp(c ‖x‖² / (1 - 4ct))`.

Hence `u(t, x)` is defined by an absolutely convergent integral, is nonnegative, and satisfies
`u(t, x) ≤ (4πt)^(-n/2) (∫ exp(-c ‖y‖²) dν) exp(c ‖x‖² / (1 - 4ct))`. For `c > 0` the time
`1/(4c)` is the lifespan: for `ν = exp(a y²) dy` on the line the integral blows up at `t = 1/(4a)`.

On the line we prove that `u` is smooth on the region `0 < t`, `4ct < 1` of space-time (for
`c > 0`, the strip `(0, 1/(4c)) × ℝ`), that its derivatives of every order are the integrals of
the derivatives of the kernel, and that it solves the heat equation `∂ₜu = ∂ₓ²u` there. On a
compact box `[t₁, t₂] × [-L, L]` with `0 < t₁` and `4ct₂ < 1`, every derivative of
`(t, x) ↦ K_t(x - y)` is bounded by a constant times `exp(-c y²)`: writing
`K_t(x - y) = exp(f(t, x))` with `f` a quadratic polynomial in `y` whose coefficients are smooth
in `(t, x)`, Faà di Bruno's estimate `norm_iteratedFDerivWithin_comp_le` bounds the `k`-th
derivative by `k! K_t(x - y) D^k` with `D` quadratic in `y`, and the polynomial factor is
absorbed by the Gaussian at a slightly faster rate `c' > c`. Mathlib's
`hasFTaylorSeriesUpToOn_integral_of_le_bound` then differentiates under the integral sign.

## Main declarations

* `TauCeti.gaussWeierstrass`: the Gauss–Weierstrass integral `∫ K_t(x - y) dν(y)`.
* `TauCeti.gaussWeierstrass_dirac`, `TauCeti.gaussWeierstrass_volume`: its values `K_t(x - x₀)` for
  the point mass at `x₀` and `1` for Lebesgue measure.
* `TauCeti.gaussWeierstrass_add_measure`, `TauCeti.gaussWeierstrass_smul_measure`: linearity in the
  measure.
* `TauCeti.heatKernel_sub_le_mul_exp`: the Gaussian-growth bound on the kernel.
* `TauCeti.exp_neg_mul_sq_le_mul_heatKernel`: conversely, the Gaussian weight `exp(-c ‖y‖²)` is at
  most a multiple of `K_t(y)` when `4ct ≥ 1`; `TauCeti.exp_neg_mul_sq_le_mul_heatKernel_real` is
  its form on the line.
* `TauCeti.heatKernel_sub_le_mul_exp_real`, `TauCeti.norm_heatKernel_sub_mul_exp_le_real`: on
  the line, the Gaussian-growth bound, and the resulting bound on `y ↦ K_t(x - y) exp(c y²)`.
* `TauCeti.integrable_heatKernel_sub`: the integral converges absolutely for `0 < t`, `4ct < 1`.
* `TauCeti.integrable_heatKernel_sub_of_forall`, `TauCeti.integrable_heatKernel_sub_of_forall_real`:
  for data of Gaussian growth at every rate it converges for all `t > 0`, and on the line for all
  real `t`.
* `TauCeti.measurable_gaussWeierstrass`: joint measurability in time and space.
* `TauCeti.gaussWeierstrass_le_of_le_smul_volume`: a density bounded by `C` gives the bound `C`.
* `TauCeti.gaussWeierstrass_nonneg`, `TauCeti.gaussWeierstrass_pos`, `TauCeti.gaussWeierstrass_le`:
  positivity and the growth bound.
* `TauCeti.contDiffOn_heatKernel_sub`: on the line, joint smoothness of `(t, x) ↦ K_t(x - y)`
  for `t > 0`.
* `TauCeti.contDiffOn_gaussWeierstrass`: on the line, joint smoothness in `(t, x)`.
* `TauCeti.iteratedFDeriv_gaussWeierstrass`: its derivatives are integrals of derivatives of the
  kernel, which are integrable by `TauCeti.integrable_iteratedFDeriv_heatKernel_sub`.
* `TauCeti.iteratedDeriv_gaussWeierstrass`, `TauCeti.iteratedDeriv_gaussWeierstrass_left`: the
  same for the derivatives in space and in time separately.
* `TauCeti.contDiff_gaussWeierstrass`: each time slice is smooth in space.
* `TauCeti.hasDerivAt_gaussWeierstrass`: **the heat equation** `∂ₜu(t, x) = ∂ₓ²u(t, x)`.

## References

* D. V. Widder, *Positive temperatures on an infinite rod*, Trans. Amer. Math. Soc. 55 (1944),
  85–95.
* S. Angenent, *The heat equation — existence and uniqueness*, lecture notes for Math 819,
  University of Wisconsin, 2016 (the existence theorem).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Real Set Filter Topology InnerProductSpace Laplacian
open scoped ContDiff NNReal Nat RealInnerProductSpace

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The heat kernel against a Gaussian weight.** For `t > 0` and `4ct < 1`,
`K_t(x - y) ≤ (4πt)^(-n/2) exp(-c ‖y‖²) exp(c ‖x‖² / (1 - 4ct))`: the quadratic
`y ↦ -‖x - y‖² / (4t) + c ‖y‖²` is at most `c ‖x‖² / (1 - 4ct)`, its value at
`y = x / (1 - 4ct)`. -/
theorem heatKernel_sub_le_mul_exp {t c : ℝ} (ht : 0 < t) (hct : 4 * c * t < 1) (x y : E) :
    heatKernel t (x - y) ≤ (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      exp (-c * ‖y‖ ^ 2) * exp (c * ‖x‖ ^ 2 / (1 - 4 * c * t)) := by
  have ha : 0 < 1 - 4 * c * t := by linarith
  -- The gap in the exponents is a square: `‖(1 - 4ct) y - x‖² / (4t (1 - 4ct))`.
  have hsq : ‖(1 - 4 * c * t) • y - x‖ ^ 2 =
      (1 - 4 * c * t) ^ 2 * ‖y‖ ^ 2 - 2 * (1 - 4 * c * t) * ⟪x, y⟫ + ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, real_inner_comm, Real.norm_eq_abs,
      abs_of_pos ha]
    ring
  have hgap : -c * ‖y‖ ^ 2 + c * ‖x‖ ^ 2 / (1 - 4 * c * t) - -‖x - y‖ ^ 2 / (4 * t) =
      ‖(1 - 4 * c * t) • y - x‖ ^ 2 / (4 * t * (1 - 4 * c * t)) := by
    rw [hsq, norm_sub_sq_real]
    set a := 1 - 4 * c * t with ha_def
    have ha' : a ≠ 0 := ha.ne'
    have ht' : t ≠ 0 := ht.ne'
    field_simp
    rw [ha_def]
    ring
  have hexp : -‖x - y‖ ^ 2 / (4 * t) ≤ -c * ‖y‖ ^ 2 + c * ‖x‖ ^ 2 / (1 - 4 * c * t) := by
    have : 0 ≤ ‖(1 - 4 * c * t) • y - x‖ ^ 2 / (4 * t * (1 - 4 * c * t)) := by positivity
    linarith
  rw [heatKernel_apply, mul_assoc ((4 * π * t) ^ _) (exp _) (exp _), ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 hexp) (by positivity)

/-- **A Gaussian weight below the heat kernel.** For `t > 0` and `4ct ≥ 1`, the weight
`exp(-c ‖y‖²)` is at most `(4πt)^(n/2) K_t(y)`, since then `c ‖y‖² ≥ ‖y‖² / (4t)`. -/
theorem exp_neg_mul_sq_le_mul_heatKernel {t c : ℝ} (ht : 0 < t) (hct : 1 ≤ 4 * c * t) (y : E) :
    exp (-c * ‖y‖ ^ 2) ≤ (4 * π * t) ^ ((Module.finrank ℝ E : ℝ) / 2) * heatKernel t y := by
  -- The normalising factors cancel, leaving a comparison of exponents.
  have hcancel : (4 * π * t) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) = 1 := by
    rw [neg_div, rpow_neg (by positivity), mul_inv_cancel₀ (by positivity)]
  have hexp : ‖y‖ ^ 2 / (4 * t) ≤ c * ‖y‖ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hct (sq_nonneg ‖y‖)]
  calc exp (-c * ‖y‖ ^ 2) ≤ exp (-‖y‖ ^ 2 / (4 * t)) := exp_le_exp.2 (by rw [neg_div]; linarith)
    _ = _ := by rw [heatKernel_apply, ← mul_assoc, hcancel, one_mul]

variable [MeasurableSpace E]

/-- The **Gauss–Weierstrass integral** `u(t, x) = ∫ K_t(x - y) dν(y)` of a measure `ν`, where `K_t`
is the heat kernel. It is meaningful for `t > 0` when the integral converges, for instance when
`y ↦ exp(-c ‖y‖²)` is `ν`-integrable and `4ct < 1` (`TauCeti.integrable_heatKernel_sub`);
otherwise it is `0` by the conventions of the Bochner integral. -/
def gaussWeierstrass (ν : Measure E) (t : ℝ) (x : E) : ℝ :=
  ∫ y, heatKernel t (x - y) ∂ν

/-- The defining formula of the Gauss–Weierstrass integral. -/
theorem gaussWeierstrass_def (ν : Measure E) (t : ℝ) (x : E) :
    gaussWeierstrass ν t x = ∫ y, heatKernel t (x - y) ∂ν :=
  (rfl)

variable {ν ν' : Measure E} {c t : ℝ}

/-- The Gauss–Weierstrass integral of a sum of two measures is the sum of the integrals, if both
converge. -/
theorem gaussWeierstrass_add_measure {x : E} (hν : Integrable (fun y ↦ heatKernel t (x - y)) ν)
    (hν' : Integrable (fun y ↦ heatKernel t (x - y)) ν') :
    gaussWeierstrass (ν + ν') t x = gaussWeierstrass ν t x + gaussWeierstrass ν' t x := by
  simp only [gaussWeierstrass_def, integral_add_measure hν hν']

/-- The Gauss–Weierstrass integral is homogeneous in the measure. -/
@[simp]
theorem gaussWeierstrass_smul_measure (C : ℝ≥0) (ν : Measure E) (t : ℝ) (x : E) :
    gaussWeierstrass (C • ν) t x = C * gaussWeierstrass ν t x := by
  simp only [gaussWeierstrass_def, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]

/-- The Gauss–Weierstrass integral is nonnegative at nonnegative times. -/
theorem gaussWeierstrass_nonneg (ht : 0 ≤ t) (x : E) : 0 ≤ gaussWeierstrass ν t x :=
  integral_nonneg fun _ ↦ by rw [heatKernel_apply]; positivity

/-- For `t > 0`, the Gauss–Weierstrass integral of a nonzero measure is positive at every point
where it converges. -/
theorem gaussWeierstrass_pos (hν₀ : ν ≠ 0) (ht : 0 < t) {x : E}
    (hν : Integrable (fun y ↦ heatKernel t (x - y)) ν) : 0 < gaussWeierstrass ν t x := by
  rw [gaussWeierstrass_def, integral_pos_iff_support_of_nonneg
    (fun y ↦ (heatKernel_pos ht (x - y)).le) hν,
    Function.support_eq_univ fun y ↦ (heatKernel_pos ht (x - y)).ne']
  exact Measure.measure_univ_pos.2 hν₀

variable [OpensMeasurableSpace E]

/-- The Gauss–Weierstrass integral of the point mass at `x₀` is the heat kernel centred at `x₀`. -/
@[simp]
theorem gaussWeierstrass_dirac (x₀ : E) (t : ℝ) (x : E) :
    gaussWeierstrass (.dirac x₀) t x = heatKernel t (x - x₀) := by
  rw [gaussWeierstrass_def, integral_dirac]

/-- The Gauss–Weierstrass integral of a measure of Gaussian growth converges absolutely: if
`y ↦ exp(-c ‖y‖²)` is `ν`-integrable, then so is `y ↦ K_t(x - y)` for `t > 0` and `4ct < 1`. -/
theorem integrable_heatKernel_sub (hν : Integrable (fun y ↦ exp (-c * ‖y‖ ^ 2)) ν) (ht : 0 < t)
    (hct : 4 * c * t < 1) (x : E) : Integrable (fun y ↦ heatKernel t (x - y)) ν := by
  refine ((hν.const_mul ((4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2))).mul_const
    (exp (c * ‖x‖ ^ 2 / (1 - 4 * c * t)))).mono' ?_ (ae_of_all _ fun y ↦ ?_)
  · exact (continuous_heatKernel_sub t x).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (heatKernel_pos ht _)]
    exact heatKernel_sub_le_mul_exp ht hct x y

/-- **The growth bound for the Gauss–Weierstrass integral.** If `y ↦ exp(-c ‖y‖²)` is
`ν`-integrable, then for `t > 0` and `4ct < 1`,
`u(t, x) ≤ (4πt)^(-n/2) (∫ exp(-c ‖y‖²) dν) exp(c ‖x‖² / (1 - 4ct))`. -/
theorem gaussWeierstrass_le (hν : Integrable (fun y ↦ exp (-c * ‖y‖ ^ 2)) ν) (ht : 0 < t)
    (hct : 4 * c * t < 1) (x : E) :
    gaussWeierstrass ν t x ≤ (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      (∫ y, exp (-c * ‖y‖ ^ 2) ∂ν) * exp (c * ‖x‖ ^ 2 / (1 - 4 * c * t)) := by
  rw [gaussWeierstrass_def, ← integral_const_mul, ← integral_mul_const]
  exact integral_mono (integrable_heatKernel_sub hν ht hct x)
    ((hν.const_mul _).mul_const _) fun y ↦ heatKernel_sub_le_mul_exp ht hct x y

/-- If `y ↦ exp(-c ‖y‖²)` is `ν`-integrable for every `c > 0`, then the Gauss–Weierstrass integral
of `ν` converges absolutely at every positive time. -/
theorem integrable_heatKernel_sub_of_forall
    (hν : ∀ c > 0, Integrable (fun y ↦ exp (-c * ‖y‖ ^ 2)) ν) (ht : 0 < t) (x : E) :
    Integrable (fun y ↦ heatKernel t (x - y)) ν := by
  refine integrable_heatKernel_sub (hν (1 / (8 * t)) (by positivity)) ht ?_ x
  field_simp
  norm_num

end General

section Measurability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-- The Gauss–Weierstrass integral of a measure is jointly measurable in time and space. The measure
is arbitrary: if the integral converges at one time and point where the kernel is not zero, then the
measure is σ-finite. -/
theorem measurable_gaussWeierstrass (ν : Measure E) :
    Measurable fun p : ℝ × E ↦ gaussWeierstrass ν p.1 p.2 := by
  simp only [gaussWeierstrass_def]
  by_cases hν : SFinite ν
  · have h : Measurable fun q : (ℝ × E) × E ↦ heatKernel q.1.1 (q.1.2 - q.2) :=
      measurable_fst.fst.heatKernel_sub measurable_fst.snd measurable_snd
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  · convert measurable_const (a := (0 : ℝ)) using 2 with p
    by_contra h
    simp only [heatKernel_apply, integral_const_mul] at h
    -- the integral of the exponential factor is not zero, so this factor is integrable
    have := Measure.sigmaFinite_of_integrable_exp
      (Integrable.of_integral_ne_zero (right_ne_zero_of_mul h))
    exact hν inferInstance

end Measurability

section Volume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} {t : ℝ}

/-- The Gauss–Weierstrass integral of Lebesgue measure is the constant `1`. -/
@[simp]
theorem gaussWeierstrass_volume (ht : 0 < t) (x : E) :
    gaussWeierstrass (volume : Measure E) t x = 1 := by
  rw [gaussWeierstrass_def, integral_sub_left_eq_self (heatKernel t) volume x,
    integral_heatKernel ht]

/-- The Gauss–Weierstrass integral of a measure with density at most `C` is at most `C`. -/
theorem gaussWeierstrass_le_of_le_smul_volume {C : ℝ≥0} (hν : ν ≤ C • volume) (ht : 0 < t)
    (x : E) : gaussWeierstrass ν t x ≤ C := by
  rw [← mul_one (C : ℝ), ← gaussWeierstrass_volume ht x, ← gaussWeierstrass_smul_measure,
    gaussWeierstrass_def, gaussWeierstrass_def]
  exact integral_mono_measure hν (.of_forall fun y ↦ (heatKernel_pos ht _).le)
    ((integrable_heatKernel ht).comp_sub_left x).smul_measure_nnreal

end Volume

/-! ### Smoothness and the heat equation on the line -/

section Line

variable {ν : Measure ℝ} {c : ℝ}

/-- **A Gaussian weight below the heat kernel on the line.** For `t > 0` and `4ct ≥ 1`, the
weight `exp(-c y²)` is at most `(4πt)^(1/2) K_t(y)`. -/
theorem exp_neg_mul_sq_le_mul_heatKernel_real {t : ℝ} (ht : 0 < t) (hct : 1 ≤ 4 * c * t)
    (y : ℝ) : exp (-c * y ^ 2) ≤ (4 * π * t) ^ ((1 : ℝ) / 2) * heatKernel t y := by
  simpa only [Real.norm_eq_abs, sq_abs, Module.finrank_self, Nat.cast_one] using
    exp_neg_mul_sq_le_mul_heatKernel ht hct y

/-- The Gaussian-growth bound on the heat kernel, on the line: for `t > 0` and `4ct < 1`,
`K_t(x - y) ≤ (4πt)^(-1/2) exp(-c y²) exp(c x² / (1 - 4ct))`. -/
theorem heatKernel_sub_le_mul_exp_real {t : ℝ} (ht : 0 < t) (hct : 4 * c * t < 1) (x y : ℝ) :
    heatKernel t (x - y) ≤
      (4 * π * t) ^ (-(1 : ℝ) / 2) * exp (-c * y ^ 2) * exp (c * x ^ 2 / (1 - 4 * c * t)) := by
  have h := heatKernel_sub_le_mul_exp ht hct x y
  rwa [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs] at h

/-- On the line the Gauss–Weierstrass integral is zero at nonpositive times, since the kernel is. -/
@[simp]
theorem gaussWeierstrass_real_of_nonpos {t : ℝ} (ht : t ≤ 0) (ν : Measure ℝ) (x : ℝ) :
    gaussWeierstrass ν t x = 0 := by
  simp [gaussWeierstrass_def, ht]

/-- If `y ↦ exp(-c y²)` is `ν`-integrable for every `c > 0`, then on the line the Gauss–Weierstrass
integral of `ν` converges absolutely at every real time, since the kernel is zero for `t ≤ 0`. -/
theorem integrable_heatKernel_sub_of_forall_real
    (hν : ∀ c > 0, Integrable (fun y ↦ exp (-c * y ^ 2)) ν) (t x : ℝ) :
    Integrable (fun y ↦ heatKernel t (x - y)) ν := by
  rcases le_or_gt t 0 with ht | ht
  · simp [ht]
  · exact integrable_heatKernel_sub_of_forall (by simpa using hν) ht x

/-- For `t > 0` and `4ct < 1`, the function `y ↦ K_t(x - y) exp(c y²)` is bounded by
`(4πt)^(-1/2) exp(c x² / (1 - 4ct))`. -/
theorem norm_heatKernel_sub_mul_exp_le_real {t : ℝ} (ht : 0 < t) (hct : 4 * c * t < 1)
    (x y : ℝ) :
    ‖heatKernel t (x - y) * exp (c * y ^ 2)‖ ≤
      (4 * π * t) ^ (-(1 : ℝ) / 2) * exp (c * x ^ 2 / (1 - 4 * c * t)) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_pos ht _).le (exp_pos _).le)]
  calc heatKernel t (x - y) * exp (c * y ^ 2)
      ≤ (4 * π * t) ^ (-(1 : ℝ) / 2) * exp (-c * y ^ 2) *
          exp (c * x ^ 2 / (1 - 4 * c * t)) * exp (c * y ^ 2) :=
        mul_le_mul_of_nonneg_right (heatKernel_sub_le_mul_exp_real ht hct x y) (exp_pos _).le
    _ = (4 * π * t) ^ (-(1 : ℝ) / 2) * exp (c * x ^ 2 / (1 - 4 * c * t)) := by
        linear_combination (4 * π * t) ^ (-(1 : ℝ) / 2) * exp (c * x ^ 2 / (1 - 4 * c * t)) *
          exp_mul_sq_mul_exp_neg_mul_sq c y

/-- Below an admissible rate `c` at time `t₂` there is room for a faster nonnegative rate
`c' > c` that is still admissible at time `t₂`. -/
private theorem exists_lt_rate {t₂ : ℝ} (ht₂ : 0 < t₂) (hct₂ : 4 * c * t₂ < 1) :
    ∃ c', c < c' ∧ 0 ≤ c' ∧ 4 * c' * t₂ < 1 := by
  set c₀ := max c 0
  have hc₀ : 4 * c₀ * t₂ < 1 := by
    rcases le_total c 0 with h | h
    · simp [c₀, max_eq_right h]
    · simpa [c₀, max_eq_left h] using hct₂
  have hgap : 0 < (1 - 4 * c₀ * t₂) / (8 * t₂) := div_pos (by linarith) (by positivity)
  refine ⟨c₀ + (1 - 4 * c₀ * t₂) / (8 * t₂), by linarith [le_max_left c 0],
    by linarith [le_max_right c 0], ?_⟩
  have : 4 * (c₀ + (1 - 4 * c₀ * t₂) / (8 * t₂)) * t₂ = (1 + 4 * c₀ * t₂) / 2 := by
    field_simp; ring
  linarith

/-- On a time interval `[t₁, t₂]` with `0 < t₁` and `4ct₂ < 1` and for `|x| ≤ L`, the kernel
`K_t(x - y)` times any polynomial weight `(1 + y²)ⁿ` is at most a constant times `exp(-c y²)`. -/
private theorem exists_one_add_sq_pow_mul_heatKernel_sub_le {t₁ t₂ L : ℝ} (ht₁ : 0 < t₁)
    (ht₁₂ : t₁ ≤ t₂) (hct₂ : 4 * c * t₂ < 1) (n : ℕ) :
    ∃ C, ∀ t ∈ Icc t₁ t₂, ∀ x, |x| ≤ L → ∀ y,
      (1 + y ^ 2) ^ n * heatKernel t (x - y) ≤ C * exp (-c * y ^ 2) := by
  have ht₂ : 0 < t₂ := ht₁.trans_le ht₁₂
  obtain ⟨c', hcc', hc', hct'⟩ := exists_lt_rate ht₂ hct₂
  have hden : 0 < 1 - 4 * c' * t₂ := by linarith
  refine ⟨(t₂ / t₁) ^ ((1 : ℝ) / 2) * (4 * π * t₂) ^ (-(1 : ℝ) / 2) *
      exp (c' * L ^ 2 / (1 - 4 * c' * t₂)) * (n ! * exp (c' - c) / (c' - c) ^ n), ?_⟩
  rintro t ⟨ht₁t, htt₂⟩ x hx y
  have ht : 0 < t := ht₁.trans_le ht₁t
  -- Pass from time `t` to time `t₂`, then use the Gaussian-growth bound at the rate `c'`.
  have h₁ : heatKernel t (x - y) ≤ (t₂ / t₁) ^ ((1 : ℝ) / 2) * heatKernel t₂ (x - y) := by
    have h := heatKernel_le_mul_heatKernel ht htt₂ (x - y)
    rw [Module.finrank_self, Nat.cast_one] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (heatKernel_pos ht₂ _).le)
    gcongr
  have h₂ := heatKernel_sub_le_mul_exp ht₂ hct' x y
  rw [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs] at h₂
  have hxL : c' * x ^ 2 / (1 - 4 * c' * t₂) ≤ c' * L ^ 2 / (1 - 4 * c' * t₂) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2) hc') hden.le
  -- The polynomial weight is absorbed by the Gaussian factor `exp(-(c' - c) y²)`.
  have h₃ : (1 + y ^ 2) ^ n * exp (-(c' - c) * y ^ 2) ≤ n ! * exp (c' - c) / (c' - c) ^ n := by
    calc (1 + y ^ 2) ^ n * exp (-(c' - c) * y ^ 2)
        = (1 + y ^ 2) ^ n * exp (-(c' - c) * (1 + y ^ 2)) * exp (c' - c) := by
          rw [mul_assoc, ← exp_add]; congr 2; ring
      _ ≤ n ! / (c' - c) ^ n * exp (c' - c) := by
          gcongr
          exact pow_mul_exp_neg_mul_le (sub_pos.2 hcc') (by positivity) n
      _ = _ := by ring
  have hsplit : exp (-c' * y ^ 2) = exp (-(c' - c) * y ^ 2) * exp (-c * y ^ 2) := by
    rw [← exp_add]; ring_nf
  calc (1 + y ^ 2) ^ n * heatKernel t (x - y)
      ≤ (1 + y ^ 2) ^ n * ((t₂ / t₁) ^ ((1 : ℝ) / 2) * ((4 * π * t₂) ^ (-(1 : ℝ) / 2) *
          exp (-c' * y ^ 2) * exp (c' * L ^ 2 / (1 - 4 * c' * t₂)))) := by
        gcongr
        exact h₁.trans (mul_le_mul_of_nonneg_left (h₂.trans
          (mul_le_mul_of_nonneg_left (exp_le_exp.2 hxL) (by positivity))) (by positivity))
    _ = (t₂ / t₁) ^ ((1 : ℝ) / 2) * (4 * π * t₂) ^ (-(1 : ℝ) / 2) *
          exp (c' * L ^ 2 / (1 - 4 * c' * t₂)) *
          ((1 + y ^ 2) ^ n * exp (-(c' - c) * y ^ 2)) * exp (-c * y ^ 2) := by
        rw [hsplit]; ring
    _ ≤ _ := by gcongr

/-- The open half-plane `0 < t` of space-time. -/
private theorem isOpen_setOf_fst_pos : IsOpen {q : ℝ × ℝ | 0 < q.1} :=
  isOpen_lt continuous_const continuous_fst

/-- The open region `0 < t`, `4ct < 1` of space-time. -/
theorem isOpen_setOf_fst_pos_and_mul_fst_lt_one :
    IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 4 * c * p.1 < 1} :=
  isOpen_setOf_fst_pos.inter
    (isOpen_lt (continuous_const.mul continuous_fst) continuous_const)

/-- The exponent of the kernel `(t, x) ↦ K_t(x - y)` for `t > 0`: a quadratic polynomial in `y`
whose coefficients are smooth in `(t, x)`. -/
private def heatExponent (y : ℝ) (q : ℝ × ℝ) : ℝ :=
  log (4 * π * q.1) * (-1 / 2) - q.2 ^ 2 / (4 * q.1) + y * (q.2 / (2 * q.1)) +
    y ^ 2 * (-1 / (4 * q.1))

/-- For `t > 0` the kernel is the exponential of `heatExponent`. -/
private theorem heatKernel_sub_eq_exp {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    heatKernel t (x - y) = exp (heatExponent y (t, x)) := by
  rw [heatKernel_apply, Module.finrank_self, Nat.cast_one, rpow_def_of_pos (by positivity),
    ← exp_add, Real.norm_eq_abs, sq_abs, heatExponent]
  congr 1
  field_simp
  ring

/-- The three coefficients of `heatExponent` are smooth on `t > 0`. -/
private theorem contDiffOn_heatExponent_coefficients :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ log (4 * π * q.1) * (-1 / 2) - q.2 ^ 2 / (4 * q.1))
      {q | 0 < q.1} ∧
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ q.2 / (2 * q.1)) {q | 0 < q.1} ∧
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ -1 / (4 * q.1)) {q | 0 < q.1} := by
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩ <;>
  · have hq : (0 : ℝ) < q.1 := hq
    apply ContDiffAt.contDiffWithinAt
    have h4 : 4 * π * q.1 ≠ 0 := by positivity
    fun_prop (disch := positivity)

/-- `heatExponent y` is smooth on `t > 0`. -/
private theorem contDiffOn_heatExponent (y : ℝ) :
    ContDiffOn ℝ ∞ (heatExponent y) {q | 0 < q.1} := by
  obtain ⟨hA, hB, hC⟩ := contDiffOn_heatExponent_coefficients
  exact (hA.add (contDiffOn_const.mul hB)).add (contDiffOn_const.mul hC)

/-- **Joint smoothness of the heat kernel.** On the half-plane `t > 0` of space-time, the kernel
`(t, x) ↦ K_t(x - y)` is smooth. -/
theorem contDiffOn_heatKernel_sub (y : ℝ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ heatKernel q.1 (q.2 - y)) {q | 0 < q.1} :=
  (contDiffOn_heatExponent y).exp.congr fun q hq ↦ heatKernel_sub_eq_exp hq q.2 y

/-- The kernel `(t, x) ↦ K_t(x - y)` is smooth at each point with `t > 0`. -/
private theorem contDiffAt_heatKernel_sub {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ heatKernel q.1 (q.2 - y)) (t, x) :=
  (contDiffOn_heatKernel_sub y).contDiffAt (isOpen_setOf_fst_pos.mem_nhds ht)

/-- On a box `[t₁, t₂] × [-L, L]` with `0 < t₁`, the derivatives of `heatExponent y` of order at
most `n` are bounded by `M (1 + y²)`, with `M` independent of `y`. -/
private theorem exists_norm_iteratedFDeriv_heatExponent_le {t₁ t₂ L : ℝ} (ht₁ : 0 < t₁)
    (n : ℕ) : ∃ M, 0 ≤ M ∧ ∀ p ∈ Icc t₁ t₂ ×ˢ Icc (-L) L, ∀ y, ∀ i ≤ n,
      ‖iteratedFDeriv ℝ i (heatExponent y) p‖ ≤ M * (1 + y ^ 2) := by
  set U : Set (ℝ × ℝ) := {q | 0 < q.1}
  have hU : IsOpen U := isOpen_setOf_fst_pos
  obtain ⟨hA, hB, hC⟩ := contDiffOn_heatExponent_coefficients
  set A : ℝ × ℝ → ℝ := fun q ↦ log (4 * π * q.1) * (-1 / 2) - q.2 ^ 2 / (4 * q.1)
  set B : ℝ × ℝ → ℝ := fun q ↦ q.2 / (2 * q.1)
  set Cf : ℝ × ℝ → ℝ := fun q ↦ -1 / (4 * q.1)
  have hKU : Icc t₁ t₂ ×ˢ Icc (-L) L ⊆ U := fun q hq ↦ ht₁.trans_le hq.1.1
  have hcont : ∀ g : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ g U → ∀ i : ℕ,
      ContinuousOn (fun q ↦ ‖iteratedFDeriv ℝ i g q‖) U := fun g hg i ↦
    (ContinuousOn.continuousOn_iteratedFDeriv hg hU (by exact_mod_cast le_top)).norm
  -- A common bound for the derivatives of order `≤ n` of the three coefficients on the box.
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := fun q ↦ ∑ i ∈ Finset.range (n + 1),
      (‖iteratedFDeriv ℝ i A q‖ + ‖iteratedFDeriv ℝ i B q‖ + ‖iteratedFDeriv ℝ i Cf q‖))
    (continuousOn_finsetSum _ fun i _ ↦
      (((hcont A hA i).add (hcont B hB i)).add (hcont Cf hC i)).mono hKU)
  refine ⟨max M 0, le_max_right _ _, fun p hp y i hi ↦ ?_⟩
  have hpU : p ∈ U := hKU hp
  have hMi : ‖iteratedFDeriv ℝ i A p‖ + ‖iteratedFDeriv ℝ i B p‖ +
      ‖iteratedFDeriv ℝ i Cf p‖ ≤ max M 0 := by
    have hsum := hM p hp
    rw [Real.norm_eq_abs] at hsum
    exact (Finset.single_le_sum (f := fun i ↦ ‖iteratedFDeriv ℝ i A p‖ +
        ‖iteratedFDeriv ℝ i B p‖ + ‖iteratedFDeriv ℝ i Cf p‖)
        (fun j _ ↦ by positivity) (Finset.mem_range_succ_iff.2 hi)).trans
      (((le_abs_self _).trans hsum).trans (le_max_left _ _))
  -- Split the derivative of `A + y B + y² Cf` along its three terms.
  have hAt : ∀ g : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ g U → ContDiffAt ℝ i g p := fun g hg ↦
    ((hg.contDiffAt (hU.mem_nhds hpU)).of_le (by exact_mod_cast le_top))
  have heq : iteratedFDeriv ℝ i (heatExponent y) p = iteratedFDeriv ℝ i A p +
      y • iteratedFDeriv ℝ i B p + y ^ 2 • iteratedFDeriv ℝ i Cf p := by
    -- `heatExponent y` unfolds to `A + y • B + y² • Cf`, the pointwise operations being `rfl`.
    rw [show heatExponent y = A + y • B + y ^ 2 • Cf from rfl, iteratedFDeriv_add_apply
        (show ContDiffAt ℝ i (A + y • B) p from (hAt A hA).add ((hAt B hB).const_smul y))
        (show ContDiffAt ℝ i (y ^ 2 • Cf) p from (hAt Cf hC).const_smul (y ^ 2)),
      iteratedFDeriv_add_apply (hAt A hA)
        (show ContDiffAt ℝ i (y • B) p from (hAt B hB).const_smul y),
      iteratedFDeriv_const_smul_apply (hAt B hB), iteratedFDeriv_const_smul_apply (hAt Cf hC)]
  have hy : |y| ≤ 1 + y ^ 2 := by nlinarith [abs_nonneg y, sq_abs y]
  calc ‖iteratedFDeriv ℝ i (heatExponent y) p‖
      ≤ ‖iteratedFDeriv ℝ i A p‖ + |y| * ‖iteratedFDeriv ℝ i B p‖ +
          y ^ 2 * ‖iteratedFDeriv ℝ i Cf p‖ := by
        rw [heq]
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
        · rw [norm_smul, Real.norm_eq_abs]
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg y)]
    _ ≤ max M 0 * (1 + y ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_right hy (norm_nonneg (iteratedFDeriv ℝ i B p)),
          mul_le_mul_of_nonneg_left hMi (by positivity : (0 : ℝ) ≤ 1 + y ^ 2),
          mul_nonneg (sq_nonneg y) (norm_nonneg (iteratedFDeriv ℝ i A p)),
          norm_nonneg (iteratedFDeriv ℝ i Cf p)]

/-- **Gaussian bounds on the space-time derivatives of the kernel.** On a box
`[t₁, t₂] × [-L, L]` with `0 < t₁` and `4ct₂ < 1`, every derivative of `(t, x) ↦ K_t(x - y)` is at
most a constant times `exp(-c y²)`. -/
private theorem exists_norm_iteratedFDeriv_heatKernel_sub_le {t₁ t₂ L : ℝ} (ht₁ : 0 < t₁)
    (ht₁₂ : t₁ ≤ t₂) (hct₂ : 4 * c * t₂ < 1) (n : ℕ) :
    ∃ C, ∀ p ∈ Icc t₁ t₂ ×ˢ Icc (-L) L, ∀ y,
      ‖iteratedFDeriv ℝ n (fun q : ℝ × ℝ ↦ heatKernel q.1 (q.2 - y)) p‖ ≤
        C * exp (-c * y ^ 2) := by
  set U : Set (ℝ × ℝ) := {q | 0 < q.1}
  have hU : IsOpen U := isOpen_setOf_fst_pos
  obtain ⟨M, hM0, hM⟩ := exists_norm_iteratedFDeriv_heatExponent_le (t₂ := t₂) (L := L) ht₁ n
  obtain ⟨C₀, hC₀⟩ := exists_one_add_sq_pow_mul_heatKernel_sub_le (L := L) ht₁ ht₁₂ hct₂ n
  refine ⟨n ! * (M + 1) ^ n * C₀, fun p hp y ↦ ?_⟩
  have hpU : p ∈ U := ht₁.trans_le hp.1.1
  -- Faà di Bruno for `exp ∘ heatExponent y`, with `D = (M + 1) (1 + y²) ≥ 1` bounding the
  -- derivatives of the exponent and `exp (heatExponent y p)` the kernel itself.
  set D : ℝ := (M + 1) * (1 + y ^ 2)
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by linarith) (by nlinarith)
  have hfD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i (heatExponent y) U p‖ ≤ D ^ i := by
    intro i hi1 hin
    rw [iteratedFDerivWithin_of_isOpen i hU hpU]
    refine ((hM p hp y i hin).trans ?_).trans (le_self_pow₀ hD1 (by omega))
    simp only [D]
    nlinarith [sq_nonneg y]
  have hexp : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i exp univ (heatExponent y p)‖ ≤
      exp (heatExponent y p) := by
    intro i _
    rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_eq_iterate, iter_deriv_exp, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  have hFaa := norm_iteratedFDerivWithin_comp_le (g := exp) contDiff_exp.contDiffOn
    (contDiffOn_heatExponent y) (n := n) (by exact_mod_cast le_top) uniqueDiffOn_univ
    hU.uniqueDiffOn (mapsTo_univ _ _) hpU hexp hfD
  rw [← iteratedFDerivWithin_of_isOpen n hU hpU, iteratedFDerivWithin_congr
    (f := exp ∘ heatExponent y) (fun q hq ↦ heatKernel_sub_eq_exp hq q.2 y) hpU]
  refine hFaa.trans ?_
  have hb := hC₀ p.1 ⟨hp.1.1, hp.1.2⟩ p.2 (abs_le.2 hp.2) y
  rw [← heatKernel_sub_eq_exp hpU]
  calc (n ! : ℝ) * heatKernel p.1 (p.2 - y) * D ^ n
      = n ! * (M + 1) ^ n * ((1 + y ^ 2) ^ n * heatKernel p.1 (p.2 - y)) := by
        simp only [D, mul_pow]; ring
    _ ≤ n ! * (M + 1) ^ n * (C₀ * exp (-c * y ^ 2)) := by gcongr
    _ = _ := by ring

/-- The derivatives of `(t, x) ↦ K_t(x - y)` at a point with `t > 0` are measurable in `y`. -/
private theorem aestronglyMeasurable_iteratedFDeriv_heatKernel_sub (i : ℕ) {p : ℝ × ℝ}
    (hp : 0 < p.1) : AEStronglyMeasurable
      (fun y ↦ iteratedFDeriv ℝ i (fun q : ℝ × ℝ ↦ heatKernel q.1 (q.2 - y)) p) ν := by
  -- The kernel for `y` is the kernel for `0` translated by `(0, y)`.
  have htrans : ∀ y : ℝ, iteratedFDeriv ℝ i (fun q : ℝ × ℝ ↦ heatKernel q.1 (q.2 - y)) p =
      iteratedFDeriv ℝ i (fun q : ℝ × ℝ ↦ heatKernel q.1 (q.2 - 0)) (p - (0, y)) := by
    intro y
    rw [← iteratedFDeriv_comp_sub]
    congr 1
    funext q
    simp
  simp_rw [htrans]
  refine (ContinuousOn.comp_continuous (s := {q : ℝ × ℝ | 0 < q.1})
    (ContinuousOn.continuousOn_iteratedFDeriv (contDiffOn_heatKernel_sub 0)
      isOpen_setOf_fst_pos (by exact_mod_cast le_top))
    (by fun_prop) fun y ↦ ?_).aestronglyMeasurable
  simpa using hp

/-- Around each point of the region `0 < t`, `4ct < 1`, the Gauss–Weierstrass integral has the
integrated derivatives of the kernel as Taylor series, and these integrals converge. -/
private theorem exists_hasFTaylorSeriesUpToOn_gaussWeierstrass
    (hν : Integrable (fun y ↦ exp (-c * y ^ 2)) ν) {p₀ : ℝ × ℝ} (hp₀ : 0 < p₀.1)
    (hcp₀ : 4 * c * p₀.1 < 1) :
    ∃ s : Set (ℝ × ℝ), IsOpen s ∧ p₀ ∈ s ∧
      (∀ i : ℕ, ∀ p ∈ s, Integrable
        (fun y ↦ iteratedFDeriv ℝ i (fun q : ℝ × ℝ ↦ heatKernel q.1 (q.2 - y)) p) ν) ∧
      HasFTaylorSeriesUpToOn ∞ (Function.uncurry (gaussWeierstrass ν))
        (fun p i ↦ ∫ y, iteratedFDeriv ℝ i (fun q : ℝ × ℝ ↦ heatKernel q.1 (q.2 - y)) p ∂ν)
        s := by
  -- A box `(t₀/2, t₂) × (-L, L)` around `p₀` whose closure stays in the region.
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const hcp₀ :
      ∀ᶠ s in 𝓝 p₀.1, 4 * c * s < 1)
  set t₂ := p₀.1 + ε / 2
  have hct₂ : 4 * c * t₂ < 1 := hball (by simp [abs_of_pos hε]; linarith)
  set L := |p₀.2| + 1
  set s : Set (ℝ × ℝ) := Ioo (p₀.1 / 2) t₂ ×ˢ Ioo (-L) L
  have hs : IsOpen s := isOpen_Ioo.prod isOpen_Ioo
  have hp₀s : p₀ ∈ s := ⟨⟨by linarith, by simp only [t₂]; linarith⟩,
    ⟨by linarith [neg_abs_le p₀.2], by linarith [le_abs_self p₀.2]⟩⟩
  have hsU : ∀ p ∈ s, 0 < p.1 := fun p hp ↦ (half_pos hp₀).trans hp.1.1
  -- Every derivative of the kernel is dominated on the box by `C i * exp(-c y²)`.
  choose C hC using fun i ↦ exists_norm_iteratedFDeriv_heatKernel_sub_le (L := L) (n := i)
    (half_pos hp₀) (by simp only [t₂]; linarith) hct₂
  have hbound : ∀ i : ℕ, ∀ p ∈ s, ∀ y, ‖iteratedFDeriv ℝ i
      (fun q : ℝ × ℝ ↦ heatKernel q.1 (q.2 - y)) p‖ ≤ C i * exp (-c * y ^ 2) :=
    fun i p hp y ↦ hC i p (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hp) y
  refine ⟨s, hs, hp₀s, fun i p hp ↦ (hν.const_mul (C i)).mono'
    (aestronglyMeasurable_iteratedFDeriv_heatKernel_sub i (hsU p hp))
    (ae_of_all _ fun y ↦ hbound i p hp y), ?_⟩
  have hfun : Function.uncurry (gaussWeierstrass ν) =
      fun p : ℝ × ℝ ↦ ∫ y, heatKernel p.1 (p.2 - y) ∂ν :=
    funext fun p ↦ gaussWeierstrass_def ν p.1 p.2
  rw [hfun]
  refine hasFTaylorSeriesUpToOn_integral_of_le_bound hs
    (fun p hp i _ ↦ aestronglyMeasurable_iteratedFDeriv_heatKernel_sub i (hsU p hp))
    (ae_of_all _ fun y p hp i _ ↦ hbound i p hp y) (fun i _ ↦ hν.const_mul (C i))
    (ae_of_all _ fun y ↦ ?_)
  exact (((contDiffOn_heatKernel_sub y).mono hsU).ftaylorSeriesWithin
    hs.uniqueDiffOn).congr_series fun i _ p hp ↦ iteratedFDerivWithin_of_isOpen i hs hp

/-- **Smoothness of the Gauss–Weierstrass integral.** If `y ↦ exp(-c y²)` is `ν`-integrable, then
`(t, x) ↦ ∫ K_t(x - y) dν(y)` is smooth on the region `0 < t`, `4ct < 1` (for `c > 0`, the strip
`(0, 1/(4c)) × ℝ`). -/
theorem contDiffOn_gaussWeierstrass (hν : Integrable (fun y ↦ exp (-c * y ^ 2)) ν) :
    ContDiffOn ℝ ∞ (Function.uncurry (gaussWeierstrass ν))
      {p : ℝ × ℝ | 0 < p.1 ∧ 4 * c * p.1 < 1} := by
  refine contDiffOn_of_locally_contDiffOn fun p hp ↦ ?_
  obtain ⟨s, hs, hps, -, hT⟩ := exists_hasFTaylorSeriesUpToOn_gaussWeierstrass hν hp.1 hp.2
  exact ⟨s, hs, hps, hT.contDiffOn.mono inter_subset_right⟩

/-- **Differentiation under the integral sign.** If `y ↦ exp(-c y²)` is `ν`-integrable, then at
every point `p = (t, x)` with `0 < t` and `4ct < 1`, each derivative of the Gauss–Weierstrass
integral is the integral of the corresponding derivative of `(t, x) ↦ K_t(x - y)`. -/
theorem iteratedFDeriv_gaussWeierstrass (hν : Integrable (fun y ↦ exp (-c * y ^ 2)) ν)
    {p : ℝ × ℝ} (hp : 0 < p.1) (hcp : 4 * c * p.1 < 1) (i : ℕ) :
    iteratedFDeriv ℝ i (Function.uncurry (gaussWeierstrass ν)) p =
      ∫ y, iteratedFDeriv ℝ i (fun q : ℝ × ℝ ↦ heatKernel q.1 (q.2 - y)) p ∂ν := by
  obtain ⟨s, hs, hps, -, hT⟩ := exists_hasFTaylorSeriesUpToOn_gaussWeierstrass hν hp hcp
  rw [← iteratedFDerivWithin_of_isOpen i hs hps,
    hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast le_top) hs.uniqueDiffOn hps]

/-- If `y ↦ exp(-c y²)` is `ν`-integrable, then the derivatives of `(t, x) ↦ K_t(x - y)` at a
point with `0 < t`, `4ct < 1` are `ν`-integrable in `y`. -/
theorem integrable_iteratedFDeriv_heatKernel_sub
    (hν : Integrable (fun y ↦ exp (-c * y ^ 2)) ν) {p : ℝ × ℝ} (hp : 0 < p.1)
    (hcp : 4 * c * p.1 < 1) (i : ℕ) :
    Integrable (fun y ↦ iteratedFDeriv ℝ i (fun q : ℝ × ℝ ↦ heatKernel q.1 (q.2 - y)) p) ν := by
  obtain ⟨s, -, hps, hint, -⟩ := exists_hasFTaylorSeriesUpToOn_gaussWeierstrass hν hp hcp
  exact hint i p hps

/-- The Gauss–Weierstrass integral is smooth at each point of the region `0 < t`, `4ct < 1`. -/
private theorem contDiffAt_gaussWeierstrass (hν : Integrable (fun y ↦ exp (-c * y ^ 2)) ν)
    {t : ℝ} (ht : 0 < t) (hct : 4 * c * t < 1) (x : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (gaussWeierstrass ν)) (t, x) :=
  (contDiffOn_gaussWeierstrass hν).contDiffAt
    (isOpen_setOf_fst_pos_and_mul_fst_lt_one.mem_nhds ⟨ht, hct⟩)

/-- Evaluated on vectors, each derivative of the Gauss–Weierstrass integral at a point with `0 < t`,
`4ct < 1` is the integral of the corresponding derivative of the kernel. -/
private theorem iteratedFDeriv_gaussWeierstrass_apply
    (hν : Integrable (fun y ↦ exp (-c * y ^ 2)) ν) {t : ℝ} (ht : 0 < t) (hct : 4 * c * t < 1)
    (x : ℝ) {m : ℕ} (v : Fin m → ℝ × ℝ) :
    iteratedFDeriv ℝ m (Function.uncurry (gaussWeierstrass ν)) (t, x) v =
      ∫ y, iteratedFDeriv ℝ m (fun q : ℝ × ℝ ↦ heatKernel q.1 (q.2 - y)) (t, x) v ∂ν := by
  rw [iteratedFDeriv_gaussWeierstrass hν ht hct, ContinuousMultilinearMap.integral_apply
    (integrable_iteratedFDeriv_heatKernel_sub hν ht hct m)]

/-- **Derivatives in space under the integral sign.** If `y ↦ exp(-c y²)` is `ν`-integrable,
`0 < t` and `4ct < 1`, then `∂ₓᵐ u(t, x) = ∫ K_t⁽ᵐ⁾(x - y) dν(y)`. -/
theorem iteratedDeriv_gaussWeierstrass (hν : Integrable (fun y ↦ exp (-c * y ^ 2)) ν) {t : ℝ}
    (ht : 0 < t) (hct : 4 * c * t < 1) (m : ℕ) (x : ℝ) :
    iteratedDeriv m (gaussWeierstrass ν t) x = ∫ y, iteratedDeriv m (heatKernel t) (x - y) ∂ν := by
  have hG := (contDiffAt_gaussWeierstrass hν ht hct x).iteratedFDeriv_prod_right m
    (by exact_mod_cast le_top)
  simp only [Function.uncurry_apply_pair] at hG
  rw [iteratedDeriv_eq_iteratedFDeriv, hG, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_gaussWeierstrass_apply hν ht hct]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hF := (contDiffAt_heatKernel_sub ht x y).iteratedFDeriv_prod_right m
    (by exact_mod_cast le_top)
  simp only at hF
  beta_reduce
  rw [← congrFun (iteratedDeriv_comp_sub_const (n := m) (f := heatKernel t) (s := y)) x,
    iteratedDeriv_eq_iteratedFDeriv, hF, ContinuousMultilinearMap.compContinuousLinearMap_apply]

/-- **Derivatives in time under the integral sign.** If `y ↦ exp(-c y²)` is `ν`-integrable,
`0 < t` and `4ct < 1`, then `∂ₜᵐ u(t, x) = ∫ ∂ₜᵐ K_t(x - y) dν(y)`. -/
theorem iteratedDeriv_gaussWeierstrass_left (hν : Integrable (fun y ↦ exp (-c * y ^ 2)) ν)
    {t : ℝ} (ht : 0 < t) (hct : 4 * c * t < 1) (m : ℕ) (x : ℝ) :
    iteratedDeriv m (fun s ↦ gaussWeierstrass ν s x) t =
      ∫ y, iteratedDeriv m (fun s ↦ heatKernel s (x - y)) t ∂ν := by
  have hG := (contDiffAt_gaussWeierstrass hν ht hct x).iteratedFDeriv_prod_left m
    (by exact_mod_cast le_top)
  simp only [Function.uncurry_apply_pair] at hG
  rw [iteratedDeriv_eq_iteratedFDeriv, hG, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_gaussWeierstrass_apply hν ht hct]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hF := (contDiffAt_heatKernel_sub ht x y).iteratedFDeriv_prod_left m
    (by exact_mod_cast le_top)
  simp only at hF
  beta_reduce
  rw [iteratedDeriv_eq_iteratedFDeriv, hF, ContinuousMultilinearMap.compContinuousLinearMap_apply]

/-- Each time slice `x ↦ u(t, x)` of the Gauss–Weierstrass integral with `0 < t`, `4ct < 1` is
smooth. -/
theorem contDiff_gaussWeierstrass (hν : Integrable (fun y ↦ exp (-c * y ^ 2)) ν) {t : ℝ}
    (ht : 0 < t) (hct : 4 * c * t < 1) : ContDiff ℝ ∞ (gaussWeierstrass ν t) :=
  contDiff_iff_contDiffAt.2 fun x ↦
    (contDiffAt_gaussWeierstrass hν ht hct x).comp x (contDiffAt_const.prodMk contDiffAt_id)

/-- **The Gauss–Weierstrass integral solves the heat equation.** If `y ↦ exp(-c y²)` is
`ν`-integrable, then at every `(t, x)` with `0 < t` and `4ct < 1`, the function `s ↦ u(s, x)` is
differentiable at `t` with derivative `∂ₓ²u(t, x)`. -/
theorem hasDerivAt_gaussWeierstrass (hν : Integrable (fun y ↦ exp (-c * y ^ 2)) ν) {t : ℝ}
    (ht : 0 < t) (hct : 4 * c * t < 1) (x : ℝ) :
    HasDerivAt (fun s ↦ gaussWeierstrass ν s x) (iteratedDeriv 2 (gaussWeierstrass ν t) x) t := by
  have hpair : DifferentiableAt ℝ (fun s : ℝ ↦ (s, x)) t :=
    differentiableAt_id.prodMk (differentiableAt_const x)
  have hd := ((contDiffAt_gaussWeierstrass hν ht hct x).differentiableAt (by simp)).comp t hpair
  -- `Function.uncurry (gaussWeierstrass ν) ∘ (·, x)` is `s ↦ gaussWeierstrass ν s x` by `rfl`.
  replace hd : DifferentiableAt ℝ (fun s ↦ gaussWeierstrass ν s x) t := hd
  convert hd.hasDerivAt using 1
  rw [← iteratedDeriv_one, iteratedDeriv_gaussWeierstrass_left hν ht hct,
    iteratedDeriv_gaussWeierstrass hν ht hct]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  beta_reduce
  rw [iteratedDeriv_one, (hasDerivAt_heatKernel ht (x - y)).deriv, laplacian_eq_iteratedDeriv_real]

end Line

end TauCeti
