/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.Probability.LittlewoodOfford.ControlledSecondMoment
import TauCeti.Analysis.Normed.Group.AddCircle.Trigonometric
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Modulus

/-!
# The x-norm of a complex number

For a complex random variable `x` with law `ν`, Tao and Vu measure a complex number `w` by its
*x-norm*

  `‖w‖ₓ = (E ‖Re(w (x₁ - x₂))‖²_{ℝ/ℤ})^{1/2}`,

where `x₁` and `x₂` are independent copies of `x` and `‖t‖_{ℝ/ℤ}` is the distance from `t` to
the nearest integer (`TauCeti.Probability.xNorm`). It controls the characteristic function of
`x`: with `e(t) = exp(2 π i t)`, the squared modulus `f(w) = |E e(Re(w x))|²` satisfies
`f(w) ≤ 1 - 8 ‖w‖ₓ²`. So each factor `(1 - μ/2) + (μ/2) f(w)` in the Fourier representation of
the concentration probabilities of random walks with steps `x` is at most `exp(-4 μ ‖w‖ₓ²)`.
This turns lower bounds on concentration probabilities into the statement that many `‖ξ wᵢ‖ₓ` are
small, which the inverse Littlewood–Offord theorem of Tao and Vu then converts into arithmetic
structure of the weights `wᵢ`.

The x-norm is a seminorm-like quantity: it is symmetric, it satisfies the triangle inequality,
and for a probability measure it lies in `[0, 1/2]`. Near the origin it dominates the real part
when `x` has `κ`-controlled second moment: `|Re z| ≤ κ² ‖z‖ₓ` whenever `‖z‖ ≤ (4 κ)⁻¹`.

## Main definitions

* `TauCeti.Probability.xNorm ν w`: the x-norm `‖w‖ₓ` of `w : ℂ` for the law `ν`.

## Main results

* `TauCeti.Probability.norm_charFun_sq_le_one_sub_mul_xNorm_sq`:
  `‖charFun ν (2 π conj w)‖² ≤ 1 - 8 ‖w‖ₓ²`, that is `f(w) ≤ 1 - 8 ‖w‖ₓ²`.
* `TauCeti.Probability.one_sub_div_two_add_div_two_mul_norm_charFun_sq_le_exp`:
  `(1 - μ/2) + (μ/2) f(w) ≤ exp(-4 μ ‖w‖ₓ²)` for `μ ≥ 0`.
* `TauCeti.Probability.xNorm_neg`, `TauCeti.Probability.xNorm_add_le` and
  `TauCeti.Probability.xNorm_le_half`: `‖-w‖ₓ = ‖w‖ₓ`, `‖z + w‖ₓ ≤ ‖z‖ₓ + ‖w‖ₓ` and
  `0 ≤ ‖w‖ₓ ≤ 1/2`.
* `TauCeti.Probability.xNorm_sum_le` and `TauCeti.Probability.xNorm_zsmul_le`:
  `‖∑ᵢ wᵢ‖ₓ ≤ ∑ᵢ ‖wᵢ‖ₓ` and `‖n • w‖ₓ ≤ |n| ‖w‖ₓ` for a finite measure.
* `TauCeti.Probability.continuous_xNorm`: for a finite measure, `w ↦ ‖w‖ₓ` is continuous.
* `TauCeti.Probability.HasControlledSecondMoment.abs_re_le_mul_xNorm`: if `ν` has
  `κ`-controlled second moment and `‖z‖ ≤ (4 κ)⁻¹`, then `|Re z| ≤ κ² ‖z‖ₓ`.

## Implementation notes

Mathlib's `charFun ν t = E exp(i ⟪x, t⟫)` uses the real inner product `⟪x, t⟫ = Re(conj x * t)`
of `ℂ`, so Tao and Vu's `E e(Re(w x))` is `charFun ν (2 π conj w)`. Distances to the nearest
integer are norms in `UnitAddCircle = ℝ / ℤ`.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, §5 (formula (11), Lemmas 5.2 and 5.3), https://arxiv.org/abs/0708.2895.
-/

public section

open Complex MeasureTheory Metric
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {ν : Measure ℂ}

/-- The **x-norm** of `w : ℂ` for the law `ν` (Tao–Vu, formula (11)):
`‖w‖ₓ = (E ‖Re(w (x₁ - x₂))‖²_{ℝ/ℤ})^{1/2}`, where `x₁` and `x₂` are independent with law `ν`
and `‖t‖_{ℝ/ℤ}` is the distance from `t` to the nearest integer. -/
noncomputable def xNorm (ν : Measure ℂ) (w : ℂ) : ℝ :=
  √(∫ p, ‖((w * (p.1 - p.2)).re : UnitAddCircle)‖ ^ 2 ∂(ν.prod ν))

theorem xNorm_def (ν : Measure ℂ) (w : ℂ) :
    xNorm ν w = √(∫ p, ‖((w * (p.1 - p.2)).re : UnitAddCircle)‖ ^ 2 ∂(ν.prod ν)) := (rfl)

theorem xNorm_nonneg (ν : Measure ℂ) (w : ℂ) : 0 ≤ xNorm ν w :=
  Real.sqrt_nonneg _

theorem xNorm_sq_eq_integral (ν : Measure ℂ) (w : ℂ) :
    xNorm ν w ^ 2 = ∫ p, ‖((w * (p.1 - p.2)).re : UnitAddCircle)‖ ^ 2 ∂(ν.prod ν) := by
  rw [xNorm_def, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

@[simp]
theorem xNorm_zero (ν : Measure ℂ) : xNorm ν 0 = 0 := by
  simp [xNorm_def]

/-- The x-norm is symmetric: `‖-w‖ₓ = ‖w‖ₓ` (Tao–Vu, Lemma 5.3(i)). -/
@[simp]
theorem xNorm_neg (ν : Measure ℂ) (w : ℂ) : xNorm ν (-w) = xNorm ν w := by
  simp only [xNorm_def, neg_mul, neg_re, AddCircle.coe_neg, norm_neg]

/-- The distance `‖Re(w (x₁ - x₂))‖_{ℝ/ℤ}` depends continuously on `(x₁, x₂)`. -/
private theorem continuous_norm_coe_re_mul_sub (w : ℂ) :
    Continuous fun p : ℂ × ℂ ↦ ‖((w * (p.1 - p.2)).re : UnitAddCircle)‖ := by
  fun_prop

/-- The squared distance `‖Re(w (x₁ - x₂))‖²_{ℝ/ℤ}` is at most `1 / 4`. -/
private theorem norm_coe_re_mul_sub_sq_le (w : ℂ) (p : ℂ × ℂ) :
    ‖((w * (p.1 - p.2)).re : UnitAddCircle)‖ ^ 2 ≤ 1 / 4 := by
  have h := AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero
    (x := ((w * (p.1 - p.2)).re : UnitAddCircle))
  rw [abs_one] at h
  nlinarith [norm_nonneg ((w * (p.1 - p.2)).re : UnitAddCircle)]

/-- The distance `‖Re(w (x₁ - x₂))‖_{ℝ/ℤ}` is square integrable for every finite measure. -/
private theorem memLp_norm_coe_re_mul_sub [IsFiniteMeasure ν] (w : ℂ) :
    MemLp (fun p : ℂ × ℂ ↦ ‖((w * (p.1 - p.2)).re : UnitAddCircle)‖) 2 (ν.prod ν) :=
  MemLp.of_bound (continuous_norm_coe_re_mul_sub w).aestronglyMeasurable (1 / 2)
    (ae_of_all _ fun p ↦ by
      simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero
        (x := ((w * (p.1 - p.2)).re : UnitAddCircle)))

/-- The squared distance `‖Re(w (x₁ - x₂))‖²_{ℝ/ℤ}` is integrable for every finite measure. -/
private theorem integrable_norm_coe_re_mul_sub_sq [IsFiniteMeasure ν] (w : ℂ) :
    Integrable (fun p : ℂ × ℂ ↦ ‖((w * (p.1 - p.2)).re : UnitAddCircle)‖ ^ 2) (ν.prod ν) :=
  Integrable.of_bound ((continuous_norm_coe_re_mul_sub w).pow 2).aestronglyMeasurable (1 / 4)
    (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_coe_re_mul_sub_sq_le w p)

/-- For a finite measure the x-norm depends continuously on the complex number. -/
@[fun_prop]
theorem continuous_xNorm (ν : Measure ℂ) [IsFiniteMeasure ν] : Continuous (xNorm ν) := by
  -- Dominated convergence with the constant bound `1 / 4` on the integrand.
  have h : Continuous fun w : ℂ ↦ ∫ p, ‖((w * (p.1 - p.2)).re : UnitAddCircle)‖ ^ 2 ∂(ν.prod ν) :=
    continuous_of_dominated (fun w ↦ (integrable_norm_coe_re_mul_sub_sq w).aestronglyMeasurable)
      (fun w ↦ ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact norm_coe_re_mul_sub_sq_le w p)
      (integrable_const (1 / 4 : ℝ)) (ae_of_all _ fun p ↦ by fun_prop)
  exact h.sqrt.congr fun w ↦ (xNorm_def ν w).symm

/-- For a probability measure the x-norm is at most `1 / 2` (Tao–Vu, Lemma 5.3(i)). -/
theorem xNorm_le_half (ν : Measure ℂ) [IsProbabilityMeasure ν] (w : ℂ) : xNorm ν w ≤ 1 / 2 := by
  rw [xNorm_def, Real.sqrt_le_left (by norm_num)]
  calc ∫ p, ‖((w * (p.1 - p.2)).re : UnitAddCircle)‖ ^ 2 ∂(ν.prod ν)
      ≤ ∫ _ : ℂ × ℂ, (1 / 4 : ℝ) ∂(ν.prod ν) :=
        integral_mono (integrable_norm_coe_re_mul_sub_sq w) (integrable_const _)
          (norm_coe_re_mul_sub_sq_le w)
    _ = (1 / 2) ^ 2 := by norm_num

/-- **Triangle inequality** for the x-norm (Tao–Vu, Lemma 5.3(ii)). -/
theorem xNorm_add_le (ν : Measure ℂ) [IsFiniteMeasure ν] (z w : ℂ) :
    xNorm ν (z + w) ≤ xNorm ν z + xNorm ν w := by
  -- `ofReal ‖w‖ₓ` is the `L²(ν ⊗ ν)` seminorm of `‖Re(w (x₁ - x₂))‖_{ℝ/ℤ}`.
  have hx : ∀ w, ENNReal.ofReal (xNorm ν w) =
      eLpNorm (fun p : ℂ × ℂ ↦ ‖((w * (p.1 - p.2)).re : UnitAddCircle)‖) 2 (ν.prod ν) := fun w ↦ by
    rw [(memLp_norm_coe_re_mul_sub w).eLpNorm_two_eq_ofReal_sqrt_integral, xNorm_def]
    simp only [norm_norm]
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (xNorm_nonneg _ _) (xNorm_nonneg _ _)),
    ENNReal.ofReal_add (xNorm_nonneg _ _) (xNorm_nonneg _ _), hx, hx, hx]
  refine (eLpNorm_mono_real (continuous_norm_coe_re_mul_sub _).aestronglyMeasurable
    fun p ↦ ?_).trans (eLpNorm_add_le one_le_two)
  rw [norm_norm, add_mul, add_re, AddCircle.coe_add]
  exact norm_add_le _ _

/-- The x-norm of a finite sum is at most the sum of the x-norms. -/
theorem xNorm_sum_le (ν : Measure ℂ) [IsFiniteMeasure ν] {α : Type*} (s : Finset α)
    (f : α → ℂ) : xNorm ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, xNorm ν (f i) :=
  Finset.le_sum_of_subadditive (xNorm ν) (xNorm_zero ν).le (xNorm_add_le ν) s f

/-- The x-norm of an integer multiple: `‖n • w‖ₓ ≤ |n| ‖w‖ₓ`. -/
theorem xNorm_zsmul_le (ν : Measure ℂ) [IsFiniteMeasure ν] (n : ℤ) (w : ℂ) :
    xNorm ν (n • w) ≤ |n| * xNorm ν w := by
  have hnat (k : ℕ) : xNorm ν (k • w) ≤ k * xNorm ν w := by
    simpa using xNorm_sum_le ν (Finset.range k) fun _ ↦ w
  rcases Int.natAbs_eq n with hn | hn <;> rw [hn]
  · simpa using hnat n.natAbs
  · simpa using hnat n.natAbs

/-- **The characteristic function and the x-norm** (Tao–Vu, Lemma 5.2). For a probability
measure `ν` on `ℂ`, `f(w) = ‖charFun ν (2 π conj w)‖²`, the squared modulus of `E e(Re(w x))`,
is at most `1 - 8 ‖w‖ₓ²`. -/
theorem norm_charFun_sq_le_one_sub_mul_xNorm_sq (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (w : ℂ) : ‖charFun ν (2 * Real.pi * conj w)‖ ^ 2 ≤ 1 - 8 * xNorm ν w ^ 2 := by
  set t : ℂ := 2 * Real.pi * conj w
  set ρ := (ν.prod ν).map fun p : ℂ × ℂ ↦ p.1 - p.2
  -- `f(w)` is the integral against the law `ρ` of `x₁ - x₂` of
  -- `cos ⟪x₁ - x₂, t⟫ = cos (2 π Re(w (x₁ - x₂)))`.
  have h1 : ‖charFun ν t‖ ^ 2 = ∫ y, Real.cos ⟪y, t⟫ ∂ρ := norm_charFun_sq_eq_integral_cos_inner t
  have h2 : ∫ y, Real.cos ⟪y, t⟫ ∂ρ =
      ∫ p, Real.cos (2 * Real.pi * (w * (p.1 - p.2)).re) ∂(ν.prod ν) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    congr 1 with p
    simp only [t, Complex.inner, mul_re, mul_im, conj_re, conj_im, sub_re, sub_im, ofReal_re,
      ofReal_im, re_ofNat, im_ofNat]
    ring_nf
  have hcos : Integrable (fun p : ℂ × ℂ ↦ Real.cos (2 * Real.pi * (w * (p.1 - p.2)).re))
      (ν.prod ν) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ by
      simpa using Real.abs_cos_le_one _)
  rw [h1, h2, xNorm_sq_eq_integral]
  calc ∫ p, Real.cos (2 * Real.pi * (w * (p.1 - p.2)).re) ∂(ν.prod ν)
      ≤ ∫ p, (1 - 8 * ‖((w * (p.1 - p.2)).re : UnitAddCircle)‖ ^ 2) ∂(ν.prod ν) :=
        integral_mono hcos ((integrable_const 1).sub
          ((integrable_norm_coe_re_mul_sub_sq w).const_mul 8)) fun p ↦ by
            linarith [Real.eight_mul_norm_unitAddCircle_sq_le_one_sub_cos (w * (p.1 - p.2)).re]
    _ = 1 - 8 * ∫ p, ‖((w * (p.1 - p.2)).re : UnitAddCircle)‖ ^ 2 ∂(ν.prod ν) := by
        rw [integral_sub (integrable_const 1) ((integrable_norm_coe_re_mul_sub_sq w).const_mul 8),
          integral_const_mul]
        simp

/-- The factors of the Fourier representation of concentration probabilities in terms of the
x-norm (Tao–Vu, Lemma 5.2): `(1 - μ/2) + (μ/2) f(w) ≤ exp(-4 μ ‖w‖ₓ²)` for `μ ≥ 0`, where
`f(w) = ‖charFun ν (2 π conj w)‖²`. -/
theorem one_sub_div_two_add_div_two_mul_norm_charFun_sq_le_exp (ν : Measure ℂ)
    [IsProbabilityMeasure ν] (μ : ℝ≥0) (w : ℂ) :
    1 - μ / 2 + μ / 2 * ‖charFun ν (2 * Real.pi * conj w)‖ ^ 2 ≤
      Real.exp (-(4 * μ * xNorm ν w ^ 2)) := by
  have h := norm_charFun_sq_le_one_sub_mul_xNorm_sq ν w
  have hμ : (0 : ℝ) ≤ μ := μ.coe_nonneg
  calc 1 - μ / 2 + μ / 2 * ‖charFun ν (2 * Real.pi * conj w)‖ ^ 2
      ≤ 1 - 4 * μ * xNorm ν w ^ 2 := by nlinarith
    _ ≤ Real.exp (-(4 * μ * xNorm ν w ^ 2)) := by
        linarith [Real.add_one_le_exp (-(4 * μ * xNorm ν w ^ 2))]

/-- **The x-norm dominates the real part near the origin** (Tao–Vu, Lemma 5.3(iii)). If `ν` has
`κ`-controlled second moment and `‖z‖ ≤ (4 κ)⁻¹`, then `|Re z| ≤ κ² ‖z‖ₓ`. -/
theorem HasControlledSecondMoment.abs_re_le_mul_xNorm {κ : ℝ}
    (h : HasControlledSecondMoment ν κ) {z : ℂ} (hz : ‖z‖ ≤ (4 * κ)⁻¹) :
    |z.re| ≤ κ ^ 2 * xNorm ν z := by
  have hκ := h.pos
  have := h.isFiniteMeasure
  set B := closedBall (0 : ℂ) κ
  set F := fun p : ℂ × ℂ ↦ ‖((z * (p.1 - p.2)).re : UnitAddCircle)‖ ^ 2
  -- On `B × B`, `|Re(z (x - y))| ≤ 1 / 2`, so its distance to the nearest integer is its
  -- absolute value.
  have hF : ∀ x ∈ B, ∀ y ∈ B, F (x, y) = (z * y - z * x).re ^ 2 := by
    intro x hx y hy
    rw [mem_closedBall_zero_iff] at hx hy
    have hxy : |(z * (x - y)).re| ≤ |(1 : ℝ)| / 2 := by
      calc |(z * (x - y)).re| ≤ ‖z‖ * ‖x - y‖ := (abs_re_le_norm _).trans (norm_mul _ _).le
        _ ≤ (4 * κ)⁻¹ * (κ + κ) :=
          mul_le_mul hz (norm_sub_le_of_le hx hy) (norm_nonneg _) (by positivity)
        _ = |(1 : ℝ)| / 2 := by field_simp; norm_num
    simp only [F]
    rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 hxy, sq_abs]
    simp only [mul_sub, sub_re]
    ring
  have hint : Integrable F ((ν.restrict B).prod (ν.restrict B)) :=
    integrable_norm_coe_re_mul_sub_sq z
  -- Integrating the controlled lower bound over `x ∈ B` bounds `ν(B) Re(z)² / κ` by `‖z‖ₓ²`.
  have hlow : ν.real B * (z.re ^ 2 / κ) ≤ xNorm ν z ^ 2 := by
    rw [xNorm_sq_eq_integral]
    calc ν.real B * (z.re ^ 2 / κ) = ∫ _, z.re ^ 2 / κ ∂(ν.restrict B) := by simp
      _ ≤ ∫ x, ∫ y, F (x, y) ∂(ν.restrict B) ∂(ν.restrict B) := by
          refine integral_mono_ae (integrable_const _) hint.integral_prod_left ?_
          filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
          rw [setIntegral_congr_fun measurableSet_closedBall fun y hy ↦ hF x hx y hy]
          exact h.sq_re_div_le_setIntegral z (z * x)
      _ = ∫ p, F p ∂((ν.restrict B).prod (ν.restrict B)) := (integral_prod F hint).symm
      _ ≤ ∫ p, F p ∂(ν.prod ν) :=
          integral_mono_measure (by rw [Measure.prod_restrict]; exact Measure.restrict_le_self)
            (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_norm_coe_re_mul_sub_sq z)
  have h3 : (κ ^ 3)⁻¹ * (z.re ^ 2 / κ) ≤ xNorm ν z ^ 2 :=
    (mul_le_mul_of_nonneg_right h.inv_pow_three_le_measureReal_closedBall
      (by positivity)).trans hlow
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity [xNorm_nonneg ν z]), sq_abs]
  calc z.re ^ 2 = κ ^ 4 * ((κ ^ 3)⁻¹ * (z.re ^ 2 / κ)) := by field_simp
    _ ≤ κ ^ 4 * xNorm ν z ^ 2 := by gcongr
    _ = (κ ^ 2 * xNorm ν z) ^ 2 := by ring

end TauCeti.Probability
