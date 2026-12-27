/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.WeylFractionalIntegral.ComplexOrder
public import TauCeti.Analysis.MellinTransform.FractionalIntegral
import TauCeti.Analysis.SpecialFunctions.Beta.Complex

/-!
# Riemann–Liouville integrals of complex order

For a complex order `α` and a function `f : ℝ → E` with values in a complex normed space, the
left-sided and the right-sided Riemann–Liouville integrals with base points `a` and `b` are

`I^α_{a+} f(x) = Γ(α)⁻¹ ∫_a^x (x - y)^(α - 1) f(y) dy`,
`I^α_{b-} f(x) = Γ(α)⁻¹ ∫_x^b (y - x)^(α - 1) f(y) dy`,

with the principal complex power of a real base. They are meant for `0 < Re α` and for `a ≤ x`,
respectively `x ≤ b`, where the bases are nonnegative. For real order and base point `0` the
left-sided integral is `TauCeti.fractionalIntegral` at every `x ≥ 0`.

Two conventions of Mathlib show in the values. `Complex.Gamma` is `0` at `0, -1, -2, …`, so at
these orders both integrals are `0`; in particular the integral of order `0` is not the
identity. An integral that does not converge absolutely is `0`.

## Main definitions

* `TauCeti.riemannLiouvilleIntegral α a f x`: the left-sided integral `I^α_{a+} f(x)`.
* `TauCeti.riemannLiouvilleIntegralRight α b f x`: the right-sided integral `I^α_{b-} f(x)`.

## Main results

* `TauCeti.riemannLiouvilleIntegral_ofReal_zero_eq_fractionalIntegral`: for real order and base
  point `0`, the left-sided integral is `TauCeti.fractionalIntegral` on `[0, ∞)`.
* `TauCeti.riemannLiouvilleIntegralRight_eq_weylIntegral_indicator`: for `x ≤ b`, the right-sided
  integral is the Weyl integral `TauCeti.weylIntegral` of `f` truncated to `(-∞, b)`, and
  `TauCeti.weylIntegral_indicator_Iio`: that Weyl integral vanishes on `[b, ∞)`.
* `TauCeti.riemannLiouvilleIntegral_eq_riemannLiouvilleIntegralRight_comp_sub`,
  `TauCeti.riemannLiouvilleIntegralRight_eq_riemannLiouvilleIntegral_comp_sub`:
  the reflection `y ↦ a + b - y` exchanges the two integrals.
* `TauCeti.riemannLiouvilleIntegral_add`, `TauCeti.riemannLiouvilleIntegral_sub`,
  `TauCeti.riemannLiouvilleIntegral_neg`, `TauCeti.riemannLiouvilleIntegral_const_smul` and their
  right-sided forms: linearity, with additivity where the integrals converge absolutely.
* `TauCeti.riemannLiouvilleIntegral_zero_left`, `TauCeti.riemannLiouvilleIntegralRight_zero_left`:
  the integrals of order `0` are `0`.
* `TauCeti.riemannLiouvilleIntegral_one`, `TauCeti.riemannLiouvilleIntegralRight_one`: the
  integrals of order `1` are the ordinary integrals.
* `TauCeti.riemannLiouvilleIntegral_sub_cpow`, `TauCeti.riemannLiouvilleIntegralRight_sub_cpow`:
  the power rules, `I^α_{a+} (y - a)^(β - 1) = Γ(β) / Γ(α + β) (x - a)^(α + β - 1)` and its
  mirror image.

The semigroup law is in `TauCeti.Analysis.FractionalCalculus.RiemannLiouville.Semigroup`.

## References

* B. Rubin, *Introduction to Radon Transforms*, 2nd ed., Cambridge University Press, 2027,
  (2.1.1)–(2.1.3), pp. 35–36, and Example 2.1, p. 36.
* L. Debnath and D. Bhatta, *Integral Transforms and Their Applications*, 3rd ed., CRC Press,
  2014, (6.2.1) and (6.2.8), p. 312.
* B. Braams, `lean-SFIT`, <https://github.com/bjbraams/lean-SFIT>,
  `SFIT/FractionalIntegral/Basic/RiemannLiouville.lean` and
  `SFIT/FractionalIntegral/Semigroup.lean`, from which the statements and most proofs are adapted.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### Definitions and first properties -/

/-- The **left-sided Riemann–Liouville integral** of complex order `α` with base point `a`,
`I^α_{a+} f(x) = Γ(α)⁻¹ ∫_a^x (x - y)^(α - 1) f(y) dy`. It is meant for `0 < Re α` and `a ≤ x`;
at the orders `0, -1, -2, …` it is `0`, because `Complex.Gamma` is `0` there. -/
noncomputable def riemannLiouvilleIntegral (α : ℂ) (a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  (Complex.Gamma α)⁻¹ • ∫ y in a..x, ((x - y : ℝ) : ℂ) ^ (α - 1) • f y

/-- The **right-sided Riemann–Liouville integral** of complex order `α` with base point `b`,
`I^α_{b-} f(x) = Γ(α)⁻¹ ∫_x^b (y - x)^(α - 1) f(y) dy`. It is meant for `0 < Re α` and `x ≤ b`;
at the orders `0, -1, -2, …` it is `0`, because `Complex.Gamma` is `0` there. -/
noncomputable def riemannLiouvilleIntegralRight (α : ℂ) (b : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  (Complex.Gamma α)⁻¹ • ∫ y in x..b, ((y - x : ℝ) : ℂ) ^ (α - 1) • f y

/-- The defining formula of `TauCeti.riemannLiouvilleIntegral`. -/
theorem riemannLiouvilleIntegral_def (α : ℂ) (a : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegral α a f x =
      (Complex.Gamma α)⁻¹ • ∫ y in a..x, ((x - y : ℝ) : ℂ) ^ (α - 1) • f y :=
  (rfl)

/-- The defining formula of `TauCeti.riemannLiouvilleIntegralRight`. -/
theorem riemannLiouvilleIntegralRight_def (α : ℂ) (b : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegralRight α b f x =
      (Complex.Gamma α)⁻¹ • ∫ y in x..b, ((y - x : ℝ) : ℂ) ^ (α - 1) • f y :=
  (rfl)

/-- **Reflection**: `I^α_{a+} f(x)` is the right-sided integral with base point `b` of
`y ↦ f(a + b - y)` at `a + b - x`. -/
theorem riemannLiouvilleIntegral_eq_riemannLiouvilleIntegralRight_comp_sub
    (α : ℂ) (a b : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegral α a f x =
      riemannLiouvilleIntegralRight α b (fun y ↦ f (a + b - y)) (a + b - x) := by
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegralRight_def]
  have h := intervalIntegral.integral_comp_sub_left
    (fun z : ℝ ↦ ((x - z : ℝ) : ℂ) ^ (α - 1) • f z) (a := a + b - x) (b := b) (a + b)
  simp only [add_sub_cancel_right, sub_sub_cancel] at h
  rw [← h]
  congr 1
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  simp only [show x - (a + b - y) = y - (a + b - x) by ring]

/-- **Reflection**: `I^α_{b-} f(x)` is the left-sided integral with base point `a` of
`y ↦ f(a + b - y)` at `a + b - x`. -/
theorem riemannLiouvilleIntegralRight_eq_riemannLiouvilleIntegral_comp_sub
    (α : ℂ) (a b : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegralRight α b f x =
      riemannLiouvilleIntegral α a (fun y ↦ f (a + b - y)) (a + b - x) := by
  simp only [riemannLiouvilleIntegral_eq_riemannLiouvilleIntegralRight_comp_sub α a b,
    sub_sub_cancel]

/-- `I^α_{a+} f(x)` depends only on the values of `f` at almost every point between `a` and
`x`. -/
theorem riemannLiouvilleIntegral_congr_ae {a x : ℝ} {f g : ℝ → E}
    (h : f =ᵐ[volume.restrict (uIoc a x)] g) (α : ℂ) :
    riemannLiouvilleIntegral α a f x = riemannLiouvilleIntegral α a g x := by
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_uIoc).1 h] with y hy hyI
  rw [hy hyI]

/-- `I^α_{b-} f(x)` depends only on the values of `f` at almost every point between `x` and
`b`. -/
theorem riemannLiouvilleIntegralRight_congr_ae {b x : ℝ} {f g : ℝ → E}
    (h : f =ᵐ[volume.restrict (uIoc x b)] g) (α : ℂ) :
    riemannLiouvilleIntegralRight α b f x = riemannLiouvilleIntegralRight α b g x := by
  rw [riemannLiouvilleIntegralRight_def, riemannLiouvilleIntegralRight_def]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_uIoc).1 h] with y hy hyI
  rw [hy hyI]

/-- The left-sided integral is `0` at its base point. -/
@[simp]
theorem riemannLiouvilleIntegral_self (α : ℂ) (a : ℝ) (f : ℝ → E) :
    riemannLiouvilleIntegral α a f a = 0 := by
  simp [riemannLiouvilleIntegral_def]

/-- The right-sided integral is `0` at its base point. -/
@[simp]
theorem riemannLiouvilleIntegralRight_self (α : ℂ) (b : ℝ) (f : ℝ → E) :
    riemannLiouvilleIntegralRight α b f b = 0 := by
  simp [riemannLiouvilleIntegralRight_def]

/-- The left-sided integral commutes with multiplication by a scalar of a normed division ring
whose action commutes with that of `ℂ`. -/
@[simp]
theorem riemannLiouvilleIntegral_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜]
    [Module 𝕜 E] [NormSMulClass 𝕜 E] [SMulCommClass ℂ 𝕜 E]
    (α : ℂ) (c : 𝕜) (a : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegral α a (fun y ↦ c • f y) x = c • riemannLiouvilleIntegral α a f x := by
  simp only [riemannLiouvilleIntegral_def, smul_comm _ c, intervalIntegral.integral_smul]

/-- The right-sided integral commutes with multiplication by a scalar of a normed division ring
whose action commutes with that of `ℂ`. -/
@[simp]
theorem riemannLiouvilleIntegralRight_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜]
    [Module 𝕜 E] [NormSMulClass 𝕜 E] [SMulCommClass ℂ 𝕜 E]
    (α : ℂ) (c : 𝕜) (b : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegralRight α b (fun y ↦ c • f y) x =
      c • riemannLiouvilleIntegralRight α b f x := by
  simp only [riemannLiouvilleIntegralRight_def, smul_comm _ c, intervalIntegral.integral_smul]

/-- The left-sided integral of order `0` is `0`, because `Complex.Gamma 0 = 0`. -/
@[simp]
theorem riemannLiouvilleIntegral_zero_left (a : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegral 0 a f x = 0 := by
  simp [riemannLiouvilleIntegral_def]

/-- The right-sided integral of order `0` is `0`, because `Complex.Gamma 0 = 0`. -/
@[simp]
theorem riemannLiouvilleIntegralRight_zero_left (b : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegralRight 0 b f x = 0 := by
  simp [riemannLiouvilleIntegralRight_def]

/-- The left-sided integral of the zero function is `0`. -/
@[simp]
theorem riemannLiouvilleIntegral_zero (α : ℂ) (a x : ℝ) :
    riemannLiouvilleIntegral α a (0 : ℝ → E) x = 0 := by
  simp [riemannLiouvilleIntegral_def]

/-- The right-sided integral of the zero function is `0`. -/
@[simp]
theorem riemannLiouvilleIntegralRight_zero (α : ℂ) (b x : ℝ) :
    riemannLiouvilleIntegralRight α b (0 : ℝ → E) x = 0 := by
  simp [riemannLiouvilleIntegralRight_def]

/-- The left-sided integral commutes with negation. -/
@[simp]
theorem riemannLiouvilleIntegral_neg (α : ℂ) (a : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegral α a (fun y ↦ -f y) x = -riemannLiouvilleIntegral α a f x := by
  simp only [riemannLiouvilleIntegral_def, smul_neg, intervalIntegral.integral_neg]

/-- The right-sided integral commutes with negation. -/
@[simp]
theorem riemannLiouvilleIntegralRight_neg (α : ℂ) (b : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegralRight α b (fun y ↦ -f y) x =
      -riemannLiouvilleIntegralRight α b f x := by
  simp only [riemannLiouvilleIntegralRight_def, smul_neg, intervalIntegral.integral_neg]

/-- **Additivity** of the left-sided integral, where both integrals converge absolutely. -/
theorem riemannLiouvilleIntegral_add {α : ℂ} {a x : ℝ} {f g : ℝ → E}
    (hf : IntervalIntegrable (fun y ↦ ((x - y : ℝ) : ℂ) ^ (α - 1) • f y) volume a x)
    (hg : IntervalIntegrable (fun y ↦ ((x - y : ℝ) : ℂ) ^ (α - 1) • g y) volume a x) :
    riemannLiouvilleIntegral α a (fun y ↦ f y + g y) x =
      riemannLiouvilleIntegral α a f x + riemannLiouvilleIntegral α a g x := by
  simp only [riemannLiouvilleIntegral_def, smul_add, intervalIntegral.integral_add hf hg]

/-- **Additivity** of the right-sided integral, where both integrals converge absolutely. -/
theorem riemannLiouvilleIntegralRight_add {α : ℂ} {b x : ℝ} {f g : ℝ → E}
    (hf : IntervalIntegrable (fun y ↦ ((y - x : ℝ) : ℂ) ^ (α - 1) • f y) volume x b)
    (hg : IntervalIntegrable (fun y ↦ ((y - x : ℝ) : ℂ) ^ (α - 1) • g y) volume x b) :
    riemannLiouvilleIntegralRight α b (fun y ↦ f y + g y) x =
      riemannLiouvilleIntegralRight α b f x + riemannLiouvilleIntegralRight α b g x := by
  simp only [riemannLiouvilleIntegralRight_def, smul_add, intervalIntegral.integral_add hf hg]

/-- The left-sided integral of a difference, where both integrals converge absolutely. -/
theorem riemannLiouvilleIntegral_sub {α : ℂ} {a x : ℝ} {f g : ℝ → E}
    (hf : IntervalIntegrable (fun y ↦ ((x - y : ℝ) : ℂ) ^ (α - 1) • f y) volume a x)
    (hg : IntervalIntegrable (fun y ↦ ((x - y : ℝ) : ℂ) ^ (α - 1) • g y) volume a x) :
    riemannLiouvilleIntegral α a (fun y ↦ f y - g y) x =
      riemannLiouvilleIntegral α a f x - riemannLiouvilleIntegral α a g x := by
  simp only [riemannLiouvilleIntegral_def, smul_sub, intervalIntegral.integral_sub hf hg]

/-- The right-sided integral of a difference, where both integrals converge absolutely. -/
theorem riemannLiouvilleIntegralRight_sub {α : ℂ} {b x : ℝ} {f g : ℝ → E}
    (hf : IntervalIntegrable (fun y ↦ ((y - x : ℝ) : ℂ) ^ (α - 1) • f y) volume x b)
    (hg : IntervalIntegrable (fun y ↦ ((y - x : ℝ) : ℂ) ^ (α - 1) • g y) volume x b) :
    riemannLiouvilleIntegralRight α b (fun y ↦ f y - g y) x =
      riemannLiouvilleIntegralRight α b f x - riemannLiouvilleIntegralRight α b g x := by
  simp only [riemannLiouvilleIntegralRight_def, smul_sub, intervalIntegral.integral_sub hf hg]

/-- The left-sided integral of order `1` is the ordinary integral from `a` to `x`. -/
@[simp]
theorem riemannLiouvilleIntegral_one (a : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegral 1 a f x = ∫ y in a..x, f y := by
  simp [riemannLiouvilleIntegral_def]

/-- The right-sided integral of order `1` is the ordinary integral from `x` to `b`. -/
@[simp]
theorem riemannLiouvilleIntegralRight_one (b : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegralRight 1 b f x = ∫ y in x..b, f y := by
  simp [riemannLiouvilleIntegralRight_def]

/-! ### Real order -/

/-- For real order and base point `0`, the left-sided integral is the real-order fractional
integral `TauCeti.fractionalIntegral` at every `x ≥ 0`. For `x < 0` the two differ in general,
because the real and the complex power of a negative base do. -/
theorem riemannLiouvilleIntegral_ofReal_zero_eq_fractionalIntegral (μ : ℝ) (f : ℝ → E) {x : ℝ}
    (hx : 0 ≤ x) : riemannLiouvilleIntegral (μ : ℂ) 0 f x = fractionalIntegral μ f x := by
  rw [riemannLiouvilleIntegral_def, fractionalIntegral_def, Complex.Gamma_ofReal,
    ← Complex.ofReal_inv, Complex.coe_smul]
  congr 1
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le hx] at hy
  simp only [← Complex.coe_smul, Complex.ofReal_cpow (sub_nonneg.2 hy.2), Complex.ofReal_sub,
    Complex.ofReal_one]

/-! ### The Weyl integral of a truncated function -/

/-- For `x ≤ b`, the right-sided integral with base point `b` is the Weyl integral of the function
`f` truncated to `(-∞, b)`. -/
theorem riemannLiouvilleIntegralRight_eq_weylIntegral_indicator (α : ℂ) (f : ℝ → E) {b x : ℝ}
    (hxb : x ≤ b) :
    riemannLiouvilleIntegralRight α b f x = weylIntegral α ((Iio b).indicator f) x := by
  rw [riemannLiouvilleIntegralRight_def, weylIntegral_eq_integral_Ioi,
    intervalIntegral.integral_of_le hxb, integral_Ioc_eq_integral_Ioo, ← Ioi_inter_Iio,
    ← setIntegral_indicator measurableSet_Iio]
  simp only [indicator_smul_apply]

/-- The Weyl integral of a function truncated to `(-∞, b)` is the right-sided integral with base
point `b`, truncated to `(-∞, b)`. -/
theorem weylIntegral_indicator_Iio (α : ℂ) (b : ℝ) (f : ℝ → E) :
    weylIntegral α ((Iio b).indicator f) =
      (Iio b).indicator (riemannLiouvilleIntegralRight α b f) := by
  ext x
  obtain hx | hx := lt_or_ge x b
  · rw [indicator_of_mem (mem_Iio.2 hx),
      riemannLiouvilleIntegralRight_eq_weylIntegral_indicator α f hx.le]
  · rw [indicator_of_notMem (notMem_Iio.2 hx), ← weylIntegral_zero α x]
    exact weylIntegral_congr (fun y hy ↦ indicator_of_notMem
      (notMem_Iio.2 (hx.trans (mem_Ioi.1 hy).le)) f) α

/-! ### The power rules -/

/-- **The power rule** of the left-sided integral: for `0 < Re α`, `0 < Re β` and `a < x`,
`I^α_{a+} (y - a)^(β - 1) (x) = Γ(β) / Γ(α + β) (x - a)^(α + β - 1)`. -/
theorem riemannLiouvilleIntegral_sub_cpow {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) {a x : ℝ}
    (hx : a < x) :
    riemannLiouvilleIntegral α a (fun y ↦ ((y - a : ℝ) : ℂ) ^ (β - 1)) x =
      Complex.Gamma β / Complex.Gamma (α + β) * ((x - a : ℝ) : ℂ) ^ (α + β - 1) := by
  have hΓ := Complex.Gamma_ne_zero_of_re_pos hα
  simp only [riemannLiouvilleIntegral_def, smul_eq_mul, mul_comm (((x - _ : ℝ) : ℂ) ^ (α - 1))]
  rw [Complex.integral_sub_cpow_mul_sub_cpow hβ hα hx, add_comm β α]
  field_simp

/-- **The power rule** of the right-sided integral: for `0 < Re α`, `0 < Re β` and `x < b`,
`I^α_{b-} (b - y)^(β - 1) (x) = Γ(β) / Γ(α + β) (b - x)^(α + β - 1)`. -/
theorem riemannLiouvilleIntegralRight_sub_cpow {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    {b x : ℝ} (hx : x < b) :
    riemannLiouvilleIntegralRight α b (fun y ↦ ((b - y : ℝ) : ℂ) ^ (β - 1)) x =
      Complex.Gamma β / Complex.Gamma (α + β) * ((b - x : ℝ) : ℂ) ^ (α + β - 1) := by
  -- reflect about the midpoint of `[x, b]`
  have h := riemannLiouvilleIntegral_sub_cpow hα hβ hx
  rw [riemannLiouvilleIntegral_eq_riemannLiouvilleIntegralRight_comp_sub α x b] at h
  simpa only [add_sub_cancel_right, show ∀ y, x + b - y - x = b - y by intro y; ring] using h

end TauCeti
