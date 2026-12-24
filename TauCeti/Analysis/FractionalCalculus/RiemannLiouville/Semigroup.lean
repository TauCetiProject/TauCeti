/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FractionalCalculus.RiemannLiouville.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Complex
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RestrictIoo
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# The semigroup law of Riemann–Liouville integrals of complex order

Let `0 < Re α`, `0 < Re β`. For `f` integrable on `(a, b)` the integral defining `I^α_{a+} f(x)`
converges absolutely for almost every `x ∈ (a, b)`, the function `I^α_{a+} f` is again integrable
on `(a, b)`, and

`I^α_{a+} I^β_{a+} f = I^{α + β}_{a+} f`

holds almost everywhere on `(a, b)`. At a given `x ≥ a`, the law holds if `f` is a.e. strongly
measurable on `(a, x)` and `(x - u)^(Re α + Re β - 1) ‖f(u)‖` is integrable there.
Thus for `f` integrable on `(a, b)` it holds at every `x ∈ [a, b]` when
`1 ≤ Re α + Re β`. The right-sided integrals `I^α_{b-}` have the same properties, proved by
reflection: almost everywhere absolute convergence, integrability, the semigroup law at a point,
almost everywhere and at every point when `1 ≤ Re α + Re β`, and commutativity.

The proof is Fubini's theorem on the triangle `a < u < t < x` and Euler's beta integral
`∫_u^x (x - t)^(α - 1) (t - u)^(β - 1) dt = Γ(α) Γ(β) / Γ(α + β) (x - u)^(α + β - 1)`.

## Main results

* `TauCeti.ae_integrableOn_sub_cpow_smul`: the integral defining `I^α_{a+} f(x)` converges
  absolutely for almost every `x`.
* `TauCeti.integrableOn_riemannLiouvilleIntegral`,
  `TauCeti.integrableOn_riemannLiouvilleIntegralRight`: `I^α_{a+} f` and `I^α_{b-} f` are
  integrable on `(a, b)`.
* `TauCeti.riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn`: the semigroup law
  at a point, under the integrability condition above.
* `TauCeti.riemannLiouvilleIntegral_riemannLiouvilleIntegral_ae`: the semigroup law almost
  everywhere.
* `TauCeti.riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_one_le`: the semigroup law at
  every point when `1 ≤ Re α + Re β`.
* `TauCeti.riemannLiouvilleIntegral_comm_ae`: `I^α_{a+}` and `I^β_{a+}` commute almost
  everywhere.
* `TauCeti.ae_integrableOn_sub_cpow_smul_right`,
  `TauCeti.riemannLiouvilleIntegralRight_riemannLiouvilleIntegralRight_of_integrableOn`,
  `TauCeti.riemannLiouvilleIntegralRight_riemannLiouvilleIntegralRight_ae`,
  `TauCeti.riemannLiouvilleIntegralRight_riemannLiouvilleIntegralRight_of_one_le`,
  `TauCeti.riemannLiouvilleIntegralRight_comm_ae`: the same for the right-sided integrals.

## References

* B. Rubin, *Introduction to Radon Transforms*, 2nd ed., Cambridge University Press, 2027,
  Lemma 2.2, p. 36.
* L. Debnath and D. Bhatta, *Integral Transforms and Their Applications*, 3rd ed., CRC Press,
  2014, (6.2.6), p. 312.
* B. Braams, `lean-SFIT`, <https://github.com/bjbraams/lean-SFIT>,
  `SFIT/FractionalIntegral/Semigroup.lean`, from which the statements and the Fubini argument are
  adapted.
-/

public section

open MeasureTheory Set ProbabilityTheory

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {α β : ℂ} {a b x : ℝ} {f : ℝ → E}

/-! ### The integrand on the triangle -/

/-- The integrand of the double integral behind the semigroup law,
`(t, u) ↦ 1_{u < t} (t - u)^(β - 1) (x - t)^(α - 1) f(u)`. -/
private noncomputable def triangleIntegrand (α β : ℂ) (x : ℝ) (f : ℝ → E) (p : ℝ × ℝ) : E :=
  {p : ℝ × ℝ | p.2 < p.1}.indicator
    (fun p ↦ (((p.1 - p.2 : ℝ) : ℂ) ^ (β - 1) * ((x - p.1 : ℝ) : ℂ) ^ (α - 1)) • f p.2) p

/-- The sections `t ↦ 1_{u < t} (t - u)^(β - 1) (x - t)^(α - 1) f(u)` of the integrand. -/
private theorem triangleIntegrand_apply_left (α β : ℂ) (x : ℝ) (f : ℝ → E) (t u : ℝ) :
    triangleIntegrand α β x f (t, u) = (Ioi u).indicator
      (fun t ↦ (((t - u : ℝ) : ℂ) ^ (β - 1) * ((x - t : ℝ) : ℂ) ^ (α - 1)) • f u) t := by
  simp only [triangleIntegrand, indicator_apply, mem_ofPred_eq, mem_Ioi]

/-- The sections `u ↦ 1_{u < t} (t - u)^(β - 1) (x - t)^(α - 1) f(u)` of the integrand. -/
private theorem triangleIntegrand_apply_right (α β : ℂ) (x : ℝ) (f : ℝ → E) (t u : ℝ) :
    triangleIntegrand α β x f (t, u) = (Iio t).indicator
      (fun u ↦ ((x - t : ℝ) : ℂ) ^ (α - 1) • ((t - u : ℝ) : ℂ) ^ (β - 1) • f u) u := by
  simp only [triangleIntegrand, indicator_apply, mem_ofPred_eq, mem_Iio, smul_smul,
    mul_comm (((x - t : ℝ) : ℂ) ^ (α - 1))]

/-- The norm of the kernel on the triangle is the real kernel with the real parts of the
exponents. -/
private theorem norm_kernel {u t : ℝ} (ht : t ∈ Ioo u x) :
    ‖((t - u : ℝ) : ℂ) ^ (β - 1) * ((x - t : ℝ) : ℂ) ^ (α - 1)‖ =
      (t - u) ^ (β.re - 1) * (x - t) ^ (α.re - 1) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.2 ht.1),
    Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.2 ht.2), Complex.sub_re, Complex.sub_re,
    Complex.one_re]

/-- The integrand is integrable on the square `(a, x)²` if `f` is a.e. strongly measurable
on `(a, x)` and `(x - u)^(Re α + Re β - 1) ‖f(u)‖` is integrable there.
By the beta integral, integrating the norm in `t` gives a constant times this weighted norm. -/
private theorem integrable_triangleIntegrand (hα : 0 < α.re) (hβ : 0 < β.re)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioo a x)))
    (hw : IntegrableOn (fun u ↦ (x - u) ^ (α.re + β.re - 1) * ‖f u‖) (Ioo a x)) :
    Integrable (triangleIntegrand α β x f)
      ((volume.restrict (Ioo a x)).prod (volume.restrict (Ioo a x))) := by
  have hmeas : AEStronglyMeasurable (triangleIntegrand α β x f)
      ((volume.restrict (Ioo a x)).prod (volume.restrict (Ioo a x))) :=
    ((by fun_prop : Measurable fun p : ℝ × ℝ ↦
      ((p.1 - p.2 : ℝ) : ℂ) ^ (β - 1) * ((x - p.1 : ℝ) : ℂ) ^ (α - 1)).aestronglyMeasurable.smul
        hm.comp_snd).indicator (measurableSet_lt measurable_snd measurable_fst)
  refine (integrable_prod_iff' hmeas).2 ⟨?_, (hw.const_mul (beta β.re α.re)).congr ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    simp only [triangleIntegrand_apply_left]
    rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_Ioo_restrict_Ioi hu.1.le]
    refine Integrable.smul_const ?_ (f u)
    refine (integrableOn_Ioo_sub_rpow_mul_sub_rpow hβ hα u x).mono'
      (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using (norm_kernel ht).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    simp only [triangleIntegrand_apply_left, norm_indicator_eq_indicator_norm, norm_smul]
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_Ioo_restrict_Ioi hu.1.le,
      integral_mul_const, setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ norm_kernel ht,
      integral_Ioo_sub_rpow_mul_sub_rpow hβ hα hu.2, add_comm β.re, mul_assoc]

/-- For `f` integrable on `(a, b)` and `0 < Re α`, the function
`(x, y) ↦ 1_{y < x} (x - y)^(α - 1) f(y)` is integrable on `(a, b)²`. It is written as the
integrand of the semigroup law with the outer order `1`. -/
private theorem integrable_triangleIntegrand_one (hα : 0 < α.re) (hf : IntegrableOn f (Ioo a b)) :
    Integrable (triangleIntegrand 1 α b f)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) :=
  integrable_triangleIntegrand (by simp) hα hf.aestronglyMeasurable
    (hf.const_sub_rpow_mul_norm (by simpa using hα.le))

/-- For `a ≤ t ≤ x`, the integral in `u` of the integrand is `(x - t)^(α - 1)` times the
integral that defines `I^β_{a+} f(t)`. -/
private theorem integral_triangleIntegrand_right (α β : ℂ) (f : ℝ → E) {t : ℝ}
    (hat : a ≤ t) (htx : t ≤ x) :
    ∫ u in Ioo a x, triangleIntegrand α β x f (t, u) =
      ((x - t : ℝ) : ℂ) ^ (α - 1) • ∫ u in a..t, ((t - u : ℝ) : ℂ) ^ (β - 1) • f u := by
  simp only [triangleIntegrand_apply_right]
  rw [integral_indicator measurableSet_Iio, Measure.restrict_Ioo_restrict_Iio htx, integral_smul,
    intervalIntegral.integral_of_le hat, integral_Ioc_eq_integral_Ioo]

/-- For `a ≤ u < x`, the integral in `t` of the integrand is, by the beta integral,
`Γ(β) Γ(α) / Γ(β + α) (x - u)^(β + α - 1) f(u)`. -/
private theorem integral_triangleIntegrand_left [CompleteSpace E] (hα : 0 < α.re)
    (hβ : 0 < β.re) (f : ℝ → E) {u : ℝ} (hau : a ≤ u) (hux : u < x) :
    ∫ t in Ioo a x, triangleIntegrand α β x f (t, u) =
      (Complex.Gamma β * Complex.Gamma α / Complex.Gamma (β + α) *
        ((x - u : ℝ) : ℂ) ^ (β + α - 1)) • f u := by
  simp only [triangleIntegrand_apply_left]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_Ioo_restrict_Ioi hau,
    integral_smul_const, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hux.le,
    Complex.integral_sub_cpow_mul_sub_cpow hβ hα hux]

/-! ### Convergence and integrability -/

/-- For `0 < Re α` and `f` integrable on `(a, b)`, the integral that defines `I^α_{a+} f(x)`
converges absolutely for almost every `x ∈ (a, b)`. -/
theorem ae_integrableOn_sub_cpow_smul (hα : 0 < α.re) (hf : IntegrableOn f (Ioo a b)) :
    ∀ᵐ x ∂volume.restrict (Ioo a b),
      IntegrableOn (fun y ↦ ((x - y : ℝ) : ℂ) ^ (α - 1) • f y) (Ioo a x) := by
  filter_upwards [(integrable_triangleIntegrand_one hα hf).prod_right_ae,
    ae_restrict_mem measurableSet_Ioo] with x hx hxab
  simpa only [triangleIntegrand_apply_right, integrable_indicator_iff measurableSet_Iio,
    IntegrableOn, Measure.restrict_Ioo_restrict_Iio hxab.2.le, sub_self, Complex.cpow_zero,
    one_smul] using hx

/-- For `0 < Re α` the left-sided integral maps functions integrable on `(a, b)` to functions
integrable on `(a, b)`. -/
theorem integrableOn_riemannLiouvilleIntegral (hα : 0 < α.re) (hf : IntegrableOn f (Ioo a b)) :
    IntegrableOn (riemannLiouvilleIntegral α a f) (Ioo a b) := by
  refine ((integrable_triangleIntegrand_one hα hf).integral_prod_left.smul
    (Complex.Gamma α)⁻¹).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simp only [Pi.smul_apply, integral_triangleIntegrand_right 1 α f hx.1.le hx.2.le, sub_self,
    Complex.cpow_zero, one_smul, riemannLiouvilleIntegral_def]

/-! ### The semigroup law -/

/-- **The semigroup law at a point**: for `0 < Re α`, `0 < Re β` and `a ≤ x`,
`I^α_{a+} I^β_{a+} f(x) = I^{α + β}_{a+} f(x)` if `f` is a.e. strongly measurable
on `(a, x)` and `(x - u)^(Re α + Re β - 1) ‖f(u)‖` is integrable there. -/
theorem riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn
    (hα : 0 < α.re) (hβ : 0 < β.re) (hax : a ≤ x)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioo a x)))
    (hw : IntegrableOn (fun u ↦ (x - u) ^ (α.re + β.re - 1) * ‖f u‖) (Ioo a x)) :
    riemannLiouvilleIntegral α a (riemannLiouvilleIntegral β a f) x =
      riemannLiouvilleIntegral (α + β) a f x := by
  by_cases hE : CompleteSpace E
  swap
  · simp [riemannLiouvilleIntegral_def, intervalIntegral, integral_of_not_completeSpace hE]
  have hΓα := Complex.Gamma_ne_zero_of_re_pos hα
  have hΓβ := Complex.Gamma_ne_zero_of_re_pos hβ
  have hL : ∫ t in a..x, ((x - t : ℝ) : ℂ) ^ (α - 1) • riemannLiouvilleIntegral β a f t =
      (Complex.Gamma β)⁻¹ •
        ∫ t in Ioo a x, ∫ u in Ioo a x, triangleIntegrand α β x f (t, u) := by
    rw [intervalIntegral.integral_of_le hax, integral_Ioc_eq_integral_Ioo, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    simp only [integral_triangleIntegrand_right α β f ht.1.le ht.2.le, riemannLiouvilleIntegral_def]
    rw [smul_comm]
  have hR : ∫ u in Ioo a x, ∫ t in Ioo a x, triangleIntegrand α β x f (t, u) =
      (Complex.Gamma β * Complex.Gamma α / Complex.Gamma (β + α)) •
        ∫ u in a..x, ((x - u : ℝ) : ℂ) ^ (β + α - 1) • f u := by
    rw [intervalIntegral.integral_of_le hax, integral_Ioc_eq_integral_Ioo, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    simp only [integral_triangleIntegrand_left hα hβ f hu.1.le hu.2, mul_smul]
  rw [riemannLiouvilleIntegral_def α, hL,
    integral_integral_swap (f := fun t u ↦ triangleIntegrand α β x f (t, u))
      (integrable_triangleIntegrand hα hβ hm hw),
    hR, smul_smul, smul_smul, riemannLiouvilleIntegral_def, add_comm β α]
  congr 1
  field_simp

/-- **The semigroup law almost everywhere**: for `0 < Re α`, `0 < Re β` and `f` integrable on
`(a, b)`, `I^α_{a+} I^β_{a+} f = I^{α + β}_{a+} f` almost everywhere on `(a, b)`. -/
theorem riemannLiouvilleIntegral_riemannLiouvilleIntegral_ae (hα : 0 < α.re) (hβ : 0 < β.re)
    (hf : IntegrableOn f (Ioo a b)) :
    riemannLiouvilleIntegral α a (riemannLiouvilleIntegral β a f)
      =ᵐ[volume.restrict (Ioo a b)] riemannLiouvilleIntegral (α + β) a f := by
  have hαβ : 0 < (α + β).re := by rw [Complex.add_re]; positivity
  filter_upwards [ae_integrableOn_sub_cpow_smul hαβ hf,
    ae_restrict_mem measurableSet_Ioo] with x hx hxab
  refine riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn hα hβ hxab.1.le
    (hf.mono_set (Ioo_subset_Ioo_right hxab.2.le)).aestronglyMeasurable
    (IntegrableOn.congr_fun hx.norm (fun u hu ↦ ?_) measurableSet_Ioo)
  simp only [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.2 hu.2), Complex.sub_re,
    Complex.add_re, Complex.one_re]

/-- **The semigroup law at every point** when `1 ≤ Re α + Re β`: for `0 < Re α`, `0 < Re β`,
`a ≤ x` and `f` integrable on `(a, x)`, `I^α_{a+} I^β_{a+} f(x) = I^{α + β}_{a+} f(x)`. -/
theorem riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_one_le (hα : 0 < α.re)
    (hβ : 0 < β.re) (h1 : 1 ≤ α.re + β.re) (hax : a ≤ x) (hf : IntegrableOn f (Ioo a x)) :
    riemannLiouvilleIntegral α a (riemannLiouvilleIntegral β a f) x =
      riemannLiouvilleIntegral (α + β) a f x :=
  riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn hα hβ hax
    hf.aestronglyMeasurable (hf.const_sub_rpow_mul_norm (by linarith))

/-- **Commutativity**: for `0 < Re α`, `0 < Re β` and `f` integrable on `(a, b)`,
`I^α_{a+} I^β_{a+} f = I^β_{a+} I^α_{a+} f` almost everywhere on `(a, b)`. -/
theorem riemannLiouvilleIntegral_comm_ae (hα : 0 < α.re) (hβ : 0 < β.re)
    (hf : IntegrableOn f (Ioo a b)) :
    riemannLiouvilleIntegral α a (riemannLiouvilleIntegral β a f)
      =ᵐ[volume.restrict (Ioo a b)]
        riemannLiouvilleIntegral β a (riemannLiouvilleIntegral α a f) := by
  have h := riemannLiouvilleIntegral_riemannLiouvilleIntegral_ae hβ hα hf
  rw [add_comm] at h
  exact (riemannLiouvilleIntegral_riemannLiouvilleIntegral_ae hα hβ hf).trans h.symm

/-! ### The right-sided integral -/

/-- For `0 < Re α` and `f` integrable on `(a, b)`, the integral that defines `I^α_{b-} f(x)`
converges absolutely for almost every `x ∈ (a, b)`. -/
theorem ae_integrableOn_sub_cpow_smul_right (hα : 0 < α.re) (hf : IntegrableOn f (Ioo a b)) :
    ∀ᵐ x ∂volume.restrict (Ioo a b),
      IntegrableOn (fun y ↦ ((y - x : ℝ) : ℂ) ^ (α - 1) • f y) (Ioo x b) := by
  filter_upwards [(measurePreserving_add_sub_restrict_Ioo a b).quasiMeasurePreserving.ae
    (ae_integrableOn_sub_cpow_smul hα hf.comp_add_sub_Ioo)] with x hx
  simpa only [sub_sub_cancel, add_sub_cancel_left, sub_sub_sub_cancel_left] using
    hx.comp_sub_left_Ioo (a + b)

/-- For `0 < Re α` the right-sided integral maps functions integrable on `(a, b)` to functions
integrable on `(a, b)`. -/
theorem integrableOn_riemannLiouvilleIntegralRight (hα : 0 < α.re)
    (hf : IntegrableOn f (Ioo a b)) :
    IntegrableOn (riemannLiouvilleIntegralRight α b f) (Ioo a b) := by
  simpa only [← riemannLiouvilleIntegralRight_eq_riemannLiouvilleIntegral_comp_sub α a b f] using
    (integrableOn_riemannLiouvilleIntegral hα hf.comp_add_sub_Ioo).comp_add_sub_Ioo

/-- **The semigroup law of the right-sided integral at a point**: for `0 < Re α`, `0 < Re β` and
`x ≤ b`, `I^α_{b-} I^β_{b-} f(x) = I^{α + β}_{b-} f(x)` if `f` is a.e. strongly measurable
on `(x, b)` and `(u - x)^(Re α + Re β - 1) ‖f(u)‖` is integrable there. -/
theorem riemannLiouvilleIntegralRight_riemannLiouvilleIntegralRight_of_integrableOn
    (hα : 0 < α.re) (hβ : 0 < β.re) (hxb : x ≤ b)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioo x b)))
    (hw : IntegrableOn (fun u ↦ (u - x) ^ (α.re + β.re - 1) * ‖f u‖) (Ioo x b)) :
    riemannLiouvilleIntegralRight α b (riemannLiouvilleIntegralRight β b f) x =
      riemannLiouvilleIntegralRight (α + β) b f x := by
  have h := riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn hα hβ hxb
    (hm.comp_measurePreserving (measurePreserving_add_sub_restrict_Ioo x b))
    (by simpa only [Function.comp_apply, add_sub_cancel_left, add_sub_cancel_right,
      show ∀ y, x + b - y - x = b - y from fun y ↦ by ring] using hw.comp_sub_left_Ioo (x + b))
  simp only [riemannLiouvilleIntegralRight_eq_riemannLiouvilleIntegral_comp_sub _ x b,
    sub_sub_cancel, add_sub_cancel_left]
  exact h

/-- **The semigroup law of the right-sided integral almost everywhere**: for `0 < Re α`,
`0 < Re β` and `f` integrable on `(a, b)`, `I^α_{b-} I^β_{b-} f = I^{α + β}_{b-} f` almost
everywhere on `(a, b)`. -/
theorem riemannLiouvilleIntegralRight_riemannLiouvilleIntegralRight_ae (hα : 0 < α.re)
    (hβ : 0 < β.re) (hf : IntegrableOn f (Ioo a b)) :
    riemannLiouvilleIntegralRight α b (riemannLiouvilleIntegralRight β b f)
      =ᵐ[volume.restrict (Ioo a b)] riemannLiouvilleIntegralRight (α + β) b f := by
  have h := (measurePreserving_add_sub_restrict_Ioo a b).quasiMeasurePreserving.ae
    (riemannLiouvilleIntegral_riemannLiouvilleIntegral_ae hα hβ hf.comp_add_sub_Ioo)
  filter_upwards [h] with x hx
  simp only [riemannLiouvilleIntegralRight_eq_riemannLiouvilleIntegral_comp_sub _ a b,
    sub_sub_cancel]
  exact hx

/-- **The semigroup law of the right-sided integral at every point** when `1 ≤ Re α + Re β`: for
`0 < Re α`, `0 < Re β`, `x ≤ b` and `f` integrable on `(x, b)`,
`I^α_{b-} I^β_{b-} f(x) = I^{α + β}_{b-} f(x)`. -/
theorem riemannLiouvilleIntegralRight_riemannLiouvilleIntegralRight_of_one_le (hα : 0 < α.re)
    (hβ : 0 < β.re) (h1 : 1 ≤ α.re + β.re) (hxb : x ≤ b) (hf : IntegrableOn f (Ioo x b)) :
    riemannLiouvilleIntegralRight α b (riemannLiouvilleIntegralRight β b f) x =
      riemannLiouvilleIntegralRight (α + β) b f x :=
  riemannLiouvilleIntegralRight_riemannLiouvilleIntegralRight_of_integrableOn hα hβ hxb
    hf.aestronglyMeasurable (hf.sub_const_rpow_mul_norm (by linarith))

/-- **Commutativity of the right-sided integrals**: for `0 < Re α`, `0 < Re β` and `f` integrable
on `(a, b)`, `I^α_{b-} I^β_{b-} f = I^β_{b-} I^α_{b-} f` almost everywhere on `(a, b)`. -/
theorem riemannLiouvilleIntegralRight_comm_ae (hα : 0 < α.re) (hβ : 0 < β.re)
    (hf : IntegrableOn f (Ioo a b)) :
    riemannLiouvilleIntegralRight α b (riemannLiouvilleIntegralRight β b f)
      =ᵐ[volume.restrict (Ioo a b)]
        riemannLiouvilleIntegralRight β b (riemannLiouvilleIntegralRight α b f) := by
  have h := riemannLiouvilleIntegralRight_riemannLiouvilleIntegralRight_ae hβ hα hf
  rw [add_comm] at h
  exact (riemannLiouvilleIntegralRight_riemannLiouvilleIntegralRight_ae hα hβ hf).trans h.symm

end TauCeti
