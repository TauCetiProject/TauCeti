/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FractionalCalculus.RiemannLiouville.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Complex
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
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
`1 ≤ Re α + Re β`. The right-sided integrals `I^α_{b-}` have the same properties: almost everywhere
absolute convergence, integrability, the semigroup law at a point, almost everywhere and at every
point when `1 ≤ Re α + Re β`, and commutativity.

Convergence and integrability follow from Fubini's theorem on the triangle `a < y < x < b`. For
`x ≤ b`, `I^α_{b-} f(x)` is the Weyl integral of `f` truncated to `(-∞, b)`
(`TauCeti.riemannLiouvilleIntegralRight_eq_weylIntegral_indicator`), so the right-sided law at a
point is a case of `TauCeti.weylIntegral_weylIntegral`, and the left-sided law at a point follows by
reflection.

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
  `SFIT/FractionalIntegral/Semigroup.lean`, from which the statements and the Fubini argument for
  convergence and integrability are adapted.
-/

public section

open MeasureTheory Set ProbabilityTheory

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {α β : ℂ} {a b x : ℝ} {f : ℝ → E}

/-! ### The integrand on the triangle -/

/-- The integrand `(x, y) ↦ 1_{y < x} (x - y)^(α - 1) f(y)` of the integral of `I^α_{a+} f`. -/
private noncomputable def triangleIntegrand (α : ℂ) (f : ℝ → E) (p : ℝ × ℝ) : E :=
  {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ ((p.1 - p.2 : ℝ) : ℂ) ^ (α - 1) • f p.2) p

/-- The sections `x ↦ 1_{y < x} (x - y)^(α - 1) f(y)` of the integrand. -/
private theorem triangleIntegrand_apply_left (α : ℂ) (f : ℝ → E) (x y : ℝ) :
    triangleIntegrand α f (x, y) =
      (Ioi y).indicator (fun x ↦ ((x - y : ℝ) : ℂ) ^ (α - 1) • f y) x := by
  simp only [triangleIntegrand, indicator_apply, mem_ofPred_eq, mem_Ioi]

/-- The sections `y ↦ 1_{y < x} (x - y)^(α - 1) f(y)` of the integrand. -/
private theorem triangleIntegrand_apply_right (α : ℂ) (f : ℝ → E) (x y : ℝ) :
    triangleIntegrand α f (x, y) =
      (Iio x).indicator (fun y ↦ ((x - y : ℝ) : ℂ) ^ (α - 1) • f y) y := by
  simp only [triangleIntegrand, indicator_apply, mem_ofPred_eq, mem_Iio]

/-- For `f` integrable on `(a, b)` and `0 < Re α`, the function
`(x, y) ↦ 1_{y < x} (x - y)^(α - 1) f(y)` is integrable on `(a, b)²`: integrating its norm in `x`
gives a constant times `(b - y)^(Re α) ‖f(y)‖`. -/
private theorem integrable_triangleIntegrand (hα : 0 < α.re) (hf : IntegrableOn f (Ioo a b)) :
    Integrable (triangleIntegrand α f)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) := by
  have hmeas : AEStronglyMeasurable (triangleIntegrand α f)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) :=
    ((by fun_prop : Measurable fun p : ℝ × ℝ ↦
      ((p.1 - p.2 : ℝ) : ℂ) ^ (α - 1)).aestronglyMeasurable.smul
        hf.aestronglyMeasurable.comp_snd).indicator (measurableSet_lt measurable_snd measurable_fst)
  refine (integrable_prod_iff' hmeas).2
    ⟨?_, ((hf.const_sub_rpow_mul_norm hα.le).const_mul (beta α.re 1)).congr ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    simp only [triangleIntegrand_apply_left]
    rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_Ioo_restrict_Ioi hy.1.le]
    have h := Complex.integrableOn_Ioo_sub_cpow_mul_sub_cpow hα (b := 1) (by simp) y b
    simp only [sub_self, Complex.cpow_zero, mul_one] at h
    exact h.smul_const (f y)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have h := integral_Ioo_sub_rpow_mul_sub_rpow hα one_pos hy.2
    simp only [sub_self, Real.rpow_zero, mul_one, add_sub_cancel_right] at h
    simp only [triangleIntegrand_apply_left, norm_indicator_eq_indicator_norm, norm_smul]
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_Ioo_restrict_Ioi hy.1.le,
      integral_mul_const, ← mul_assoc, ← h]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    simp only [Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.2 hx.1), Complex.sub_re, Complex.one_re]

/-! ### Convergence and integrability -/

/-- For `0 < Re α` and `f` integrable on `(a, b)`, the integral that defines `I^α_{a+} f(x)`
converges absolutely for almost every `x ∈ (a, b)`. -/
theorem ae_integrableOn_sub_cpow_smul (hα : 0 < α.re) (hf : IntegrableOn f (Ioo a b)) :
    ∀ᵐ x ∂volume.restrict (Ioo a b),
      IntegrableOn (fun y ↦ ((x - y : ℝ) : ℂ) ^ (α - 1) • f y) (Ioo a x) := by
  filter_upwards [(integrable_triangleIntegrand hα hf).prod_right_ae,
    ae_restrict_mem measurableSet_Ioo] with x hx hxab
  simpa only [triangleIntegrand_apply_right, integrable_indicator_iff measurableSet_Iio,
    IntegrableOn, Measure.restrict_Ioo_restrict_Iio hxab.2.le] using hx

/-- For `0 < Re α` the left-sided integral maps functions integrable on `(a, b)` to functions
integrable on `(a, b)`. -/
theorem integrableOn_riemannLiouvilleIntegral (hα : 0 < α.re) (hf : IntegrableOn f (Ioo a b)) :
    IntegrableOn (riemannLiouvilleIntegral α a f) (Ioo a b) := by
  refine ((integrable_triangleIntegrand hα hf).integral_prod_left.smul
    (Complex.Gamma α)⁻¹).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simp only [Pi.smul_apply, triangleIntegrand_apply_right]
  rw [integral_indicator measurableSet_Iio, Measure.restrict_Ioo_restrict_Iio hx.2.le,
    riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hx.1.le,
    integral_Ioc_eq_integral_Ioo]

/-! ### The semigroup law -/

/-- **The semigroup law of the right-sided integral at a point**: for `0 < Re α`, `0 < Re β` and
`x ≤ b`, `I^α_{b-} I^β_{b-} f(x) = I^{α + β}_{b-} f(x)` if `f` is a.e. strongly measurable
on `(x, b)` and `(u - x)^(Re α + Re β - 1) ‖f(u)‖` is integrable there. -/
theorem riemannLiouvilleIntegralRight_riemannLiouvilleIntegralRight_of_integrableOn
    (hα : 0 < α.re) (hβ : 0 < β.re) (hxb : x ≤ b)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioo x b)))
    (hw : IntegrableOn (fun u ↦ (u - x) ^ (α.re + β.re - 1) * ‖f u‖) (Ioo x b)) :
    riemannLiouvilleIntegralRight α b (riemannLiouvilleIntegralRight β b f) x =
      riemannLiouvilleIntegralRight (α + β) b f x := by
  have hm' : AEStronglyMeasurable ((Iio b).indicator f) (volume.restrict (Ioi x)) := by
    rwa [aestronglyMeasurable_indicator_iff measurableSet_Iio, Measure.restrict_restrict
      measurableSet_Iio, Iio_inter_Ioi]
  have hw' : IntegrableOn (fun t ↦ t ^ (α.re + β.re - 1) * ‖(Iio b).indicator f (x + t)‖)
      (Ioi 0) := by
    have h : IntegrableOn (fun u ↦ (u - x) ^ (α.re + β.re - 1) * ‖(Iio b).indicator f u‖)
        (Ioi x) := by
      have hi : (fun u ↦ (u - x) ^ (α.re + β.re - 1) * ‖(Iio b).indicator f u‖) =
          (Iio b).indicator fun u ↦ (u - x) ^ (α.re + β.re - 1) * ‖f u‖ := by
        ext u
        rw [norm_indicator_eq_indicator_norm, indicator_mul_right]
      rwa [hi, IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
    simpa only [add_sub_cancel_right, add_comm x] using
      (integrableOn_Ioi_comp_add_right_iff
        (f := fun u ↦ (u - x) ^ (α.re + β.re - 1) * ‖(Iio b).indicator f u‖)
        (a := 0) (c := x)).2 (by rwa [zero_add])
  rw [riemannLiouvilleIntegralRight_eq_weylIntegral_indicator α _ hxb, ← weylIntegral_indicator_Iio,
    weylIntegral_weylIntegral hα hβ hm' hw',
    riemannLiouvilleIntegralRight_eq_weylIntegral_indicator _ f hxb]

/-- **The semigroup law at a point**: for `0 < Re α`, `0 < Re β` and `a ≤ x`,
`I^α_{a+} I^β_{a+} f(x) = I^{α + β}_{a+} f(x)` if `f` is a.e. strongly measurable
on `(a, x)` and `(x - u)^(Re α + Re β - 1) ‖f(u)‖` is integrable there. -/
theorem riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn
    (hα : 0 < α.re) (hβ : 0 < β.re) (hax : a ≤ x)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioo a x)))
    (hw : IntegrableOn (fun u ↦ (x - u) ^ (α.re + β.re - 1) * ‖f u‖) (Ioo a x)) :
    riemannLiouvilleIntegral α a (riemannLiouvilleIntegral β a f) x =
      riemannLiouvilleIntegral (α + β) a f x := by
  have h := riemannLiouvilleIntegralRight_riemannLiouvilleIntegralRight_of_integrableOn hα hβ hax
    (hm.comp_measurePreserving (measurePreserving_add_sub_restrict_Ioo a x))
    (by simpa only [Function.comp_apply, add_sub_cancel_left, add_sub_cancel_right,
      show ∀ y, x - (a + x - y) = y - a from fun y ↦ by ring] using hw.comp_sub_left_Ioo (a + x))
  simp only [riemannLiouvilleIntegral_eq_riemannLiouvilleIntegralRight_comp_sub _ a x,
    sub_sub_cancel, add_sub_cancel_right]
  exact h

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
