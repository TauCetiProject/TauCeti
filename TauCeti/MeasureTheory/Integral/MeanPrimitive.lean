/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Sign
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# The mean primitive of an integrable function

The mean primitive of an integrable `f : ℝ → ℝ` is `(ε f)(x) = ½ ∫ sign(x - y) f(y) dy`, the mean
of the primitives of `f` that vanish at `-∞` and at `+∞`. The operator `ε` is skew-adjoint for the
pairing `∫ f g`, it inverts the derivative on integrable functions, and it exchanges even and odd
functions. The pairing `∫ f · ε g` is the skew form attached to the orthogonal ensembles of random
matrix theory.

## Main definitions

* `TauCeti.meanPrimitive f`: the mean primitive of `f`.

## Main results

* `TauCeti.continuous_meanPrimitive`, `TauCeti.abs_meanPrimitive_le`: the mean primitive of an
  integrable function is continuous and bounded.
* `MeasureTheory.Integrable.meanPrimitive_sub_meanPrimitive`,
  `MeasureTheory.Integrable.meanPrimitive_eq_intervalIntegral_of_even`: its increments are the
  integrals of `f`, and for even `f` it is the primitive vanishing at `0`.
* `MeasureTheory.Integrable.hasDerivAt_meanPrimitive`: it is differentiable at the points of
  continuity of `f`, with derivative `f`.
* `TauCeti.meanPrimitive_add_mul`: the mean primitive under an affine change of variables.
* `MeasureTheory.Integrable.meanPrimitive_eq_setIntegral_Iic`: `ε f` is the primitive
  `x ↦ ∫_{-∞}^x f` minus the constant `½ ∫ f`.
* `TauCeti.meanPrimitive_eq_of_hasDerivAt`: the mean primitive inverts the derivative.
* `TauCeti.integral_mul_meanPrimitive`: skew-adjointness.
* `MeasureTheory.Integrable.mul_sign_sub_div_two_mul`,
  `MeasureTheory.Integrable.integral_mul_sign_sub_div_two_mul`: the double integral of
  `f(x) ½ sign(x - y) g(y)`, as an integral against a mean primitive.
* `MeasureTheory.Integrable.meanPrimitive_indicator_compl_Ioo`,
  `MeasureTheory.Integrable.meanPrimitive_indicator_compl_Ioo_of_odd`: cutting off a function in an
  interval over which its integral vanishes, for instance an odd function in a symmetric interval,
  does not change its mean primitive outside the interval.

## References

* C. A. Tracy and H. Widom, *Correlation functions, cluster functions, and spacing distributions
  for random matrices*, J. Stat. Phys. 92 (1998), 809–835.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

variable {f g : ℝ → ℝ}

/-- The **mean primitive** `x ↦ ½ ∫ sign(x - y) f(y) dy` of a function on the line. -/
def meanPrimitive (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, (SignType.sign (x - y) : ℝ) / 2 * f y

/-- The defining formula of `TauCeti.meanPrimitive`. -/
theorem meanPrimitive_def (f : ℝ → ℝ) (x : ℝ) :
    meanPrimitive f x = ∫ y, (SignType.sign (x - y) : ℝ) / 2 * f y :=
  (rfl)

/-- The half-sign `sign(t) / 2` is bounded by `1 / 2`. -/
theorem abs_sign_div_two_le (t : ℝ) : |(SignType.sign t : ℝ) / 2| ≤ 1 / 2 := by
  rcases lt_trichotomy t 0 with h | h | h <;> simp [h, abs_div]

/-- The half-sign kernel `(x, y) ↦ sign(x - y) / 2` is skew. -/
theorem sign_sub_div_two_swap (x y : ℝ) :
    (SignType.sign (y - x) : ℝ) / 2 = -((SignType.sign (x - y) : ℝ) / 2) := by
  rw [← neg_sub x y, Left.sign_neg, SignType.coe_neg, neg_div]

/-- The half-sign kernel `(x, y) ↦ sign(x - y) / 2` is measurable. -/
theorem measurable_sign_sub_div_two :
    Measurable fun p : ℝ × ℝ ↦ (SignType.sign (p.1 - p.2) : ℝ) / 2 := by
  have h : Measurable fun t : ℝ ↦ (SignType.sign t : ℝ) := by
    have h' (t : ℝ) : (SignType.sign t : ℝ) = if 0 < t then 1 else if t < 0 then -1 else 0 := by
      rw [sign_apply]
      split_ifs <;> simp
    simp_rw [h']
    exact measurable_const.ite measurableSet_Ioi
      (measurable_const.ite measurableSet_Iio measurable_const)
  exact (h.comp (measurable_fst.sub measurable_snd)).div_const 2

/-- The integrand of the mean primitive of an integrable function is integrable. -/
theorem integrable_sign_sub_div_two_mul (hf : Integrable f) (x : ℝ) :
    Integrable fun y ↦ (SignType.sign (x - y) : ℝ) / 2 * f y :=
  hf.bdd_mul (measurable_sign_sub_div_two.comp measurable_prodMk_left).aestronglyMeasurable
    (.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using abs_sign_div_two_le (x - y))

/-- The product of integrable functions `f` and `g` of two variables with the half-sign kernel,
`f(x) ½ sign(x - y) g(y)`, is integrable. -/
theorem _root_.MeasureTheory.Integrable.mul_sign_sub_div_two_mul {μ ν : Measure ℝ}
    (hf : Integrable f μ) (hg : Integrable g ν) :
    Integrable (fun p : ℝ × ℝ ↦ f p.1 * ((SignType.sign (p.1 - p.2) : ℝ) / 2) * g p.2)
      (μ.prod ν) := by
  refine ((hf.mul_prod hg).bdd_mul measurable_sign_sub_div_two.aestronglyMeasurable
    (.of_forall fun p ↦ by
      simpa only [Real.norm_eq_abs] using abs_sign_div_two_le (p.1 - p.2))).congr
    (.of_forall fun p ↦ ?_)
  ring

/-- A function whose product with a nonzero multiple of a slice of the half-sign kernel is
integrable is itself integrable. -/
private theorem integrableOn_of_integrable_sign_sub_div_two_mul {B : Set ℝ} {x c : ℝ} (hc : c ≠ 0)
    (h : IntegrableOn (fun y ↦ c * ((SignType.sign (x - y) : ℝ) / 2) * g y) B) :
    IntegrableOn g B := by
  refine (Integrable.bdd_mul (c := 2 / |c|) h
    (f := fun y ↦ 4 / c * ((SignType.sign (x - y) : ℝ) / 2))
    ((measurable_sign_sub_div_two.comp measurable_prodMk_left).const_mul _).aestronglyMeasurable
    (.of_forall fun y ↦ ?_)).congr ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      div_mul_eq_mul_div, div_le_div_iff_of_pos_right (abs_pos.2 hc)]
    linarith [abs_sign_div_two_le (x - y)]
  · filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume x)] with y hy
    have hsq : (SignType.sign (x - y) : ℝ) * (SignType.sign (x - y) : ℝ) = 1 := by
      rcases lt_or_gt_of_ne (sub_ne_zero.2 hy.symm) with h | h <;> simp [h]
    field_simp
    linear_combination 4 * g y * hsq

/-- **Pairings through the half-sign kernel are integrals against mean primitives**: the integral of
`f(x) ½ sign(x - y) g(y)` over `y ∈ B` and over `x` is `∫ f · ε (1_B g)`. If `g` is not integrable
on `B`, then both sides are zero. -/
theorem _root_.MeasureTheory.Integrable.integral_mul_sign_sub_div_two_mul {μ : Measure ℝ}
    [SFinite μ] {B : Set ℝ} (hf : Integrable f μ) (hB : NullMeasurableSet B) :
    ∫ p : ℝ × ℝ, f p.1 * ((SignType.sign (p.1 - p.2) : ℝ) / 2) * g p.2 ∂μ.prod (volume.restrict B) =
      ∫ x, f x * meanPrimitive (B.indicator g) x ∂μ := by
  have hmean (x : ℝ) : meanPrimitive (B.indicator g) x =
      ∫ y in B, (SignType.sign (x - y) : ℝ) / 2 * g y := by
    rw [meanPrimitive_def]
    simp only [← indicator_mul_right B fun y ↦ (SignType.sign (x - y) : ℝ) / 2]
    rw [integral_indicator₀ hB]
  by_cases hg : IntegrableOn g B
  · rw [integral_prod _ (hf.mul_sign_sub_div_two_mul hg)]
    simp only [hmean, mul_assoc, integral_const_mul]
  have hzero (x : ℝ) : meanPrimitive (B.indicator g) x = 0 := by
    rw [hmean]
    exact integral_undef fun h ↦ hg <|
      integrableOn_of_integrable_sign_sub_div_two_mul one_ne_zero (by simpa [IntegrableOn] using h)
  simp only [hzero, mul_zero, integral_zero]
  by_cases hi : Integrable (fun p : ℝ × ℝ ↦ f p.1 * ((SignType.sign (p.1 - p.2) : ℝ) / 2) * g p.2)
      (μ.prod (volume.restrict B))
  · rw [integral_prod _ hi]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hi.prod_right_ae] with x hx
    have hfx : f x = 0 := by_contra fun h ↦
      hg (integrableOn_of_integrable_sign_sub_div_two_mul h hx)
    simp [hfx]
  · exact integral_undef hi

/-- The mean primitive of `f` is bounded by half the `L¹` norm of `f`. -/
theorem abs_meanPrimitive_le (hf : Integrable f) (x : ℝ) :
    |meanPrimitive f x| ≤ 1 / 2 * ∫ y, |f y| := by
  rw [meanPrimitive_def, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono
    (integrable_sign_sub_div_two_mul hf x).abs (hf.abs.const_mul _) fun y ↦ ?_)
  simp only [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_sign_div_two_le _) (abs_nonneg _)

/-- The mean primitive of an integrable function is continuous. -/
theorem continuous_meanPrimitive (hf : Integrable f) : Continuous (meanPrimitive f) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  refine continuousAt_of_dominated (bound := fun y ↦ 1 / 2 * |f y|)
    (.of_forall fun x ↦ (integrable_sign_sub_div_two_mul hf x).aestronglyMeasurable)
    (.of_forall fun x ↦ .of_forall fun y ↦ ?_) (hf.abs.const_mul _) ?_
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_sign_div_two_le _) (abs_nonneg _)
  · filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) x)] with y hy
    have h : ContinuousAt (fun t : ℝ ↦ SignType.sign (t - y)) x :=
      (continuousAt_sign_of_ne_zero (sub_ne_zero.2 (Ne.symm hy))).comp
        (f := fun t : ℝ ↦ t - y) (by fun_prop)
    exact (((continuous_of_discreteTopology (f := fun s : SignType ↦ (s : ℝ))).continuousAt.comp
      h).div_const 2).mul_const _

/-- Increments of the mean primitive are integrals: `(ε f)(b) - (ε f)(a) = ∫_a^b f`. -/
theorem _root_.MeasureTheory.Integrable.meanPrimitive_sub_meanPrimitive (hf : Integrable f)
    (a b : ℝ) :
    meanPrimitive f b - meanPrimitive f a = ∫ x in a..b, f x := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, ← this b a (le_of_not_ge hab), neg_sub]
  rw [meanPrimitive_def, meanPrimitive_def, ← integral_sub (integrable_sign_sub_div_two_mul hf b)
    (integrable_sign_sub_div_two_mul hf a), intervalIntegral.integral_of_le hab,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) a),
    compl_mem_ae_iff.2 (measure_singleton (μ := volume) b)] with y hya hyb
  rcases lt_or_gt_of_ne hya with ha | ha
  · simp [ha.trans_le hab, ha, not_lt.2 ha.le]
  · rcases lt_or_gt_of_ne hyb with hb | hb
    · simp only [sub_pos.2 hb, sub_neg.2 ha, sign_pos, sign_neg, SignType.coe_one,
        SignType.coe_neg_one, indicator_of_mem (show y ∈ Ioc a b from ⟨ha, hb.le⟩)]
      ring
    · simp [ha, hb, not_le.2 hb]

/-- The mean primitive of an integrable function `f` has derivative `f x` at the points `x` of
continuity of `f`. -/
theorem _root_.MeasureTheory.Integrable.hasDerivAt_meanPrimitive (hf : Integrable f) {x : ℝ}
    (hx : ContinuousAt f x) : HasDerivAt (meanPrimitive f) (f x) x := by
  have h := (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (a := x) (b := x))
    (hf.aestronglyMeasurable.stronglyMeasurableAtFilter) hx).const_add (meanPrimitive f x)
  simpa only [← hf.meanPrimitive_sub_meanPrimitive, add_sub_cancel] using h

/-- The mean primitive under an affine change of variables. -/
theorem meanPrimitive_add_mul (f : ℝ → ℝ) (a : ℝ) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    meanPrimitive f (a + h * x) = h * meanPrimitive (fun y ↦ f (a + h * y)) x := by
  have h1 := Measure.integral_comp_mul_left
    (fun y ↦ (SignType.sign (a + h * x - (a + y)) : ℝ) / 2 * f (a + y)) h
  rw [integral_add_left_eq_self (fun y ↦ (SignType.sign (a + h * x - y) : ℝ) / 2 * f y) a,
    ← meanPrimitive_def, smul_eq_mul, abs_inv, eq_inv_mul_iff_mul_eq₀ (abs_ne_zero.2 hh)] at h1
  rw [← h1, meanPrimitive_def, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [add_sub_add_left_eq_sub, ← mul_sub, sign_mul, SignType.coe_mul]
  linear_combination (SignType.sign (x - y) : ℝ) / 2 * f (a + h * y) * abs_mul_sign h

/-- The half-sign kernel on a set `B`, for a function `f` integrable on `B` and a point `x` that is
not an atom of the restriction of `μ` to `B`:
`∫_B ½ sign(x - y) f(y) dμ(y) = ∫_{B ∩ (-∞, x]} f dμ - ½ ∫_B f dμ`. -/
theorem _root_.MeasureTheory.IntegrableOn.setIntegral_sign_sub_div_two_mul {μ : Measure ℝ}
    {B : Set ℝ} (hf : IntegrableOn f B μ) {x : ℝ} (hx : μ.restrict B {x} = 0) :
    ∫ y in B, (SignType.sign (x - y) : ℝ) / 2 * f y ∂μ =
      (∫ y in Iic x ∩ B, f y ∂μ) - (∫ y in B, f y ∂μ) / 2 := by
  have h : ∀ᵐ y ∂μ.restrict B, (SignType.sign (x - y) : ℝ) / 2 * f y =
      (Iic x).indicator f y - f y / 2 := by
    filter_upwards [compl_mem_ae_iff.2 hx] with y hy
    rcases lt_or_gt_of_ne (mt mem_singleton_iff.2 hy) with hyx | hyx
    · rw [indicator_of_mem (mem_Iic.2 hyx.le), sign_pos (sub_pos.2 hyx), SignType.coe_one]
      ring
    · rw [indicator_of_notMem (notMem_Iic.2 hyx), sign_neg (sub_neg.2 hyx), SignType.coe_neg_one]
      ring
  rw [integral_congr_ae h, integral_sub (Integrable.indicator hf measurableSet_Iic)
    (Integrable.div_const hf 2), integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, integral_div]

/-- For integrable `f`, `ε f` is the primitive that vanishes at `-∞`, minus half the integral. -/
theorem _root_.MeasureTheory.Integrable.meanPrimitive_eq_setIntegral_Iic (hf : Integrable f)
    (x : ℝ) : meanPrimitive f x = (∫ y in Iic x, f y) - (∫ y, f y) / 2 := by
  rw [meanPrimitive_def]
  simpa using hf.integrableOn.setIntegral_sign_sub_div_two_mul (B := univ) (measure_singleton x)

/-- **The mean primitive inverts the derivative**: if `g' = f` and both functions are integrable,
then the mean primitive of `f` is `g`. -/
theorem meanPrimitive_eq_of_hasDerivAt (hd : ∀ x, HasDerivAt g (f x) x) (hf : Integrable f)
    (hg : Integrable g) : meanPrimitive f = g := by
  funext x
  have hi := integrable_sign_sub_div_two_mul hf x
  have hbot := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := x) (fun y _ ↦ hd y)
    hf.integrableOn hg.integrableOn
  have htop := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := x) (fun y _ ↦ hd y)
    hf.integrableOn hg.integrableOn
  have h1 : ∫ y in Iic x, (SignType.sign (x - y) : ℝ) / 2 * f y = 1 / 2 * g x := by
    rw [integral_Iic_eq_integral_Iio, setIntegral_congr_fun (g := fun y ↦ 1 / 2 * f y)
      measurableSet_Iio fun y (hy : y < x) ↦ by simp [sub_pos.2 hy], integral_const_mul,
      ← integral_Iic_eq_integral_Iio, integral_Iic_of_hasDerivAt_of_tendsto' (fun y _ ↦ hd y)
        hf.integrableOn hbot, sub_zero]
  have h2 : ∫ y in Ioi x, (SignType.sign (x - y) : ℝ) / 2 * f y = 1 / 2 * g x := by
    rw [setIntegral_congr_fun (g := fun y ↦ -(1 / 2) * f y) measurableSet_Ioi
      fun y (hy : x < y) ↦ by simp [sub_neg.2 hy, neg_div], integral_const_mul,
      integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ ↦ hd y) hf.integrableOn htop]
    ring
  rw [meanPrimitive_def, ← setIntegral_univ, ← Iic_union_Ioi (a := x),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hi.integrableOn hi.integrableOn,
    h1, h2]
  ring

/-- **Skew-adjointness of the mean primitive**: `∫ f · ε g = -∫ g · ε f`. -/
theorem integral_mul_meanPrimitive (hf : Integrable f) (hg : Integrable g) :
    ∫ x, f x * meanPrimitive g x = -∫ x, g x * meanPrimitive f x := by
  calc ∫ x, f x * meanPrimitive g x
      = ∫ x, ∫ y, f x * ((SignType.sign (x - y) : ℝ) / 2) * g y := by
        simp_rw [meanPrimitive_def, ← integral_const_mul, mul_assoc]
    _ = ∫ y, ∫ x, f x * ((SignType.sign (x - y) : ℝ) / 2) * g y :=
        integral_integral_swap (hf.mul_sign_sub_div_two_mul hg)
    _ = -∫ y, g y * meanPrimitive f y := by
        rw [← integral_neg]
        simp_rw [meanPrimitive_def, ← integral_const_mul, ← integral_neg]
        refine integral_congr_ae (.of_forall fun y ↦ integral_congr_ae (.of_forall fun x ↦ ?_))
        simp only
        rw [sign_sub_div_two_swap y x]
        ring

/-- The mean primitive exchanges parities: if `f(-y) = c f(y)`, then
`(ε f)(-x) = -c (ε f)(x)`. -/
theorem meanPrimitive_apply_neg {c : ℝ} (hf : ∀ y, f (-y) = c * f y) (x : ℝ) :
    meanPrimitive f (-x) = -c * meanPrimitive f x := by
  rw [meanPrimitive_def, meanPrimitive_def, ← integral_neg_eq_self, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only
  rw [hf, neg_sub_neg, sign_sub_div_two_swap x y]
  ring

/-- The mean primitive of an even integrable function is its primitive that vanishes at `0`. -/
theorem _root_.MeasureTheory.Integrable.meanPrimitive_eq_intervalIntegral_of_even
    (hf : Integrable f) (he : f.Even) (x : ℝ) :
    meanPrimitive f x = ∫ y in (0)..x, f y := by
  have h0 := meanPrimitive_apply_neg (c := 1) (f := f) (fun y ↦ by rw [he y, one_mul]) 0
  rw [neg_zero] at h0
  rw [← hf.meanPrimitive_sub_meanPrimitive, show meanPrimitive f 0 = 0 by linarith, sub_zero]

/-- The mean primitive of a sum of integrable functions. -/
theorem meanPrimitive_add (hf : Integrable f) (hg : Integrable g) :
    meanPrimitive (f + g) = meanPrimitive f + meanPrimitive g := by
  funext x
  simp only [meanPrimitive_def, Pi.add_apply, mul_add]
  exact integral_add (integrable_sign_sub_div_two_mul hf x) (integrable_sign_sub_div_two_mul hg x)

/-- **Cutting off a function in an interval over which its integral vanishes** does not change its
mean primitive outside the interval. -/
theorem _root_.MeasureTheory.Integrable.meanPrimitive_indicator_compl_Ioo (hf : Integrable f)
    {a b x : ℝ} (h0 : ∫ y in Ioo a b, f y = 0) (hx : x ∉ Ioo a b) :
    meanPrimitive ((Ioo a b)ᶜ.indicator f) x = meanPrimitive f x := by
  -- On the interval `sign (x - y)` does not depend on `y`.
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ y ∈ Ioo a b, (SignType.sign (x - y) : ℝ) / 2 * f y = c * f y := by
    rcases le_or_gt x a with hxa | hxa
    · exact ⟨-1 / 2, fun y hy ↦ by simp [sign_neg (sub_neg.2 (hxa.trans_lt hy.1))]⟩
    · have hbx : b ≤ x := not_lt.1 fun h ↦ hx ⟨hxa, h⟩
      exact ⟨1 / 2, fun y hy ↦ by simp [sign_pos (sub_pos.2 (hy.2.trans_le hbx))]⟩
  have hcut : meanPrimitive ((Ioo a b).indicator f) x = 0 := by
    rw [meanPrimitive_def]
    simp only [← indicator_mul_right (Ioo a b) fun y ↦ (SignType.sign (x - y) : ℝ) / 2]
    rw [integral_indicator measurableSet_Ioo, setIntegral_congr_fun measurableSet_Ioo hc,
      integral_const_mul, h0, mul_zero]
  have h := congrFun (meanPrimitive_add (hf.indicator (measurableSet_Ioo (a := a) (b := b)).compl)
    (hf.indicator (measurableSet_Ioo (a := a) (b := b)))) x
  rw [indicator_compl_add_self, Pi.add_apply, hcut, add_zero] at h
  exact h.symm

/-- **Cutting off an odd function in a symmetric interval** does not change its mean primitive
outside the interval. -/
theorem _root_.MeasureTheory.Integrable.meanPrimitive_indicator_compl_Ioo_of_odd
    (hf : Integrable f) (ho : f.Odd) {s x : ℝ} (hx : s ≤ |x|) :
    meanPrimitive ((Ioo (-s) s)ᶜ.indicator f) x = meanPrimitive f x :=
  hf.meanPrimitive_indicator_compl_Ioo (setIntegral_eq_zero_of_odd (by simp) (.of_forall ho))
    fun h ↦ hx.not_gt (abs_lt.2 h)

/-- The mean primitive of a difference of integrable functions. -/
theorem meanPrimitive_sub (hf : Integrable f) (hg : Integrable g) :
    meanPrimitive (f - g) = meanPrimitive f - meanPrimitive g := by
  funext x
  simp only [meanPrimitive_def, Pi.sub_apply, mul_sub]
  exact integral_sub (integrable_sign_sub_div_two_mul hf x) (integrable_sign_sub_div_two_mul hg x)

/-- The mean primitive of a scalar multiple. -/
theorem meanPrimitive_const_smul (a : ℝ) (f : ℝ → ℝ) :
    meanPrimitive (a • f) = a • meanPrimitive f := by
  funext x
  simp only [meanPrimitive_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, integral_const_mul]

end TauCeti
