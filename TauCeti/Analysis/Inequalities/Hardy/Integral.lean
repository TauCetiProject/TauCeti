/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Inequalities.HomogeneousKernel
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Hardy's integral inequalities with power weights

For `p ≥ 1`, a real `ε` and every almost everywhere measurable `f : ℝ → ℝ≥0∞` on `(0, ∞)`:

* if `ε < 1 - 1/p`,
  `∫₀^∞ (∫₀ˣ f)^p x^(p(ε - 1)) dx ≤ (1 - 1/p - ε)^(-p) ∫₀^∞ f^p x^(εp) dx`;
* if `ε > 1 - 1/p`,
  `∫₀^∞ (∫ₓ^∞ f)^p x^(p(ε - 1)) dx ≤ (ε - 1 + 1/p)^(-p) ∫₀^∞ f^p x^(εp) dx`.

The case `ε = 0` of the first is Hardy's integral inequality
`∫₀^∞ (F/x)^p ≤ (p/(p - 1))^p ∫₀^∞ f^p` for `F(x) = ∫₀ˣ f`, and the case `ε = 1` of the second is
`∫₀^∞ (∫ₓ^∞ f)^p ≤ p^p ∫₀^∞ (x f)^p`. The values are in `ℝ≥0∞`, so no integrability hypothesis is
needed. Applied to the derivative of a function, they give the inequalities

* `∫₀^∞ (‖F(x)‖/x)^p dx ≤ (p/(p - 1))^p ∫₀^∞ ‖F'‖^p` for `p > 1` and `F` absolutely continuous on
  every compact subinterval of `(0, ∞)` with `F(x) → 0` as `x → 0⁺`;
* `∫₀^∞ ‖G‖^p ≤ p^p ∫₀^∞ ‖x G'‖^p` for `p ≥ 1` and `G` absolutely continuous on every compact
  subinterval of `(0, ∞)` with `G(x) → 0` as `x → ∞`,

for functions valued in a finite-dimensional real normed space.

## Main results

* `TauCeti.kernelConstant_hardy_rpow_weight` and `TauCeti.kernelConstant_hardy_tail_rpow_weight`:
  the constants of the kernels `y^(ε - 1) x^(-ε) 1_{x ≤ y}` and `y^(ε - 1) x^(-ε) 1_{y ≤ x}`.
* `TauCeti.hardy_rpow_weight_le`: Hardy's inequality with a power weight.
* `TauCeti.hardy_tail_rpow_weight_le`: its tail form.
* `TauCeti.hardy_deriv_le`: Hardy's inequality for a function vanishing at `0⁺` and its derivative.
* `TauCeti.hardy_deriv_tail_le`: the companion inequality for a function vanishing at `∞`.

## Method

Both weighted inequalities are the operator form `TauCeti.lintegral_rpow_lintegral_kernel_le` of
the theorem on kernels homogeneous of degree `-1` (Hardy–Littlewood–Pólya, Theorem 319 (b)),
applied to `x ↦ x^ε f(x)`, for the kernels `K(x, y) = y^(ε - 1) x^(-ε) 1_{x ≤ y}` and
`K(x, y) = y^(ε - 1) x^(-ε) 1_{y ≤ x}`, whose constants are `∫₀¹ x^(-ε - 1/p) dx` and
`∫₁^∞ x^(-ε - 1/p) dx`. For the inequalities with derivatives, the fundamental theorem of calculus
for absolutely continuous functions gives `‖F(x)‖ ≤ ∫₀ˣ ‖F'‖` and `‖G(x)‖ ≤ ∫ₓ^∞ ‖G'‖` in the limit
(`TauCeti.eNorm_le_lintegral_Ioc_deriv_of_tendsto_nhdsGT` and
`TauCeti.eNorm_le_lintegral_Ici_deriv_of_tendsto_atTop`), and the weighted inequalities with
`ε = 0` and `ε = 1` conclude.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 319, p. 229; Theorems 327, 328 and 330, pp. 240–246.
* A. A. Balinsky, W. D. Evans and R. T. Lewis, *The Analysis and Geometry of Hardy's Inequality*,
  Universitext, Springer, 2015, Theorem 1.2.1, p. 3, and Corollary 1.2.2, p. 5.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti

/-- The kernel theorem for a power-weighted kernel `y^(ε - 1) x^(-ε)` cut off by a relation `r`
invariant under dilations, rewritten for the function `x ↦ x^ε f(x)`. -/
private theorem lintegral_rpow_weight_le_kernelConstant {r : ℝ → ℝ → Prop} [DecidableRel r]
    (hr : MeasurableSet {z : ℝ × ℝ | r z.1 z.2})
    (hrc : ∀ c x y : ℝ, 0 < c → (r (c * x) (c * y) ↔ r x y))
    {p ε : ℝ} (hp : 1 ≤ p) {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    ∫⁻ y in Ioi 0, (∫⁻ x in {x | r x y} ∩ Ioi 0, f x) ^ p * ENNReal.ofReal (y ^ (p * (ε - 1))) ≤
      kernelConstant
          (fun x y ↦ if r x y then ENNReal.ofReal (y ^ (ε - 1) * x ^ (-ε)) else 0) p ^ p *
        ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  set K : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ if r x y then ENNReal.ofReal (y ^ (ε - 1) * x ^ (-ε)) else 0
  have hKm : Measurable (Function.uncurry K) :=
    Measurable.ite hr ((measurable_snd.pow_const _).mul (measurable_fst.pow_const _)).ennreal_ofReal
      measurable_const
  have hK (c x y : ℝ) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
      K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y := by
    simp only [K, hrc c x y hc]
    split_ifs
    · have hc' : c ^ (ε - 1) * c ^ (-ε) = c⁻¹ := by
        rw [← Real.rpow_add hc, show ε - 1 + -ε = -1 by ring, Real.rpow_neg_one]
      rw [← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le),
        Real.mul_rpow hc.le hy.le, Real.mul_rpow hc.le hx.le, ← hc']
      ring_nf
    · rw [mul_zero]
  have hmain := lintegral_rpow_lintegral_kernel_le hKm hK hp
    (f := fun x ↦ ENNReal.ofReal (x ^ ε) * f x)
    ((measurable_id.pow_const ε).ennreal_ofReal.aemeasurable.mul hf)
  refine le_of_eq_of_le ?_ (hmain.trans_eq ?_)
  · refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    have hS : MeasurableSet {x | r x y} := measurable_prodMk_right hr
    have hin : ∫⁻ x in Ioi 0, K x y * (ENNReal.ofReal (x ^ ε) * f x) =
        ENNReal.ofReal (y ^ (ε - 1)) * ∫⁻ x in {x | r x y} ∩ Ioi 0, f x := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← Measure.restrict_restrict hS,
        ← lintegral_indicator hS]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      simp only [K, indicator, mem_ofPred_eq]
      split_ifs
      · rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
          ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, mul_one]
      · rw [zero_mul]
    rw [hin, ENNReal.mul_rpow_of_nonneg _ _ hp0, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0,
      ← Real.rpow_mul hy.le, mul_comm (ε - 1), mul_comm]
  · congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0,
      ← Real.rpow_mul hx.le, mul_comm]

/-- The constant of a power-weighted kernel `y^(ε - 1) x^(-ε)` cut off by a relation `r`. -/
private theorem kernelConstant_rpow_weight {r : ℝ → ℝ → Prop} [DecidableRel r]
    (hr : MeasurableSet {x : ℝ | r x 1}) (p ε : ℝ) :
    kernelConstant (fun x y ↦ if r x y then ENNReal.ofReal (y ^ (ε - 1) * x ^ (-ε)) else 0) p =
      ∫⁻ x in {x | r x 1} ∩ Ioi 0, ENNReal.ofReal (x ^ (-ε - p⁻¹)) := by
  rw [kernelConstant_def, ← Measure.restrict_restrict hr, ← lintegral_indicator hr]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  simp only [indicator, mem_ofPred_eq, Real.one_rpow, one_mul]
  split_ifs
  · rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hx, sub_eq_add_neg]
  · rw [zero_mul]

/-- The weighted Hardy kernel `K(x, y) = y^(ε - 1) x^(-ε) 1_{x ≤ y}`, homogeneous of degree `-1`,
has constant `(1 - 1/p - ε)⁻¹` when `ε < 1 - 1/p`. -/
theorem kernelConstant_hardy_rpow_weight {p ε : ℝ} (hε : ε < 1 - p⁻¹) :
    kernelConstant (fun x y ↦ if x ≤ y then ENNReal.ofReal (y ^ (ε - 1) * x ^ (-ε)) else 0) p =
      ENNReal.ofReal (1 - p⁻¹ - ε)⁻¹ := by
  rw [kernelConstant_rpow_weight measurableSet_Iic, Iic_def, Iic_inter_Ioi,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    lintegral_ofReal_rpow_Ioo (by linarith) zero_le_one, Real.one_rpow]
  congr 1
  ring

/-- The weighted tail kernel `K(x, y) = y^(ε - 1) x^(-ε) 1_{y ≤ x}`, homogeneous of degree `-1`,
has constant `(ε - 1 + 1/p)⁻¹` when `ε > 1 - 1/p`. -/
theorem kernelConstant_hardy_tail_rpow_weight {p ε : ℝ} (hε : 1 - p⁻¹ < ε) :
    kernelConstant (fun x y ↦ if y ≤ x then ENNReal.ofReal (y ^ (ε - 1) * x ^ (-ε)) else 0) p =
      ENNReal.ofReal (ε - 1 + p⁻¹)⁻¹ := by
  rw [kernelConstant_rpow_weight measurableSet_Ici, Ici_def,
    inter_eq_left.2 (Ici_subset_Ioi.2 one_pos), ← Measure.restrict_congr_set Ioi_ae_eq_Ici,
    lintegral_ofReal_rpow_Ioi_of_lt (by linarith) one_pos, Real.one_rpow, neg_div, ← div_neg,
    one_div]
  congr 2
  ring

/-- **Hardy's inequality with a power weight** (Hardy–Littlewood–Pólya, Theorem 330;
Balinsky–Evans–Lewis, Theorem 1.2.1, (1.2.1)): for `p ≥ 1` and `ε < 1 - 1/p`,
`∫₀^∞ (∫₀ˣ f)^p x^(p(ε - 1)) dx ≤ (1 - 1/p - ε)^(-p) ∫₀^∞ f^p x^(εp) dx`. -/
theorem hardy_rpow_weight_le {p ε : ℝ} (hp : 1 ≤ p) (hε : ε < 1 - p⁻¹) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    ∫⁻ x in Ioi 0, (∫⁻ t in Ioc 0 x, f t) ^ p * ENNReal.ofReal (x ^ (p * (ε - 1))) ≤
      ENNReal.ofReal ((1 - p⁻¹ - ε) ^ (-p)) *
        ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) := by
  have hc : 0 < 1 - p⁻¹ - ε := by linarith
  have h := lintegral_rpow_weight_le_kernelConstant (r := (· ≤ ·))
    (measurableSet_le measurable_fst measurable_snd) (fun c x y hc ↦ mul_le_mul_iff_right₀ hc) hp
    (ε := ε) hf
  rw [kernelConstant_hardy_rpow_weight hε,
    ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hc.le) (zero_le_one.trans hp),
    Real.inv_rpow hc.le, ← Real.rpow_neg hc.le] at h
  simpa only [Iic_def, Iic_inter_Ioi] using h

/-- **The tail form of Hardy's inequality with a power weight** (Balinsky–Evans–Lewis,
Theorem 1.2.1, (1.2.2); Hardy–Littlewood–Pólya, Theorem 330): for `p ≥ 1` and `ε > 1 - 1/p`,
`∫₀^∞ (∫ₓ^∞ f)^p x^(p(ε - 1)) dx ≤ (ε - 1 + 1/p)^(-p) ∫₀^∞ f^p x^(εp) dx`. -/
theorem hardy_tail_rpow_weight_le {p ε : ℝ} (hp : 1 ≤ p) (hε : 1 - p⁻¹ < ε) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    ∫⁻ x in Ioi 0, (∫⁻ t in Ici x, f t) ^ p * ENNReal.ofReal (x ^ (p * (ε - 1))) ≤
      ENNReal.ofReal ((ε - 1 + p⁻¹) ^ (-p)) *
        ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) := by
  have hc : 0 < ε - 1 + p⁻¹ := by linarith
  have h := lintegral_rpow_weight_le_kernelConstant (r := fun x y ↦ y ≤ x)
    (measurableSet_le measurable_snd measurable_fst) (fun c x y hc ↦ mul_le_mul_iff_right₀ hc)
    hp (ε := ε) hf
  rw [kernelConstant_hardy_tail_rpow_weight hε,
    ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hc.le) (zero_le_one.trans hp),
    Real.inv_rpow hc.le, ← Real.rpow_neg hc.le] at h
  refine le_of_eq_of_le (setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_) h
  rw [Ici_def, inter_eq_left.2 (Ici_subset_Ioi.2 hy)]

section Deriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Hardy's inequality for a function vanishing at `0⁺`** (Balinsky–Evans–Lewis,
Corollary 1.2.2, (1.2.4); Hardy–Littlewood–Pólya, Theorem 327): for `p > 1` and `F` absolutely
continuous on every compact subinterval of `(0, ∞)` with `F(x) → 0` as `x → 0⁺`,
`∫₀^∞ (‖F(x)‖ / x)^p dx ≤ (p / (p - 1))^p ∫₀^∞ ‖F'(x)‖^p dx`. -/
theorem hardy_deriv_le {p : ℝ} (hp : 1 < p) {F : ℝ → E}
    (hF : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval F a b)
    (hF0 : Tendsto F (𝓝[>] 0) (𝓝 0)) :
    ∫⁻ x in Ioi 0, (‖F x‖ₑ / ENNReal.ofReal x) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x in Ioi 0, ‖deriv F x‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h := hardy_rpow_weight_le hp.le (ε := 0) (by linarith [inv_lt_one_of_one_lt₀ hp])
    (f := fun t ↦ ‖deriv F t‖ₑ) (aestronglyMeasurable_deriv F _).eNorm
  have hc : (1 - p⁻¹ - 0) ^ (-p) = (p / (p - 1)) ^ p := by
    have h1 : 0 < 1 - p⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hp]
    rw [sub_zero, Real.rpow_neg h1.le, ← Real.inv_rpow h1.le]
    congr 1
    field_simp
  simp only [hc, zero_mul, Real.rpow_zero, ENNReal.ofReal_one, mul_one] at h
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_) h
  rw [ENNReal.div_rpow_of_nonneg _ _ hp0.le, div_eq_mul_inv, ENNReal.ofReal_rpow_of_pos hx,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← Real.rpow_neg hx.le,
    show p * (0 - 1) = -p by ring]
  gcongr
  exact eNorm_le_lintegral_Ioc_deriv_of_tendsto_nhdsGT hx (fun a ha ↦ hF a x ha.1 ha.2.le) hF0

/-- **Hardy's inequality for a function vanishing at `∞`** (Balinsky–Evans–Lewis,
Corollary 1.2.2, (1.2.5); Hardy–Littlewood–Pólya, Theorem 328): for `p ≥ 1` and `G` absolutely
continuous on every compact subinterval of `(0, ∞)` with `G(x) → 0` as `x → ∞`,
`∫₀^∞ ‖G(x)‖^p dx ≤ p^p ∫₀^∞ ‖x G'(x)‖^p dx`. -/
theorem hardy_deriv_tail_le {p : ℝ} (hp : 1 ≤ p) {G : ℝ → E}
    (hG : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval G a b)
    (hG0 : Tendsto G atTop (𝓝 0)) :
    ∫⁻ x in Ioi 0, ‖G x‖ₑ ^ p ≤ ENNReal.ofReal (p ^ p) * ∫⁻ x in Ioi 0, ‖x • deriv G x‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h := hardy_tail_rpow_weight_le hp (ε := 1) (by linarith [inv_pos.2 hp0])
    (f := fun t ↦ ‖deriv G t‖ₑ) (aestronglyMeasurable_deriv G _).eNorm
  simp only [sub_self, mul_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one, one_mul,
    zero_add, Real.rpow_neg (inv_nonneg.2 hp0.le), Real.inv_rpow hp0.le, inv_inv] at h
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_) (h.trans_eq ?_)
  · gcongr
    exact eNorm_le_lintegral_Ici_deriv_of_tendsto_atTop (fun b hb ↦ hG x b hx hb) hG0
  · congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [eNorm_smul, Real.eNorm_of_nonneg hx.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg hx.le hp0.le, mul_comm]

end Deriv

end TauCeti
