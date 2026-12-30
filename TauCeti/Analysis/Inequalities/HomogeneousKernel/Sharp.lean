/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Inequalities.HomogeneousKernel.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Lebesgue.OrdConnected

/-!
# The constant of a kernel homogeneous of degree `-1` is best possible

Let `K : ℝ → ℝ → ℝ≥0∞` be homogeneous of degree `-1` on `(0, ∞)²`, and let
`k = kernelConstant K p = ∫₀^∞ K(x, 1) x^(-1/p) dx`. For `p ≥ 1` and `K` measurable,
`∫₀^∞ (∫₀^∞ K(x, y) f(x) dx)^p dy ≤ k^p ∫₀^∞ f^p`
(`TauCeti.lintegral_rpow_lintegral_kernel_le`). This file shows that `k^p` cannot be lowered.

## Main results

* `TauCeti.lintegral_rpow_lintegral_kernel_sharp`: for `p > 0` and every `c < k^p` there is a
  measurable `f` with `∫₀^∞ f^p < ∞` and
  `c ∫₀^∞ f^p < ∫₀^∞ (∫₀^∞ K(x, y) f(x) dx)^p dy`. The constant `k` may be infinite, and `K` need
  not be measurable.

## Method

The test functions are `x^(a - 1/p)` on `(0, R)` and `0` beyond, with `a > 0` small and `R` large.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 319, p. 229 (the inequality).
* A. A. Balinsky, W. D. Evans and R. T. Lewis, *The Analysis and Geometry of Hardy's Inequality*,
  Universitext, Springer, 2015, Theorem 1.2.1, proof p. 4 (truncated powers as test functions, for
  the Hardy kernel).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

variable {K : ℝ → ℝ → ℝ≥0∞}

/-- By homogeneity, `∫ K(x, y) x^s dx` over `[y u, y v]` is `y^s ∫ K(t, 1) t^s dt` over `[u, v]`,
for `u, y > 0`. -/
private theorem setLIntegral_kernel_mul_rpow
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {u : ℝ} (hu : 0 < u) (v s : ℝ) {y : ℝ} (hy : 0 < y) :
    ∫⁻ x in {x | y⁻¹ * x ∈ Icc u v}, K x y * ENNReal.ofReal (x ^ s) =
      ENNReal.ofReal (y ^ s) * ∫⁻ t in Icc u v, K t 1 * ENNReal.ofReal (t ^ s) := by
  have hy0 : ENNReal.ofReal y ≠ 0 := (ENNReal.ofReal_pos.2 hy).ne'
  have hscale := setLIntegral_comp_mul_left_mul_rpow (fun x ↦ K x y) hy
    (S := {x | y⁻¹ * x ∈ Icc u v}) (T := Icc u v) (fun t ↦ by simp [inv_mul_cancel_left₀ hy.ne']) s
  have hleft : ∫⁻ t in Icc u v, K (y * t) y * ENNReal.ofReal (t ^ s) =
      (ENNReal.ofReal y)⁻¹ * ∫⁻ t in Icc u v, K t 1 * ENNReal.ofReal (t ^ s) := by
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hy0)]
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    simpa only [mul_one, mul_assoc] using
      congrArg (· * ENNReal.ofReal (t ^ s)) (hK y t 1 hy (hu.trans_le ht.1) one_pos)
  have hpow : ENNReal.ofReal (y ^ (s + 1)) * ENNReal.ofReal (y ^ (-(s + 1))) = 1 := by
    rw [← ENNReal.ofReal_rpow_add hy, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  have hpow' : ENNReal.ofReal (y ^ (s + 1)) * (ENNReal.ofReal y)⁻¹ = ENNReal.ofReal (y ^ s) := by
    rw [← ENNReal.ofReal_rpow_sub_one hy, add_sub_cancel_right]
  rw [← one_mul (∫⁻ x in _, _), ← hpow, mul_assoc, ← hscale, hleft, ← mul_assoc, hpow']

/-- The test function `x^(a - 1/p)` on `(0, R)`, for the sharpness of the kernel inequality. -/
private noncomputable def kernelTest (p a R : ℝ) : ℝ → ℝ≥0∞ :=
  (Ioo 0 R).indicator fun x ↦ ENNReal.ofReal (x ^ (a - p⁻¹))

private theorem measurable_kernelTest (p a R : ℝ) : Measurable (kernelTest p a R) :=
  (measurable_id.pow_const _).ennreal_ofReal.indicator measurableSet_Ioo

/-- The `p`-th power of the test function is `x^(a p - 1)` on `(0, R)`, with integral
`R^(a p) / (a p)`. -/
private theorem lintegral_kernelTest_rpow {p a R : ℝ} (hp : 0 < p) (ha : 0 < a) (hR : 0 ≤ R) :
    ∫⁻ x in Ioi 0, kernelTest p a R x ^ p =
      ENNReal.ofReal (R ^ (a * p)) * (ENNReal.ofReal (a * p))⁻¹ := by
  have hap : 0 < a * p := mul_pos ha hp
  have hpow : (fun x ↦ kernelTest p a R x ^ p) =
      (Ioo 0 R).indicator fun x ↦ ENNReal.ofReal (x ^ (a * p - 1)) := by
    ext x
    by_cases hx : x ∈ Ioo 0 R
    · rw [kernelTest, indicator_of_mem hx, indicator_of_mem hx,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx.1.le _) hp.le,
        ← Real.rpow_mul hx.1.le, sub_mul, inv_mul_cancel₀ hp.ne']
    · rw [kernelTest, indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hp]
  rw [hpow, setLIntegral_indicator measurableSet_Ioo, inter_eq_left.2 Ioo_subset_Ioi_self,
    lintegral_ofReal_rpow_Ioo (by linarith) hR, sub_add_cancel, ENNReal.ofReal_div_of_pos hap,
    div_eq_mul_inv]

/-- The operator applied to the test function on `(0, R)` is at least
`R^(-a) ∫ K(t, 1) t^(-1/p) dt`, the integral being over `[1/R, R]`, times the test function on
`(0, 1)`. -/
private theorem le_lintegral_kernel_mul_kernelTest
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    (p : ℝ) {a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (y : ℝ) :
    ENNReal.ofReal (R ^ (-a)) * (∫⁻ t in Icc R⁻¹ R, K t 1 * ENNReal.ofReal (t ^ (-p⁻¹))) *
        kernelTest p a 1 y ≤
      ∫⁻ x in Ioi 0, K x y * kernelTest p a R x := by
  by_cases hy : y ∉ Ioo 0 1
  · rw [kernelTest, indicator_of_notMem hy, mul_zero]
    exact zero_le
  rw [not_not] at hy
  have hpos : Icc R⁻¹ R ⊆ Ioi 0 := fun t ht ↦ (inv_pos.2 hR).trans_le ht.1
  calc _ ≤ ENNReal.ofReal (y ^ (a - p⁻¹)) *
        ∫⁻ t in Icc R⁻¹ R, K t 1 * ENNReal.ofReal (t ^ (a - p⁻¹)) := by
        rw [kernelTest, indicator_of_mem hy, mul_comm,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul_right (setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_) _
        rw [mul_left_comm]
        refine mul_le_mul_right ?_ _
        rw [sub_eq_add_neg, ENNReal.ofReal_rpow_add (hpos ht)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        rw [Real.rpow_neg_eq_inv_rpow]
        exact Real.rpow_le_rpow (inv_nonneg.2 hR.le) ht.1 ha
    _ = ∫⁻ x in {x | y⁻¹ * x ∈ Icc R⁻¹ R}, K x y * ENNReal.ofReal (x ^ (a - p⁻¹)) :=
        (setLIntegral_kernel_mul_rpow hK (inv_pos.2 hR) R _ hy.1).symm
    _ ≤ ∫⁻ x in Ioo 0 R, K x y * ENNReal.ofReal (x ^ (a - p⁻¹)) := by
        refine lintegral_mono_set fun x hx ↦ ?_
        have hx0 : 0 < x := (mul_pos_iff_of_pos_left (inv_pos.2 hy.1)).1 (hpos hx)
        exact ⟨hx0, (lt_mul_of_one_lt_left hx0 ((one_lt_inv₀ hy.1).2 hy.2)).trans_le hx.2⟩
    _ = _ := by
        simp_rw [kernelTest, ← indicator_mul_right (Ioo 0 R) (fun x ↦ K x y)]
        rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_left.2 Ioo_subset_Ioi_self]

/-- **The constant of a kernel homogeneous of degree `-1` is best possible**: for `p > 0`, a
kernel `K` with `K(c x, c y) = c⁻¹ K(x, y)` for `c, x, y > 0`, and every
`c < (kernelConstant K p)^p`, there is a measurable `f` with `∫₀^∞ f^p < ∞` and
`c ∫₀^∞ f^p < ∫₀^∞ (∫₀^∞ K(x, y) f(x) dx)^p dy`. In particular, when `kernelConstant K p = ∞` no
finite constant is possible. For `p ≥ 1` and measurable `K`, the inequality with the constant
`(kernelConstant K p)^p` is `TauCeti.lintegral_rpow_lintegral_kernel_le`. -/
theorem lintegral_rpow_lintegral_kernel_sharp
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p : ℝ} (hp : 0 < p) {c : ℝ≥0∞} (hc : c < kernelConstant K p ^ p) :
    ∃ f : ℝ → ℝ≥0∞, Measurable f ∧ ∫⁻ x in Ioi 0, f x ^ p ≠ ⊤ ∧
      c * ∫⁻ x in Ioi 0, f x ^ p < ∫⁻ y in Ioi 0, (∫⁻ x in Ioi 0, K x y * f x) ^ p := by
  -- Restrict the integral defining the constant to `[1/R, R]`.
  obtain ⟨R, hR, hcJ⟩ : ∃ R : ℝ, 0 < R ∧
      c < (∫⁻ t in Icc R⁻¹ R, K t 1 * ENNReal.ofReal (t ^ (-p⁻¹))) ^ p := by
    rw [← ENNReal.rpow_inv_lt_iff hp, kernelConstant_def] at hc
    by_contra! h
    refine hc.not_ge (ordConnected_Ioi.setLIntegral_le fun s (hs : 0 < s) t (ht : 0 < t) _ ↦ ?_)
    have hsub : Icc s t ⊆ Icc (max s⁻¹ t)⁻¹ (max s⁻¹ t) :=
      Icc_subset_Icc (inv_le_of_inv_le₀ hs (le_max_left _ _)) (le_max_right _ _)
    exact (lintegral_mono_set hsub).trans
      ((ENNReal.le_rpow_inv_iff hp).2 (h _ (lt_max_of_lt_right ht)))
  set J := ∫⁻ t in Icc R⁻¹ R, K t 1 * ENNReal.ofReal (t ^ (-p⁻¹))
  -- Take `a` so small that the factors `R^(a p)` do not matter.
  obtain ⟨a, haJ, ha⟩ : ∃ a : ℝ, c * ENNReal.ofReal (R ^ (a * p + a * p)) < J ^ p ∧ 0 < a := by
    have hcont : ContinuousAt (fun a : ℝ ↦ c * ENNReal.ofReal (R ^ (a * p + a * p))) 0 := by
      refine ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal ?_) (.inr hcJ.ne_top)
      exact ContinuousAt.rpow continuousAt_const (by fun_prop) (.inl hR.ne')
    have h0 : c * ENNReal.ofReal (R ^ ((0 : ℝ) * p + 0 * p)) < J ^ p := by simpa using hcJ
    exact (((hcont.eventually (eventually_lt_nhds h0)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hap : 0 < a * p := mul_pos ha hp
  have hD0 : (ENNReal.ofReal (a * p))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  have hDt : (ENNReal.ofReal (a * p))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hap).ne'
  have hnorm := lintegral_kernelTest_rpow (R := R) hp ha hR.le
  have hlt : c * ENNReal.ofReal (R ^ (a * p)) < (ENNReal.ofReal (R ^ (-a)) * J) ^ p := by
    have hRp : 0 < R ^ (-(a * p)) := Real.rpow_pos_of_pos hR _
    have h := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hRp).ne' ENNReal.ofReal_ne_top haJ
    rw [mul_left_comm, ← ENNReal.ofReal_rpow_add hR, neg_add_cancel_left] at h
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_nonneg
      (Real.rpow_nonneg hR.le _) hp.le, ← Real.rpow_mul hR.le, neg_mul]
  refine ⟨kernelTest p a R, measurable_kernelTest p a R,
    hnorm ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDt, ?_⟩
  calc c * ∫⁻ x in Ioi 0, kernelTest p a R x ^ p
      = c * ENNReal.ofReal (R ^ (a * p)) * (ENNReal.ofReal (a * p))⁻¹ := by rw [hnorm, mul_assoc]
    _ < (ENNReal.ofReal (R ^ (-a)) * J) ^ p * (ENNReal.ofReal (a * p))⁻¹ :=
        ENNReal.mul_lt_mul_left hD0 hDt hlt
    _ = ∫⁻ y in Ioi 0, (ENNReal.ofReal (R ^ (-a)) * J * kernelTest p a 1 y) ^ p := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
        rw [lintegral_const_mul _ ((measurable_kernelTest p a 1).pow_const p),
          lintegral_kernelTest_rpow hp ha zero_le_one, Real.one_rpow, ENNReal.ofReal_one, one_mul]
    _ ≤ _ := lintegral_mono fun y ↦
        ENNReal.rpow_le_rpow (le_lintegral_kernel_mul_kernelTest hK p ha.le hR y) hp.le

end TauCeti
