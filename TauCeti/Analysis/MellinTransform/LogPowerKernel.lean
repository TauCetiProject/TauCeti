/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MellinInversion
import TauCeti.Analysis.Complex.VerticalStrip.Line.Integral
import TauCeti.Analysis.CompletelyMonotone.Power
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.MellinTransform.PowerLog

/-!
# The positive inverse Mellin kernels `x^{-a} (log (1/x))^{m-1} / (m-1)!`

For `a : ℝ` and `m : ℕ`, the kernel `I_{a,m}` is

`I_{a,m}(x) = x^{-a} (log (1/x))^{m-1} / (m-1)!` for `0 < x ≤ 1`, and `I_{a,m}(x) = 0` otherwise.

For `Re s > a` its Mellin transform converges absolutely and equals `(s - a)^{-m}` (`m ≥ 1`); for
`m ≥ 2` this transform is integrable on every vertical line `Re s = σ > a`, and Mellin inversion
recovers the kernel: `I_{a,m}(x) = (2π)⁻¹ ∫ x^{-s} (s - a)^{-m} dt` on that line, for every
`x > 0`. So on `(0, ∞)`, `I_{a,m}` is the inverse Mellin transform of `(s - a)^{-m}`.

The kernel is nonnegative; for `a ≥ 0` it is nonincreasing on `(0, ∞)`, and for `a ≥ 0` and
`m ≥ 2` it is moreover convex there. These are the inputs of Oesterlé's positive Mellin
comparison: for positive measures `μⱼ` with Mellin transforms `μ̂ⱼ`, Fubini writes the inverse
Mellin transform of `(s - a)^{-m} ∏ⱼ μ̂ⱼ(s)` at `x` as the integral of `I_{a,m}(x ∏ⱼ tⱼ)` against
`∏ⱼ dμⱼ(tⱼ)`, and a nonnegative, nonincreasing, convex kernel vanishing beyond `1` is a positive
combination of the hinges `t ↦ (u - t)₊`. That comparison is the positivity behind Goldfeld's
effective lower bound for class numbers of imaginary quadratic fields, in Oesterlé's form; it is
not proved in this file.

Convexity is proved by writing the kernel on `(0, ∞)` as `x^{-a} (max (-log x) 0)^{m-1} / (m-1)!`,
a product of two nonnegative, convex, nonincreasing functions when `a ≥ 0` and `m ≥ 2`.

## Main definitions

* `TauCeti.logPowerKernel a m`: the kernel `I_{a,m}`; `TauCeti.logPowerKernel_eq_indicator`
  restates it as an indicator and `TauCeti.measurable_logPowerKernel` gives its measurability.

## Main results

* `TauCeti.logPowerKernel_of_mem_Ioc`, `TauCeti.logPowerKernel_of_notMem_Ioc`,
  `TauCeti.logPowerKernel_one`: the defining formula, the vanishing off `(0, 1]`, and the vanishing
  at `1` for `m ≥ 2`.
* `TauCeti.support_logPowerKernel`: for `m ≥ 2` the support is `(0, 1)`.
* `TauCeti.logPowerKernel_nonneg`, `TauCeti.logPowerKernel_pos`: positivity.
* `TauCeti.antitoneOn_logPowerKernel`, `TauCeti.convexOn_logPowerKernel`: monotonicity and
  convexity on `(0, ∞)` for `a ≥ 0`.
* `TauCeti.hasMellin_logPowerKernel`: the Mellin transform is `(s - a)^{-m}` for `Re s > a`.
* `Complex.verticalIntegrable_inv_sub_pow`: `(s - c)^{-m}` is integrable on the vertical line
  `Re s = σ` for `m ≥ 2` and `σ ≠ Re c`.
* `TauCeti.mellinInv_inv_sub_pow`: Mellin inversion, `I_{a,m}` is the inverse Mellin transform of
  `(s - a)^{-m}` on every line `Re s = σ > a`, at every `x > 0`, for `m ≥ 2`.

## References

* J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki,
  exposé 631 (1984), Astérisque 121–122 (1985), 309–323, §3.3, Lemmas 1 and 2, pp. 315–316.
-/

public section

noncomputable section

open Complex Set MeasureTheory

namespace Complex

/-- For `m ≥ 2` and `σ ≠ Re c`, the function `s ↦ (s - c)^{-m}` is integrable on the vertical
line `Re s = σ`. -/
theorem verticalIntegrable_inv_sub_pow {c : ℂ} {m : ℕ} (hm : 2 ≤ m) {σ : ℝ} (hσ : σ ≠ c.re) :
    VerticalIntegrable (fun s : ℂ ↦ ((s - c) ^ m)⁻¹) σ := by
  have hσ' : σ - c.re ≠ 0 := sub_ne_zero.mpr hσ
  have hshift (y : ℝ) : (σ : ℂ) + y * I - c = ((σ - c.re : ℝ) : ℂ) + ((y - c.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hne (y : ℝ) : (σ : ℂ) + y * I - c ≠ 0 := fun h ↦ hσ' (by simpa using congrArg re h)
  have hint := (integrable_norm_add_mul_I_rpow_neg (a := (m : ℝ)) (by exact_mod_cast hm)
    hσ').comp_sub_right c.im
  refine hint.mono' ?_ (.of_forall fun y ↦ ?_)
  · exact ((by fun_prop : Continuous fun y : ℝ ↦ ((σ : ℂ) + y * I - c) ^ m).inv₀
      fun y ↦ pow_ne_zero _ (hne y)).aestronglyMeasurable
  · dsimp only
    rw [hshift, norm_inv, norm_pow, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]

end Complex

namespace TauCeti

/-- The kernel `I_{a,m}(x) = x^{-a} (log (1/x))^{m-1} / (m-1)!` for `0 < x ≤ 1`, extended by `0`.
The formula is intended for `m ≥ 1`: since `m - 1` is natural-number subtraction, `m = 0` gives
the same function as `m = 1`. For `m ≥ 1` its Mellin transform is `(s - a)^{-m}` on `Re s > a`
(`TauCeti.hasMellin_logPowerKernel`). -/
def logPowerKernel (a : ℝ) (m : ℕ) : ℝ → ℝ :=
  (Ioc 0 1).indicator fun x ↦ x ^ (-a) * (-Real.log x) ^ (m - 1) / (m - 1).factorial

variable {a : ℝ} {m : ℕ} {x : ℝ}

/-- The kernel is the indicator of `(0, 1]` applied to `x ↦ x^{-a} (-log x)^{m-1} / (m-1)!`. -/
theorem logPowerKernel_eq_indicator :
    logPowerKernel a m =
      (Ioc 0 1).indicator fun x ↦ x ^ (-a) * (-Real.log x) ^ (m - 1) / (m - 1).factorial := by
  rfl

/-- The kernel is measurable. -/
@[fun_prop]
theorem measurable_logPowerKernel : Measurable (logPowerKernel a m) := by
  rw [logPowerKernel_eq_indicator]
  exact Measurable.indicator (by fun_prop) measurableSet_Ioc

/-- On `(0, 1]` the kernel is `x^{-a} (-log x)^{m-1} / (m-1)!`. -/
theorem logPowerKernel_of_mem_Ioc (hx : x ∈ Ioc 0 1) :
    logPowerKernel a m x = x ^ (-a) * (-Real.log x) ^ (m - 1) / (m - 1).factorial :=
  indicator_of_mem hx _

/-- Off `(0, 1]` the kernel vanishes. -/
theorem logPowerKernel_of_notMem_Ioc (hx : x ∉ Ioc 0 1) : logPowerKernel a m x = 0 :=
  indicator_of_notMem hx _

/-- The kernel vanishes on `(-∞, 0]`. -/
@[simp]
theorem logPowerKernel_of_nonpos (hx : x ≤ 0) : logPowerKernel a m x = 0 :=
  logPowerKernel_of_notMem_Ioc fun h ↦ hx.not_gt h.1

/-- The kernel vanishes on `(1, ∞)`. -/
@[simp]
theorem logPowerKernel_of_one_lt (hx : 1 < x) : logPowerKernel a m x = 0 :=
  logPowerKernel_of_notMem_Ioc fun h ↦ hx.not_ge h.2

/-- For `m ≥ 2` the kernel vanishes at `1`. -/
@[simp]
theorem logPowerKernel_one (hm : 2 ≤ m) : logPowerKernel a m 1 = 0 := by
  rw [logPowerKernel_of_mem_Ioc (right_mem_Ioc.mpr one_pos), Real.log_one, neg_zero,
    zero_pow (by omega), mul_zero, zero_div]

/-- The kernel is nonnegative. -/
theorem logPowerKernel_nonneg (a : ℝ) (m : ℕ) (x : ℝ) : 0 ≤ logPowerKernel a m x := by
  by_cases hx : x ∈ Ioc 0 1
  · rw [logPowerKernel_of_mem_Ioc hx]
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _)
      (pow_nonneg (neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2)) _)) (Nat.cast_nonneg _)
  · rw [logPowerKernel_of_notMem_Ioc hx]

/-- The kernel is positive on `(0, 1)`. -/
theorem logPowerKernel_pos (hx : x ∈ Ioo 0 1) : 0 < logPowerKernel a m x := by
  rw [logPowerKernel_of_mem_Ioc (Ioo_subset_Ioc_self hx)]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hx.1 _)
    (pow_pos (neg_pos.mpr (Real.log_neg hx.1 hx.2)) _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- For `m ≥ 2` the support of the kernel is `(0, 1)`. -/
theorem support_logPowerKernel (hm : 2 ≤ m) :
    Function.support (logPowerKernel a m) = Ioo 0 1 := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ (logPowerKernel_pos hx).ne'⟩
  by_contra h
  rcases (not_and_or.mp h) with h | h
  · exact hx (logPowerKernel_of_nonpos (not_lt.mp h))
  · rcases (not_lt.mp h).eq_or_lt with rfl | h
    · exact hx (logPowerKernel_one hm)
    · exact hx (logPowerKernel_of_one_lt h)

/-- For `a ≥ 0` the kernel is nonincreasing on `(0, ∞)`. -/
theorem antitoneOn_logPowerKernel (ha : 0 ≤ a) : AntitoneOn (logPowerKernel a m) (Ioi 0) := by
  intro x hx y hy hxy
  by_cases hy1 : y ≤ 1
  · have hx' : x ∈ Ioc 0 1 := ⟨hx, hxy.trans hy1⟩
    rw [logPowerKernel_of_mem_Ioc hx', logPowerKernel_of_mem_Ioc ⟨hy, hy1⟩]
    have hlx : -Real.log y ≤ -Real.log x := neg_le_neg (Real.log_le_log hx hxy)
    have hly : 0 ≤ -Real.log y := neg_nonneg.mpr (Real.log_nonpos (le_of_lt hy) hy1)
    have hp : y ^ (-a) ≤ x ^ (-a) := Real.rpow_le_rpow_of_nonpos hx hxy (neg_nonpos.mpr ha)
    gcongr
    exact Real.rpow_nonneg (le_of_lt hx) _
  · rw [logPowerKernel_of_one_lt (not_le.mp hy1)]
    exact logPowerKernel_nonneg a m x

/-- On `(0, ∞)` and for `m ≥ 2`, the kernel is `x^{-a} (max (-log x) 0)^{m-1} / (m-1)!`, an
expression with no case split at `x = 1`. -/
private theorem eqOn_rpow_mul_max_neg_log_pow (hm : 2 ≤ m) :
    EqOn (logPowerKernel a m)
      (fun x ↦ x ^ (-a) * max (-Real.log x) 0 ^ (m - 1) / (m - 1).factorial) (Ioi 0) := by
  intro x (hx : 0 < x)
  by_cases hx1 : x ≤ 1
  · dsimp only
    rw [logPowerKernel_of_mem_Ioc ⟨hx, hx1⟩,
      max_eq_left (neg_nonneg.mpr (Real.log_nonpos hx.le hx1))]
  · dsimp only
    rw [logPowerKernel_of_one_lt (not_le.mp hx1),
      max_eq_right (neg_nonpos.mpr (Real.log_nonneg (not_le.mp hx1).le)), zero_pow (by omega),
      mul_zero, zero_div]

/-- For `a ≥ 0` and `m ≥ 2` the kernel is convex on `(0, ∞)`. -/
theorem convexOn_logPowerKernel (ha : 0 ≤ a) (hm : 2 ≤ m) :
    ConvexOn ℝ (Ioi 0) (logPowerKernel a m) := by
  -- the kernel is `((m-1)!)⁻¹ • (f * g)` with `f x = x^{-a}`, `g x = (max (-log x) 0)^{m-1}`,
  -- both nonnegative, convex and nonincreasing on `(0, ∞)`
  have hf : ConvexOn ℝ (Ioi 0) fun x : ℝ ↦ x ^ (-a) :=
    (isCompletelyMonotoneOnIoi_rpow_neg ha).convexOn
  have hg : ConvexOn ℝ (Ioi 0) fun x : ℝ ↦ max (-Real.log x) 0 ^ (m - 1) :=
    ((strictConcaveOn_log_Ioi.concaveOn.neg.sup (convexOn_const 0 (convex_Ioi 0))).pow
      (fun _ _ ↦ le_max_right _ _) (m - 1))
  have hfg : MonovaryOn (fun x : ℝ ↦ x ^ (-a)) (fun x : ℝ ↦ max (-Real.log x) 0 ^ (m - 1))
      (Ioi 0) := by
    refine AntitoneOn.monovaryOn (fun x hx y _ hxy ↦ ?_) (fun x hx y _ hxy ↦ ?_)
    · exact Real.rpow_le_rpow_of_nonpos hx hxy (neg_nonpos.mpr ha)
    · exact pow_le_pow_left₀ (le_max_right _ _)
        (max_le_max_right _ (neg_le_neg (Real.log_le_log hx hxy))) _
  refine ((hf.mul hg (fun x hx ↦ (Real.rpow_pos_of_pos hx _).le)
    (fun _ _ ↦ pow_nonneg (le_max_right _ _) _) hfg).smul
      (inv_nonneg.mpr (Nat.cast_nonneg (m - 1).factorial))).congr fun x hx ↦ ?_
  rw [eqOn_rpow_mul_max_neg_log_pow hm hx]
  simp only [Pi.mul_apply, smul_eq_mul]
  ring

/-- For `m ≥ 2` the kernel is continuous on `(0, ∞)`. -/
theorem continuousOn_logPowerKernel (hm : 2 ≤ m) : ContinuousOn (logPowerKernel a m) (Ioi 0) := by
  refine ContinuousOn.congr ?_ (eqOn_rpow_mul_max_neg_log_pow hm)
  refine ContinuousOn.div_const (ContinuousOn.mul ?_ ?_) _
  · exact fun x (hx : 0 < x) ↦
      (Real.continuousAt_rpow_const x (-a) (Or.inl hx.ne')).continuousWithinAt
  · have hlog : ContinuousOn Real.log (Ioi 0) :=
      Real.continuousOn_log.mono fun x (hx : x ∈ Ioi 0) ↦ by simpa using (mem_Ioi.mp hx).ne'
    exact (hlog.neg.sup continuousOn_const).pow _

/-- On `(0, 1]`, the Mellin integrand `t^{s-1} I_{a,m}(t)` is `(-1)^{m-1} / (m-1)!` times
`t^{s-a-1} (log t)^{m-1}`. -/
private theorem cpow_smul_logPowerKernel (s : ℂ) {t : ℝ} (ht : t ∈ Ioc 0 1) :
    (t : ℂ) ^ (s - 1) • ((t ^ (-a) * (-Real.log t) ^ (m - 1) / (m - 1).factorial : ℝ) : ℂ) =
      (-1) ^ (m - 1) / ((m - 1).factorial : ℂ) *
        ((t : ℂ) ^ (s - a - 1) * (Real.log t : ℂ) ^ (m - 1)) := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
  rw [smul_eq_mul]
  push_cast
  rw [ofReal_cpow ht.1.le, ofReal_neg, show s - a - 1 = (s - 1) + (-(a : ℂ)) by ring,
    cpow_add _ _ ht0, neg_pow (Real.log t : ℂ)]
  ring

/-- For `m ≥ 1` and `Re s > a`, the Mellin transform of the kernel converges absolutely and equals
`(s - a)^{-m}`. -/
theorem hasMellin_logPowerKernel (hm : m ≠ 0) {s : ℂ} (hs : a < s.re) :
    HasMellin (fun x ↦ (logPowerKernel a m x : ℂ)) s ((s - a) ^ m)⁻¹ := by
  have hp : -1 < (s - a - 1).re := by
    rw [sub_re, sub_re, ofReal_re, one_re]
    linarith
  have hind : (fun x ↦ (logPowerKernel a m x : ℂ)) = (Ioc 0 1).indicator fun x ↦
      ((x ^ (-a) * (-Real.log x) ^ (m - 1) / (m - 1).factorial : ℝ) : ℂ) := by
    rw [logPowerKernel_eq_indicator]
    exact (indicator_comp_of_zero (g := ofReal) ofReal_zero).symm
  have hint := (Complex.integrableOn_cpow_mul_log_pow_Ioc_zero_one hp (m - 1)).const_mul
    ((-1) ^ (m - 1) / ((m - 1).factorial : ℂ))
  rw [hind]
  refine ⟨?_, ?_⟩
  · rw [mellinConvergent_indicator_iff_of_subset_Ioi measurableSet_Ioc Ioc_subset_Ioi_self]
    exact IntegrableOn.congr_fun hint (fun t ht ↦ (cpow_smul_logPowerKernel s ht).symm)
      measurableSet_Ioc
  rw [mellin_indicator_of_subset_Ioi _ measurableSet_Ioc Ioc_subset_Ioi_self,
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ cpow_smul_logPowerKernel s ht,
    integral_const_mul, Complex.integral_cpow_mul_log_pow_Ioc_zero_one hp,
    show s - a - 1 + 1 = s - a by ring, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm)]
  have hf : ((m - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsign : ((-1 : ℂ) ^ (m - 1)) * (-1) ^ (m - 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc _ = ((-1 : ℂ) ^ (m - 1) * (-1) ^ (m - 1)) * (((m - 1).factorial : ℂ) /
        ((m - 1).factorial : ℂ)) * ((s - a) ^ m)⁻¹ := by ring
    _ = ((s - a) ^ m)⁻¹ := by rw [hsign, div_self hf, one_mul, one_mul]

/-- Mellin inversion for the kernel: for `m ≥ 2`, `σ > a` and `x > 0`, the inverse Mellin
transform of `(s - a)^{-m}` on the line `Re s = σ` is `I_{a,m}(x)`. -/
theorem mellinInv_inv_sub_pow (hm : 2 ≤ m) {σ : ℝ} (hσ : a < σ) (hx : 0 < x) :
    mellinInv σ (fun s : ℂ ↦ ((s - a) ^ m)⁻¹) x = logPowerKernel a m x := by
  have hM (s : ℂ) (hs : s.re = σ) :
      mellin (fun x ↦ (logPowerKernel a m x : ℂ)) s = ((s - a) ^ m)⁻¹ :=
    (hasMellin_logPowerKernel (by omega) (hs ▸ hσ)).2
  have hV : VerticalIntegrable (mellin fun x ↦ (logPowerKernel a m x : ℂ)) σ := by
    refine (Complex.verticalIntegrable_inv_sub_pow (c := a) hm (by simpa using hσ.ne')).congr ?_
    exact .of_forall fun y ↦ (hM _ (by simp)).symm
  have h := mellinInv_mellin_eq σ (fun x ↦ (logPowerKernel a m x : ℂ)) hx
    (hasMellin_logPowerKernel (by omega) (by simpa using hσ)).1 hV
    (continuous_ofReal.continuousAt.comp
      ((continuousOn_logPowerKernel hm).continuousAt (Ioi_mem_nhds hx)))
  -- `mellinInv` is unfolded on purpose, so that `hM` can rewrite the transform on the line
  rw [← h]
  simp (disch := simp) only [mellinInv, hM]

end TauCeti
