/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.DixmierMalliavin.ShortConvolution
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Taper
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Exp.NhdsGTZero

/-!
# Cut-off exponential densities as approximate inverses of `1 - b D`

For `b > 0` the density `b⁻¹ exp (-t / b)` on `[0, ∞)` inverts the operator `1 - b D` acting on
functions of one variable. Multiplying it by the smooth taper `χ = smoothTaper δ (δ / 2)`, which is
`1` up to `δ / 2` and `0` from `δ` on, gives a smooth function on the line, `kernel δ b`, which
vanishes from `δ` on but not on the negative half line. Only its restriction to `[0, δ]` enters
`shortConv δ (kernel δ b)`, and that restriction is the approximate inverse. The price of the cutoff
is the smooth error term `χ' t * exp (-t / b)`, which is supported in `[δ / 2, δ]` and tends to `0`
with all its derivatives as `b → 0⁺`.

These kernels are the factors of the infinite convolution in the parametrix used for the
Dixmier–Malliavin factorization.

## Main results

* `integral_kernel_smul_sub`: the kernel inverts `1 - b D` up to the error term.
* `shortConv_kernel_add_smul_shortConv_kernel_deriv`: convolution with the kernel inverts `1 + b D`
  up to convolution with the error term.
* `contDiff_shortConv_kernel`: convolution with the kernel gains one derivative.
* `norm_shortConv_kernel_le`: convolution with the kernel does not increase supremum bounds.
* `eventually_norm_iteratedDeriv_remainder_le`, `eventually_norm_shortConv_remainder_le`: the error
  term and the convolution with it are small for small `b`.

## References

* J. Dixmier and P. Malliavin, *Factorisations de fonctions et de vecteurs indéfiniment
  différentiables*, Bull. Sci. Math. (2) 102 (1978), 307–330, §2 and Theorem 3.1.
* [English translation, *Factorizations of infinitely differentiable functions and smooth
  vectors*](https://faculty.gvsu.edu/alayontf/notes/dixmier_malliavin.pdf).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace TauCeti.DixmierMalliavin

variable {δ : ℝ}

/-- The cut-off exponential density `b⁻¹ exp (-t / b)`. Restricted to `t ≥ 0` it inverts `1 - b D`
up to the smooth error `remainder δ b`, see `integral_kernel_smul_sub`. -/
noncomputable def kernel (δ b t : ℝ) : ℝ := smoothTaper δ (δ / 2) t * (b⁻¹ * Real.exp (-t / b))

/-- The defining formula of the cut-off exponential density. -/
theorem kernel_apply (δ b t : ℝ) :
    kernel δ b t = smoothTaper δ (δ / 2) t * (b⁻¹ * Real.exp (-t / b)) := (rfl)

/-- The error `χ' t * exp (-t / b)` made by cutting off the exponential density with
`χ = smoothTaper δ (δ / 2)`. -/
noncomputable def remainder (δ b t : ℝ) : ℝ := deriv (smoothTaper δ (δ / 2)) t * Real.exp (-t / b)

/-- The defining formula of the error term. -/
theorem remainder_apply (δ b t : ℝ) :
    remainder δ b t = deriv (smoothTaper δ (δ / 2)) t * Real.exp (-t / b) := (rfl)

/-- The cut-off exponential density is smooth. -/
theorem contDiff_kernel {n : ℕ∞} (b : ℝ) : ContDiff ℝ n (kernel δ b) := by
  rw [funext (kernel_apply δ b)]
  exact (contDiff_smoothTaper δ (δ / 2)).mul
    (contDiff_const.mul (Real.contDiff_exp.comp (by fun_prop)))

/-- The error term is smooth. -/
theorem contDiff_remainder {n : ℕ∞} (b : ℝ) : ContDiff ℝ n (remainder δ b) := by
  rw [funext (remainder_apply δ b)]
  exact (contDiff_deriv_smoothTaper δ (δ / 2)).mul (Real.contDiff_exp.comp (by fun_prop))

/-- The error term vanishes off `(δ / 2, δ)`. -/
theorem remainder_eq_zero_of_notMem_Ioo (hδ : 0 < δ) (b : ℝ) {t : ℝ} (ht : t ∉ Ioo (δ / 2) δ) :
    remainder δ b t = 0 := by
  rw [remainder_apply, deriv_smoothTaper_eq_zero_of_notMem_Ioo (half_pos hδ).le
    (by rwa [sub_half]), zero_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrating `F - b F'` against the cut-off exponential density returns `F 0` up to the integral
of `F` against the error term. -/
theorem integral_kernel_smul_sub [CompleteSpace E] (hδ : 0 < δ) (b : ℝ) {F : ℝ → E}
    (hF : ContDiff ℝ 1 F) (hb : b ≠ 0) :
    ∫ t in (0 : ℝ)..δ, kernel δ b t • (F t - b • deriv F t) =
      F 0 + ∫ t in (0 : ℝ)..δ, remainder δ b t • F t := by
  have hc := hF.continuous
  have hc' : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have hκ : Continuous (kernel δ b) := (contDiff_kernel (n := 0) b).continuous
  have hr : Continuous (remainder δ b) := (contDiff_remainder (n := 0) b).continuous
  have hd (t : ℝ) : HasDerivAt (fun t ↦ (smoothTaper δ (δ / 2) t * Real.exp (-t / b)) • F t)
      (remainder δ b t • F t - kernel δ b t • (F t - b • deriv F t)) t := by
    have h0 := ((contDiff_smoothTaper (n := 1) δ (δ / 2)).differentiable one_ne_zero t).hasDerivAt
    have h1 := (h0.mul (Real.hasDerivAt_exp_neg_div b t)).smul
      (hF.differentiable one_ne_zero t).hasDerivAt
    refine h1.congr_deriv ?_
    simp only [remainder_apply, kernel_apply, smul_sub, smul_smul, add_smul, Pi.mul_apply]
    have : smoothTaper δ (δ / 2) t * (b⁻¹ * Real.exp (-t / b)) * b =
        smoothTaper δ (δ / 2) t * Real.exp (-t / b) := by
      field_simp
    rw [this, mul_neg, neg_smul, div_eq_inv_mul (Real.exp _)]
    abel
  have hi1 : IntervalIntegrable (fun t ↦ remainder δ b t • F t) volume 0 δ :=
    (hr.smul hc).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t ↦ kernel δ b t • (F t - b • deriv F t)) volume 0 δ :=
    (hκ.smul (hc.sub (hc'.const_smul b))).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2, smoothTaper_eq_zero_of_le (half_pos hδ).le le_rfl,
    smoothTaper_eq_one_of_le_sub (half_pos hδ) (by linarith)] at h
  simp only [zero_mul, zero_smul, neg_zero, zero_div, Real.exp_zero, mul_one, one_smul,
    zero_sub] at h
  rw [← sub_eq_iff_eq_add, ← neg_sub, h, neg_neg]

/-- For `b > 0` the cut-off exponential density is nonnegative. -/
theorem kernel_nonneg {b : ℝ} (hb : 0 < b) (t : ℝ) : 0 ≤ kernel δ b t := by
  rw [kernel_apply]
  exact mul_nonneg (smoothTaper_nonneg _ _ _) (by positivity)

/-- For `b > 0` the cut-off exponential density has mass at most `1`. -/
private theorem integral_kernel_le_one (hδ : 0 ≤ δ) {b : ℝ} (hb : 0 < b) :
    ∫ t in (0 : ℝ)..δ, kernel δ b t ≤ 1 := by
  have hexp : Continuous fun t ↦ b⁻¹ * Real.exp (-t / b) := by fun_prop
  calc ∫ t in (0 : ℝ)..δ, kernel δ b t ≤ ∫ t in (0 : ℝ)..δ, b⁻¹ * Real.exp (-t / b) := by
        refine intervalIntegral.integral_mono_on hδ
          ((contDiff_kernel (n := 0) b).continuous.intervalIntegrable _ _)
          (hexp.intervalIntegrable _ _) fun t _ ↦ ?_
        rw [kernel_apply]
        exact mul_le_of_le_one_left (by positivity) (smoothTaper_le_one _ _ _)
    _ = 1 - Real.exp (-δ / b) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t ↦ -Real.exp (-t / b)) (fun t _ ↦ ?_) (hexp.intervalIntegrable _ _)]
        · simp only [neg_zero, zero_div, Real.exp_zero]
          ring
        · exact (Real.hasDerivAt_exp_neg_div b t).neg.congr_deriv
            ((neg_neg _).trans (div_eq_inv_mul _ _))
    _ ≤ 1 := sub_le_self _ (Real.exp_nonneg _)

/-- Convolution with the cut-off exponential density does not increase a supremum bound. -/
theorem norm_shortConv_kernel_le (hδ : 0 ≤ δ) {b : ℝ} (hb : 0 < b) {f : ℝ → E} {B : ℝ}
    (hf : ∀ y, ‖f y‖ ≤ B) (x : ℝ) : ‖shortConv δ (kernel δ b) f x‖ ≤ B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf 0)
  have hκ : Continuous (kernel δ b) := (contDiff_kernel (n := 0) b).continuous
  calc ‖shortConv δ (kernel δ b) f x‖ ≤ ∫ t in (0 : ℝ)..δ, kernel δ b t * B := by
        rw [shortConv_apply]
        refine intervalIntegral.norm_integral_le_of_norm_le hδ (.of_forall fun t _ ↦ ?_)
          ((hκ.mul continuous_const).intervalIntegrable _ _)
        rw [norm_smul, Real.norm_of_nonneg (kernel_nonneg hb t)]
        exact mul_le_mul_of_nonneg_left (hf _) (kernel_nonneg hb t)
    _ = (∫ t in (0 : ℝ)..δ, kernel δ b t) * B := intervalIntegral.integral_mul_const _ _
    _ ≤ B := mul_le_of_le_one_left hB (integral_kernel_le_one hδ hb)

/-- Convolving with the cut-off exponential density `K` inverts `1 + b D` up to the error term `h`:
`K ⋆ φ + b (K ⋆ φ') = φ + h ⋆ φ`. -/
theorem shortConv_kernel_add_smul_shortConv_kernel_deriv [CompleteSpace E] (hδ : 0 < δ) {b : ℝ}
    (hb : b ≠ 0) {φ : ℝ → E}
    (hφ : ContDiff ℝ 1 φ) (x : ℝ) :
    shortConv δ (kernel δ b) φ x + b • shortConv δ (kernel δ b) (deriv φ) x =
      φ x + shortConv δ (remainder δ b) φ x := by
  have h := integral_kernel_smul_sub hδ b (F := fun t ↦ φ (x - t))
    (hφ.comp (contDiff_const.sub contDiff_id)) hb
  have hκ : Continuous (kernel δ b) := (contDiff_kernel (n := 0) b).continuous
  have hc := hφ.continuous
  have : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  simp only [deriv_comp_const_sub, sub_zero] at h
  rw [shortConv_apply, shortConv_apply, shortConv_apply, ← h, ← intervalIntegral.integral_smul,
    ← intervalIntegral.integral_add (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
      (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [smul_sub, smul_neg, smul_neg, sub_neg_eq_add, smul_comm b]

/-- Convolution with the cut-off exponential density gains one derivative. -/
theorem contDiff_shortConv_kernel [CompleteSpace E] (hδ : 0 < δ) {b : ℝ} (hb : b ≠ 0)
    {f : ℝ → E} {n : ℕ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ (n + 1 : ℕ) (shortConv δ (kernel δ b) f) := by
  have hc := hf.continuous
  let Φ : ℝ → E := fun x ↦ ∫ t in (0 : ℝ)..x, f t
  have hd (x : ℝ) : HasDerivAt Φ (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hdΦ : deriv Φ = f := funext fun x ↦ (hd x).deriv
  have hΦ : ContDiff ℝ (n + 1 : ℕ) Φ := by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv, hdΦ]
    exact ⟨fun x ↦ (hd x).differentiableAt, by simp, hf⟩
  have hs : shortConv δ (kernel δ b) f = fun x ↦ b⁻¹ • (Φ x + shortConv δ (remainder δ b) Φ x -
      shortConv δ (kernel δ b) Φ x) := by
    funext x
    have h := shortConv_kernel_add_smul_shortConv_kernel_deriv hδ hb
      (hΦ.of_le (by exact_mod_cast Nat.le_add_left 1 n)) x
    rw [hdΦ] at h
    rw [← h, add_sub_cancel_left, inv_smul_smul₀ hb]
  rw [hs]
  have h1 := contDiff_shortConv (δ := δ) (n := (n + 1 : ℕ))
    (contDiff_remainder (δ := δ) (n := 0) b).continuous (by exact_mod_cast hΦ)
  have h2 := contDiff_shortConv (δ := δ) (n := (n + 1 : ℕ))
    (contDiff_kernel (δ := δ) (n := 0) b).continuous (by exact_mod_cast hΦ)
  exact contDiff_const.smul ((hΦ.add (by exact_mod_cast h1)).sub (by exact_mod_cast h2))

/-- Each derivative of the error term tends to `0` uniformly as `b → 0⁺`. -/
theorem eventually_norm_iteratedDeriv_remainder_le (hδ : 0 < δ) (m : ℕ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ t, ‖iteratedDeriv m (remainder δ b) t‖ ≤ e := by
  have hr (b : ℝ) : remainder δ b = fun t ↦ Real.exp (-t / b) • deriv (smoothTaper δ (δ / 2)) t :=
    funext fun t ↦ by rw [remainder_apply, smul_eq_mul, mul_comm]
  simpa only [pow_zero, mul_one, hr] using
    eventually_norm_iteratedDeriv_exp_neg_div_smul_le (half_pos hδ) 0
      (by exact_mod_cast contDiff_deriv_smoothTaper (n := m) δ (δ / 2))
      (fun t ht ↦ deriv_smoothTaper_eq_zero_of_notMem_Ioo (half_pos hδ).le fun h ↦
        ht (Ioo_subset_Icc_self (by rwa [sub_half] at h))) he

/-- Convolving a bounded function with the error term gives a function tending to `0` uniformly as
`b → 0⁺`. -/
theorem eventually_norm_shortConv_remainder_le (hδ : 0 < δ) {f : ℝ → E} {B : ℝ}
    (hf : ∀ y, ‖f y‖ ≤ B) {e : ℝ} (he : 0 < e) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ x, ‖shortConv δ (remainder δ b) f x‖ ≤ e := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf 0)
  have hA : 0 < e / (B * δ + 1) := by positivity
  filter_upwards [eventually_norm_iteratedDeriv_remainder_le hδ 0 hA] with b hb x
  refine (norm_shortConv_le hδ.le (fun t _ ↦ by simpa using hb t) hf x).trans ?_
  rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith) he.le

end TauCeti.DixmierMalliavin
