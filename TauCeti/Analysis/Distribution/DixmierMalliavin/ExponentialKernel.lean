/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.DixmierMalliavin.ShortConvolution
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cut-off exponential densities as approximate inverses of `1 - b D`

For `b > 0` the density `b⁻¹ exp (-t / b)` on `[0, ∞)` inverts the operator `1 - b D` acting on
functions of one variable. Multiplying it by a smooth cutoff `χ` that vanishes on `[δ, ∞)` gives a
smooth function on the line, `kernel δ b`, which vanishes from `δ` on but not on the negative half
line. Only its restriction to `[0, δ]` enters `shortConv δ (kernel δ b)`, and that restriction is
the approximate inverse. The price of the cutoff is the smooth error term `χ' t * exp (-t / b)`,
which is supported in `[δ / 2, δ]` and tends to `0` with all its derivatives as `b → 0⁺`.

These kernels are the factors of the infinite convolution in the parametrix used for the
Dixmier–Malliavin factorization.

## Main results

* `iteratedDeriv_cutoff_eq_zero_of_notMem_Ioo`: the derivatives of positive order of the cutoff
  vanish off `(δ / 2, δ)`.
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

/-- A smooth cutoff on the half line, equal to `1` on `(-∞, δ / 2]` and to `0` on `[δ, ∞)`. -/
noncomputable def cutoff (δ t : ℝ) : ℝ := neckCutoff (-(2 / δ)) (t - δ / 2)

/-- The cutoff is the left neck cutoff shifted by `δ / 2`. -/
theorem cutoff_apply (δ t : ℝ) : cutoff δ t = neckCutoff (-(2 / δ)) (t - δ / 2) := (rfl)

/-- The cutoff is smooth. -/
theorem contDiff_cutoff {n : ℕ∞} : ContDiff ℝ n (cutoff δ) := by
  rw [funext (cutoff_apply δ)]
  exact (contDiff_neckCutoff _).comp (contDiff_id.sub contDiff_const)

/-- The cutoff is nonnegative. -/
theorem cutoff_nonneg (δ t : ℝ) : 0 ≤ cutoff δ t := by
  rw [cutoff_apply]
  exact neckCutoff_nonneg _ _

/-- The cutoff is at most `1`. -/
theorem cutoff_le_one (δ t : ℝ) : cutoff δ t ≤ 1 := by
  rw [cutoff_apply]
  exact neckCutoff_le_one _ _

/-- The cutoff is `1` up to `δ / 2`. -/
theorem cutoff_eq_one_of_le (hδ : 0 ≤ δ) {t : ℝ} (ht : t ≤ δ / 2) : cutoff δ t = 1 := by
  rw [cutoff_apply]
  exact neckCutoff_neg_two_div_eq_one hδ (sub_nonpos.2 ht)

/-- The cutoff is `0` from `δ` on. -/
theorem cutoff_eq_zero_of_ge (hδ : 0 < δ) {t : ℝ} (ht : δ ≤ t) : cutoff δ t = 0 := by
  rw [cutoff_apply]
  exact neckCutoff_neg_two_div_eq_zero hδ (by linarith)

/-- Every derivative of positive order of the cutoff vanishes off `(δ / 2, δ)`, in particular at
`δ / 2` and `δ`. -/
theorem iteratedDeriv_cutoff_eq_zero_of_notMem_Ioo (hδ : 0 < δ) {n : ℕ} (hn : n ≠ 0) {t : ℝ}
    (ht : t ∉ Ioo (δ / 2) δ) : iteratedDeriv n (cutoff δ) t = 0 := by
  have hcut : cutoff δ = fun t ↦ Real.smoothTransition (2 - 2 / δ * t) := funext fun t ↦ by
    rw [cutoff_apply, neckCutoff_def]
    congr 1
    field_simp
    ring
  have hs : 2 - 2 / δ * t ∉ Ioo 0 1 := fun h ↦ ht <| by
    have h1 : 2 / δ * t < 2 := by linarith [h.1]
    have h2 : 1 < 2 / δ * t := by linarith [h.2]
    rw [div_mul_eq_mul_div] at h1 h2
    rw [div_lt_iff₀ hδ] at h1
    rw [lt_div_iff₀ hδ] at h2
    constructor <;> linarith
  have hsub : ContDiff ℝ n fun x ↦ Real.smoothTransition (2 - x) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  rw [hcut, congrFun (iteratedDeriv_comp_const_mul hsub (2 / δ)) t,
    congrFun (iteratedDeriv_comp_const_sub n Real.smoothTransition 2) _,
    Real.smoothTransition.iteratedDeriv_eq_zero_of_notMem_Ioo hn hs, smul_zero, mul_zero]

/-- The derivative of the cutoff vanishes off `(δ / 2, δ)`. -/
theorem deriv_cutoff_eq_zero_of_notMem_Ioo (hδ : 0 < δ) {t : ℝ} (ht : t ∉ Ioo (δ / 2) δ) :
    deriv (cutoff δ) t = 0 := by
  rw [← iteratedDeriv_one]
  exact iteratedDeriv_cutoff_eq_zero_of_notMem_Ioo hδ one_ne_zero ht

/-- The second derivative of the cutoff vanishes off `(δ / 2, δ)`. -/
theorem deriv_deriv_cutoff_eq_zero_of_notMem_Ioo (hδ : 0 < δ) {t : ℝ} (ht : t ∉ Ioo (δ / 2) δ) :
    deriv (deriv (cutoff δ)) t = 0 := by
  rw [← iteratedDeriv_one (f := cutoff δ), ← iteratedDeriv_succ]
  exact iteratedDeriv_cutoff_eq_zero_of_notMem_Ioo hδ (Nat.succ_ne_zero 1) ht

/-- The cut-off exponential density `b⁻¹ exp (-t / b)`. Restricted to `t ≥ 0` it inverts `1 - b D`
up to the smooth error `remainder δ b`, see `integral_kernel_smul_sub`. -/
noncomputable def kernel (δ b t : ℝ) : ℝ := cutoff δ t * (b⁻¹ * Real.exp (-t / b))

/-- The defining formula of the cut-off exponential density. -/
theorem kernel_apply (δ b t : ℝ) :
    kernel δ b t = cutoff δ t * (b⁻¹ * Real.exp (-t / b)) := (rfl)

/-- The error `χ' t * exp (-t / b)` made by cutting off the exponential density with `χ = cutoff δ`.
-/
noncomputable def remainder (δ b t : ℝ) : ℝ := deriv (cutoff δ) t * Real.exp (-t / b)

/-- The defining formula of the error term. -/
theorem remainder_apply (δ b t : ℝ) :
    remainder δ b t = deriv (cutoff δ) t * Real.exp (-t / b) := (rfl)

/-- The derivative of the cutoff is smooth. -/
theorem contDiff_deriv_cutoff {n : ℕ∞} : ContDiff ℝ n (deriv (cutoff δ)) :=
  ((contDiff_infty_iff_deriv.1 (contDiff_cutoff (n := ⊤))).2).of_le (by exact_mod_cast le_top)

/-- The cut-off exponential density is smooth. -/
theorem contDiff_kernel {n : ℕ∞} (b : ℝ) : ContDiff ℝ n (kernel δ b) := by
  rw [funext (kernel_apply δ b)]
  exact contDiff_cutoff.mul (contDiff_const.mul (Real.contDiff_exp.comp (by fun_prop)))

/-- The error term is smooth. -/
theorem contDiff_remainder {n : ℕ∞} (b : ℝ) : ContDiff ℝ n (remainder δ b) := by
  rw [funext (remainder_apply δ b)]
  exact contDiff_deriv_cutoff.mul (Real.contDiff_exp.comp (by fun_prop))

/-- The error term vanishes off `(δ / 2, δ)`. -/
theorem remainder_eq_zero_of_notMem_Ioo (hδ : 0 < δ) (b : ℝ) {t : ℝ} (ht : t ∉ Ioo (δ / 2) δ) :
    remainder δ b t = 0 := by
  rw [remainder_apply, deriv_cutoff_eq_zero_of_notMem_Ioo hδ ht, zero_mul]

private theorem hasDerivAt_exp_neg_div (b t : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (-t / b)) (-(b⁻¹ * Real.exp (-t / b))) t := by
  have h := ((hasDerivAt_id t).neg.div_const b).exp
  exact h.congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)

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
  have hd (t : ℝ) : HasDerivAt (fun t ↦ (cutoff δ t * Real.exp (-t / b)) • F t)
      (remainder δ b t • F t - kernel δ b t • (F t - b • deriv F t)) t := by
    have h1 := (((contDiff_cutoff (δ := δ) (n := 1)).differentiable one_ne_zero t).hasDerivAt.mul
      (hasDerivAt_exp_neg_div b t)).smul (hF.differentiable one_ne_zero t).hasDerivAt
    refine h1.congr_deriv ?_
    simp only [remainder_apply, kernel_apply, smul_sub, smul_smul, add_smul, Pi.mul_apply]
    have : cutoff δ t * (b⁻¹ * Real.exp (-t / b)) * b = cutoff δ t * Real.exp (-t / b) := by
      field_simp
    rw [this, mul_neg, neg_smul]
    abel
  have hi1 : IntervalIntegrable (fun t ↦ remainder δ b t • F t) volume 0 δ :=
    (hr.smul hc).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t ↦ kernel δ b t • (F t - b • deriv F t)) volume 0 δ :=
    (hκ.smul (hc.sub (hc'.const_smul b))).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2, cutoff_eq_zero_of_ge hδ le_rfl,
    cutoff_eq_one_of_le hδ.le (by linarith)] at h
  simp only [zero_mul, zero_smul, neg_zero, zero_div, Real.exp_zero, mul_one, one_smul,
    zero_sub] at h
  rw [← sub_eq_iff_eq_add, ← neg_sub, h, neg_neg]

/-- For `b > 0` the cut-off exponential density is nonnegative. -/
theorem kernel_nonneg {b : ℝ} (hb : 0 < b) (t : ℝ) : 0 ≤ kernel δ b t := by
  rw [kernel_apply]
  exact mul_nonneg (cutoff_nonneg _ _) (by positivity)

/-- For `b > 0` the cut-off exponential density has mass at most `1`. -/
private theorem integral_kernel_le_one (hδ : 0 ≤ δ) {b : ℝ} (hb : 0 < b) :
    ∫ t in (0 : ℝ)..δ, kernel δ b t ≤ 1 := by
  have hexp : Continuous fun t ↦ b⁻¹ * Real.exp (-t / b) := by fun_prop
  calc ∫ t in (0 : ℝ)..δ, kernel δ b t ≤ ∫ t in (0 : ℝ)..δ, b⁻¹ * Real.exp (-t / b) := by
        refine intervalIntegral.integral_mono_on hδ
          ((contDiff_kernel (n := 0) b).continuous.intervalIntegrable _ _)
          (hexp.intervalIntegrable _ _) fun t _ ↦ ?_
        rw [kernel_apply]
        exact mul_le_of_le_one_left (by positivity) (cutoff_le_one _ _)
    _ = 1 - Real.exp (-δ / b) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t ↦ -Real.exp (-t / b)) (fun t _ ↦ ?_) (hexp.intervalIntegrable _ _)]
        · simp only [neg_zero, zero_div, Real.exp_zero]
          ring
        · exact (hasDerivAt_exp_neg_div b t).neg.congr_deriv (neg_neg _)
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

/-- A continuous function supported in `[ρ, δ]` with `ρ > 0`, multiplied by `exp (-t / b)`, is
`o(b ^ k)` as `b → 0⁺`, uniformly in `t`. -/
private theorem eventually_norm_mul_exp_le {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hψ0 : ∀ t ∉ Icc ρ δ, ψ t = 0) {e : ℝ} (he : 0 < e) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ t, ‖ψ t * Real.exp (-t / b)‖ ≤ e * b ^ k := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := ρ) (b := δ)).exists_bound_of_continuousOn
    hψ.continuousOn
  have hlim : Tendsto (fun b : ℝ ↦ (b⁻¹) ^ k * Real.exp (-(ρ * b⁻¹))) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      ((tendsto_id.const_mul_atTop hρ).comp tendsto_inv_nhdsGT_zero)).const_mul ((ρ ^ k)⁻¹)
    rw [mul_zero] at h
    refine h.congr fun b ↦ ?_
    simp only [Function.comp_apply, id_eq, mul_pow]
    field_simp
  have hM' : 0 < |M| + 1 := by positivity
  filter_upwards [hlim.eventually_lt_const (div_pos he hM'), self_mem_nhdsWithin]
    with b hb hb0 t
  have hb0 : 0 < b := hb0
  by_cases ht : t ∈ Icc ρ δ
  · have h1 : Real.exp (-t / b) ≤ Real.exp (-(ρ * b⁻¹)) := by
      rw [Real.exp_le_exp, neg_div, neg_le_neg_iff, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right ht.1 (by positivity)
    have h2 : Real.exp (-(ρ * b⁻¹)) ≤ e / (|M| + 1) * b ^ k := by
      have := mul_le_mul_of_nonneg_right hb.le (pow_nonneg hb0.le k)
      rwa [inv_pow, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero k hb0.ne'), one_mul] at this
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc ‖ψ t‖ * Real.exp (-t / b) ≤ (|M| + 1) * (e / (|M| + 1) * b ^ k) :=
          mul_le_mul ((hM t ht).trans ((le_abs_self M).trans (by linarith))) (h1.trans h2)
            (Real.exp_nonneg _) hM'.le
      _ = e * b ^ k := by field_simp
  · rw [hψ0 t ht, zero_mul, norm_zero]
    positivity

/-- A smooth function supported in `[ρ, δ]` with `ρ > 0`, multiplied by `exp (-t / b)`, is `o(b ^
k)` as `b → 0⁺` together with each of its derivatives, uniformly in `t`. -/
private theorem eventually_norm_iteratedDeriv_mul_exp_le {ρ : ℝ} (hρ : 0 < ρ) (m k : ℕ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ t ∉ Icc ρ δ, ψ t = 0) {e : ℝ} (he : 0 < e) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ t, ‖iteratedDeriv m (fun t ↦ ψ t * Real.exp (-t / b)) t‖ ≤
      e * b ^ k := by
  induction m generalizing ψ k e with
  | zero =>
    simpa only [iteratedDeriv_zero] using
      eventually_norm_mul_exp_le hρ k hψ.continuous hψ0 he
  | succ m ih =>
    have hψ' : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.1 hψ).2
    have hψ'0 : ∀ t ∉ Icc ρ δ, deriv ψ t = 0 := fun t ht ↦
      deriv_of_notMem_tsupport fun h ↦ ht <| closure_minimal
        (Function.support_subset_iff'.2 hψ0) isClosed_Icc h
    filter_upwards [ih k hψ' hψ'0 (half_pos he), ih (k + 1) hψ hψ0 (half_pos he),
      self_mem_nhdsWithin] with b h1 h2 hb t
    have hb : 0 < b := hb
    have hexp : ContDiff ℝ ∞ fun t : ℝ ↦ Real.exp (-t / b) :=
      Real.contDiff_exp.comp (by fun_prop)
    have hder : deriv (fun t ↦ ψ t * Real.exp (-t / b)) =
        (fun t ↦ deriv ψ t * Real.exp (-t / b)) -
          fun t ↦ b⁻¹ * (ψ t * Real.exp (-t / b)) := by
      funext s
      refine (((hψ.differentiable (by simp) s).hasDerivAt.mul
        (hasDerivAt_exp_neg_div b s)).congr_deriv ?_).deriv
      simp only [Pi.sub_apply]
      ring
    rw [iteratedDeriv_succ', hder, iteratedDeriv_sub
      ((hψ'.mul hexp).of_le (by exact_mod_cast le_top)).contDiffAt
      ((contDiff_const.mul (hψ.mul hexp)).of_le (by exact_mod_cast le_top)).contDiffAt,
      iteratedDeriv_const_mul_field]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hb.le)]
    calc _ ≤ e / 2 * b ^ k + b⁻¹ * (e / 2 * b ^ (k + 1)) :=
          add_le_add (h1 t) (mul_le_mul_of_nonneg_left (h2 t) (inv_nonneg.2 hb.le))
      _ = e * b ^ k := by field_simp; ring

/-- Each derivative of the error term tends to `0` uniformly as `b → 0⁺`. -/
theorem eventually_norm_iteratedDeriv_remainder_le (hδ : 0 < δ) (m : ℕ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ t, ‖iteratedDeriv m (remainder δ b) t‖ ≤ e := by
  simpa only [pow_zero, mul_one, ← remainder_apply] using
    eventually_norm_iteratedDeriv_mul_exp_le (half_pos hδ) m 0
    (contDiff_deriv_cutoff (δ := δ) (n := ⊤)) (fun t ht ↦ deriv_cutoff_eq_zero_of_notMem_Ioo hδ
      fun h ↦ ht (Ioo_subset_Icc_self h)) he

/-- Convolving a bounded function with the error term gives a function tending to `0` uniformly as
`b → 0⁺`. -/
theorem eventually_norm_shortConv_remainder_le (hδ : 0 < δ) {f : ℝ → E} {B : ℝ}
    (hf : ∀ y, ‖f y‖ ≤ B) {e : ℝ} (he : 0 < e) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ x, ‖shortConv δ (remainder δ b) f x‖ ≤ e := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf 0)
  have hA : 0 < e / (B * δ + 1) := by positivity
  filter_upwards [eventually_norm_iteratedDeriv_remainder_le hδ 0 hA] with b hb x
  refine (norm_shortConv_le hδ.le (fun t ↦ by simpa using hb t) hf x).trans ?_
  rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith) he.le

end TauCeti.DixmierMalliavin
