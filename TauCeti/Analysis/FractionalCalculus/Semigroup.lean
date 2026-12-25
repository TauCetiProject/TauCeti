/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MellinTransform.FractionalIntegral
import Mathlib.Analysis.Convolution

/-!
# Integrability and the semigroup law of the Riemann–Liouville integral

Let `I^μ g(x) = Γ(μ)⁻¹ ∫₀^x (x - t)^(μ - 1) g(t) dt` be the Riemann–Liouville fractional integral
(`TauCeti.fractionalIntegral`) and let `f` be integrable on `(0, T]`. For `μ > 0`:

* the integral defining `I^μ f(x)` converges absolutely for almost every `x ∈ (0, T]`, `I^μ f` is
  integrable on `(0, T]`, and `∫₀^T ‖I^μ f‖ ≤ T^μ / Γ(μ + 1) ∫₀^T ‖f‖`, so `I^μ` is a bounded
  operator on `L¹(0, T)`;
* for `ν > 0` the semigroup law `I^μ I^ν f = I^(μ + ν) f` holds almost everywhere on `(0, T]`, and
  at every point of `(0, T]` when `μ + ν ≥ 1` or `f` is continuous on `[0, T]`.

The semigroup law is the identity through which the Riemann–Liouville and Caputo derivatives
invert `I^α`.

## Main results

* `TauCeti.ae_intervalIntegrable_rpow_sub_smul`: absolute convergence almost everywhere.
* `TauCeti.integrableOn_fractionalIntegral`: `I^μ f` is integrable on `(0, T]` (for `μ ≥ 0`).
* `TauCeti.integral_norm_fractionalIntegral_le`: `∫₀^T ‖I^μ f‖ ≤ T^μ / Γ(μ + 1) ∫₀^T ‖f‖` (for
  `μ ≥ 0`).
* `TauCeti.fractionalIntegral_fractionalIntegral_ae`: the semigroup law almost everywhere.
* `TauCeti.fractionalIntegral_fractionalIntegral`: the semigroup law at every point of `(0, T]`
  when `1 ≤ μ + ν` or `f` is continuous on `[0, T]`.
* `TauCeti.fractionalIntegral_fractionalIntegral_comm_ae`: `I^μ I^ν f = I^ν I^μ f` almost
  everywhere (for `μ, ν ≥ 0`).

## Implementation notes

On `(0, T]`, `I^μ f` is `Γ(μ)⁻¹` times the convolution on `ℝ` of `f` cut off to `(0, T]` with the
kernel `t^(μ - 1)` cut off to `(0, T]`; for `μ > 0` the kernel is integrable, with integral
`T^μ / μ`. Integrability and the bound are then those of a convolution of integrable functions
(`MeasureTheory.Integrable.ae_convolution_exists`,
`MeasureTheory.Integrable.integrable_convolution`, `MeasureTheory.integral_convolution`). On
`(-∞, T]` the cut-off kernels convolve by the Beta integral (`TauCeti.fractionalIntegral_rpow`),
`t^(ν - 1) ⋆ t^(μ - 1) = Γ(μ) Γ(ν) / Γ(μ + ν) t^(μ + ν - 1)`, so the semigroup law at `x` is the
associativity of convolution (`MeasureTheory.convolution_assoc`), which holds wherever the iterated
convolution of the norms converges. For integrable `f` it converges almost everywhere. At a given
`x`, it converges when `t ↦ ‖f(t)‖ (x - t)^(μ + ν - 1)` is integrable on `(0, x)`: the power is
bounded when `μ + ν ≥ 1`, and `f` is bounded when it is continuous on `[0, T]`.

## References

* K. Diethelm, *The Analysis of Fractional Differential Equations*, Lecture Notes in Mathematics
  2004, Springer, Berlin, 2010, Theorem 2.1, p. 13, with its proof, p. 14, and Theorem 2.2,
  p. 14, with its proof, p. 15.
* R. Gorenflo, A. A. Kilbas, F. Mainardi, S. V. Rogosin, *Mittag-Leffler Functions, Related
  Topics and Applications*, Springer, Berlin, 2014, (E.3.5), p. 335.
* The semigroup law almost everywhere for real integrable functions is also proved in
  B. Braams, `lean-CKMA` (<https://github.com/bjbraams/lean-CKMA>),
  `CKMA/Analysis/IntegralEquation/FractionalIntegral.lean`; the proof here goes through the
  associativity of convolution instead.
-/

public section

open Set MeasureTheory Function
open ContinuousLinearMap (lsmul)
open scoped Convolution

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The cut-off kernel -/

/-- The kernel `t^(μ - 1)` of `I^μ`, cut off outside `(0, T]`. -/
private noncomputable def kernel (μ T : ℝ) : ℝ → ℝ :=
  (Ioc 0 T).indicator fun t ↦ t ^ (μ - 1)

private lemma kernel_of_mem {μ T t : ℝ} (ht : t ∈ Ioc 0 T) : kernel μ T t = t ^ (μ - 1) :=
  indicator_of_mem ht _

private lemma kernel_nonneg (μ T t : ℝ) : 0 ≤ kernel μ T t :=
  indicator_nonneg (fun t (ht : t ∈ Ioc 0 T) ↦ Real.rpow_nonneg ht.1.le _) t

private lemma norm_kernel (μ T : ℝ) : (fun t ↦ ‖kernel μ T t‖) = kernel μ T :=
  funext fun t ↦ Real.norm_of_nonneg (kernel_nonneg μ T t)

private lemma support_kernel_subset (μ T : ℝ) : support (kernel μ T) ⊆ Ioi 0 :=
  support_indicator_subset.trans Ioc_subset_Ioi_self

private lemma integrable_kernel {μ : ℝ} (hμ : 0 < μ) (T : ℝ) : Integrable (kernel μ T) :=
  (integrable_indicator_iff measurableSet_Ioc).2
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).1

private lemma integral_kernel {μ T : ℝ} (hμ : 0 < μ) (hT : 0 ≤ T) :
    ∫ t, kernel μ T t = T ^ μ / μ := by
  rw [kernel, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hT,
    integral_rpow (Or.inl (by linarith))]
  simp [Real.zero_rpow hμ.ne']

/-- The convolution with the cut-off kernel of a function supported in `(0, ∞)` is supported in
`(0, ∞)`. -/
private lemma support_convolution_kernel_subset {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] ℝ →L[ℝ] F) {g : ℝ → E} (hg : support g ⊆ Ioi 0) (μ T : ℝ) :
    support (g ⋆[L] kernel μ T) ⊆ Ioi 0 := by
  refine (support_convolution_subset L).trans ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact add_pos (hg ha) (support_kernel_subset μ T hb)

/-- For `g` supported in `(0, ∞)` and `0 < x ≤ T`, `I^μ g(x)` is `Γ(μ)⁻¹` times the convolution
of `g` with the kernel cut off outside `(0, T]`. -/
private lemma fractionalIntegral_eq_smul_convolution (μ : ℝ) {T x : ℝ} {g : ℝ → E}
    (hg : support g ⊆ Ioi 0) (hx : x ∈ Ioc 0 T) :
    fractionalIntegral μ g x = (Real.Gamma μ)⁻¹ • (g ⋆[(lsmul ℝ ℝ).flip] kernel μ T) x := by
  have h := posConvolution_eq_convolution_indicator g (kernel μ T) (lsmul ℝ ℝ).flip volume
  rw [indicator_eq_self.2 hg, indicator_eq_self.2 (support_kernel_subset μ T)] at h
  rw [fractionalIntegral_def, ← h, posConvolution, indicator_of_mem (mem_Ioi.2 hx.1)]
  congr 1
  -- the two integrands agree away from `t = x`
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(countable_singleton x).ae_notMem volume] with t htx ht
  rw [uIoc_of_le hx.1.le] at ht
  have hxt : x - t ∈ Ioc 0 T := ⟨sub_pos.2 (lt_of_le_of_ne ht.2 htx), by linarith [ht.1, hx.2]⟩
  simp [kernel_of_mem hxt]

/-- On `(0, T]`, `I^μ f` is `Γ(μ)⁻¹` times the convolution of `f` cut off to `(0, T]` with the
kernel cut off to `(0, T]`. -/
private lemma fractionalIntegral_eq_smul_convolution_indicator (μ : ℝ) {T x : ℝ} (f : ℝ → E)
    (hx : x ∈ Ioc 0 T) :
    fractionalIntegral μ f x =
      (Real.Gamma μ)⁻¹ • ((Ioc 0 T).indicator f ⋆[(lsmul ℝ ℝ).flip] kernel μ T) x := by
  rw [fractionalIntegral_congr hx.1.le (g₂ := (Ioc 0 T).indicator f)
    fun t ht ↦ (indicator_of_mem (⟨ht.1, ht.2.trans hx.2⟩ : t ∈ Ioc 0 T) f).symm]
  exact fractionalIntegral_eq_smul_convolution μ
    (support_indicator_subset.trans Ioc_subset_Ioi_self) hx

/-- The Beta integral for the cut-off kernels: on `(-∞, T]`,
`t^(ν - 1) ⋆ t^(μ - 1) = Γ(μ) Γ(ν) / Γ(μ + ν) t^(μ + ν - 1)`. -/
private lemma kernel_convolution_kernel {μ ν T y : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (hy : y ≤ T) :
    (kernel ν T ⋆[ContinuousLinearMap.mul ℝ ℝ] kernel μ T) y =
      Real.Gamma μ * Real.Gamma ν / Real.Gamma (μ + ν) * kernel (μ + ν) T y := by
  rcases le_or_gt y 0 with hy0 | hy0
  · -- both sides vanish on `(-∞, 0]`
    have hsupp : y ∉ support (kernel ν T ⋆[ContinuousLinearMap.mul ℝ ℝ] kernel μ T) := fun h ↦
      (support_convolution_kernel_subset _ (support_kernel_subset ν T) μ T h).not_ge hy0
    rw [notMem_support.1 hsupp, kernel,
      indicator_of_notMem (fun h : y ∈ Ioc 0 T ↦ h.1.not_ge hy0), mul_zero]
  have hy' : y ∈ Ioc 0 T := ⟨hy0, hy⟩
  have hconv : (kernel ν T ⋆[ContinuousLinearMap.mul ℝ ℝ] kernel μ T) y =
      (kernel ν T ⋆[(lsmul ℝ ℝ).flip] kernel μ T) y := by
    simp only [convolution_def, ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm]
  -- `Γ(μ)⁻¹ (k_ν ⋆ k_μ)(y) = I^μ (t^(ν - 1))(y)`, a Beta integral
  have hbeta : (Real.Gamma μ)⁻¹ * (kernel ν T ⋆[(lsmul ℝ ℝ).flip] kernel μ T) y =
      Real.Gamma ν / Real.Gamma (μ + ν) * y ^ (μ + ν - 1) :=
    calc (Real.Gamma μ)⁻¹ * (kernel ν T ⋆[(lsmul ℝ ℝ).flip] kernel μ T) y
        = fractionalIntegral μ (kernel ν T) y :=
          (fractionalIntegral_eq_smul_convolution μ (support_kernel_subset ν T) hy').symm
      _ = fractionalIntegral μ (fun t ↦ t ^ (ν - 1)) y :=
          fractionalIntegral_congr hy0.le fun t ht ↦ kernel_of_mem ⟨ht.1, ht.2.trans hy⟩
      _ = Real.Gamma ν / Real.Gamma (μ + ν) * y ^ (μ + ν - 1) := by
          convert fractionalIntegral_rpow hμ (by linarith : -1 < ν - 1) hy0 using 3 <;> ring_nf
  have hΓ : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
  rw [hconv, kernel_of_mem hy', (inv_mul_eq_iff_eq_mul₀ hΓ).1 hbeta]
  ring

/-! ### Integrability and the `L¹` bound -/

/-- For `μ > 0` and `f` integrable on `(0, T]`, the integral defining `I^μ f(x)` converges
absolutely for almost every `x ∈ (0, T]`. -/
theorem ae_intervalIntegrable_rpow_sub_smul {μ T : ℝ} (hμ : 0 < μ) {f : ℝ → E}
    (hf : IntegrableOn f (Ioc 0 T)) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 T)),
      IntervalIntegrable (fun t ↦ (x - t) ^ (μ - 1) • f t) volume 0 x := by
  have hF := (integrable_indicator_iff measurableSet_Ioc).2 hf
  filter_upwards [ae_restrict_of_ae (hF.ae_convolution_exists (lsmul ℝ ℝ).flip
    (integrable_kernel hμ T)), ae_restrict_mem measurableSet_Ioc] with x hx hxT
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hxT.1.le).2
    (hx.integrable.integrableOn.congr_fun_ae ?_)
  -- the convolution integrand is the integrand of `I^μ f(x)` on `(0, x)`
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae ((countable_singleton x).ae_notMem volume)] with t ht htx
  have hxt : x - t ∈ Ioc 0 T := ⟨sub_pos.2 (lt_of_le_of_ne ht.2 htx), by linarith [ht.1, hxT.2]⟩
  have htT : t ∈ Ioc 0 T := ⟨ht.1, ht.2.trans hxT.2⟩
  simp [kernel_of_mem hxt, indicator_of_mem htT]

/-- For `μ ≥ 0` and `f` integrable on `(0, T]`, the fractional integral `I^μ f` is integrable on
`(0, T]`. For `μ = 0` this holds because `I^0 f` vanishes identically, through Mathlib's
`Γ(0)⁻¹ = 0`. -/
theorem integrableOn_fractionalIntegral {μ T : ℝ} (hμ : 0 ≤ μ) {f : ℝ → E}
    (hf : IntegrableOn f (Ioc 0 T)) : IntegrableOn (fractionalIntegral μ f) (Ioc 0 T) := by
  rcases hμ.eq_or_lt with rfl | hμ
  · exact integrableOn_zero.congr_fun (fun x _ ↦ (fractionalIntegral_zero f x).symm)
      measurableSet_Ioc
  have hF := (integrable_indicator_iff measurableSet_Ioc).2 hf
  refine ((hF.integrable_convolution (lsmul ℝ ℝ).flip (integrable_kernel hμ T)).smul
    (Real.Gamma μ)⁻¹).integrableOn.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
  rw [Pi.smul_apply, fractionalIntegral_eq_smul_convolution_indicator μ f hx]

/-- The `L¹` bound of the fractional integral: for `μ ≥ 0` and `f` integrable on `(0, T]`,
`∫₀^T ‖I^μ f‖ ≤ T^μ / Γ(μ + 1) ∫₀^T ‖f‖`. -/
theorem integral_norm_fractionalIntegral_le {μ T : ℝ} (hμ : 0 ≤ μ) {f : ℝ → E}
    (hf : IntegrableOn f (Ioc 0 T)) :
    ∫ x in Ioc 0 T, ‖fractionalIntegral μ f x‖ ≤
      T ^ μ / Real.Gamma (μ + 1) * ∫ x in Ioc 0 T, ‖f x‖ := by
  rcases hμ.eq_or_lt with rfl | hμ
  · simpa using integral_nonneg fun x ↦ norm_nonneg (f x)
  rcases le_or_gt T 0 with hT | hT
  · simp [Ioc_eq_empty_of_le hT]
  set F := (Ioc 0 T).indicator f
  have hF : Integrable F := (integrable_indicator_iff measurableSet_Ioc).2 hf
  have hk := integrable_kernel hμ T
  have hΓ := Real.Gamma_pos_of_pos hμ
  -- the norm of the convolution is at most the convolution of the norms
  have hle : ∀ x, ‖(F ⋆[(lsmul ℝ ℝ).flip] kernel μ T) x‖ ≤
      ((fun t ↦ ‖F t‖) ⋆[ContinuousLinearMap.mul ℝ ℝ] kernel μ T) x := fun x ↦ by
    rw [convolution_def, convolution_def]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ ?_))
    intro t
    simp [norm_smul, Real.norm_of_nonneg (kernel_nonneg μ T _), mul_comm]
  have hnonneg : ∀ x, 0 ≤ ((fun t ↦ ‖F t‖) ⋆[ContinuousLinearMap.mul ℝ ℝ] kernel μ T) x :=
    fun x ↦ integral_nonneg fun t ↦ mul_nonneg (norm_nonneg _) (kernel_nonneg μ T _)
  have hint := (hF.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hk).const_mul
    (Real.Gamma μ)⁻¹
  calc ∫ x in Ioc 0 T, ‖fractionalIntegral μ f x‖
      ≤ ∫ x in Ioc 0 T, (Real.Gamma μ)⁻¹ *
          ((fun t ↦ ‖F t‖) ⋆[ContinuousLinearMap.mul ℝ ℝ] kernel μ T) x := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ norm_nonneg _) hint.integrableOn
          ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_)
        dsimp only
        rw [fractionalIntegral_eq_smul_convolution_indicator μ f hx, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hΓ.le)]
        exact mul_le_mul_of_nonneg_left (hle x) (inv_nonneg.2 hΓ.le)
    _ ≤ ∫ x, (Real.Gamma μ)⁻¹ *
          ((fun t ↦ ‖F t‖) ⋆[ContinuousLinearMap.mul ℝ ℝ] kernel μ T) x :=
        setIntegral_le_integral hint
          (ae_of_all _ fun x ↦ mul_nonneg (inv_nonneg.2 hΓ.le) (hnonneg x))
    _ = (Real.Gamma μ)⁻¹ * ((∫ x in Ioc 0 T, ‖f x‖) * (T ^ μ / μ)) := by
        rw [integral_const_mul, integral_convolution _ hF.norm hk, integral_kernel hμ hT.le,
          ContinuousLinearMap.mul_apply']
        simp_rw [F, norm_indicator_eq_indicator_norm]
        rw [integral_indicator measurableSet_Ioc]
    _ = T ^ μ / Real.Gamma (μ + 1) * ∫ x in Ioc 0 T, ‖f x‖ := by
        rw [Real.Gamma_add_one hμ.ne']
        field_simp

/-! ### The semigroup law -/

/-- The semigroup law at a point `x ∈ (0, T]` at which the iterated convolution of the norms of
the cut-off function and kernels converges. -/
private lemma fractionalIntegral_fractionalIntegral_of_convolutionExistsAt [CompleteSpace E]
    {μ ν T x : ℝ} (hμ : 0 < μ) (hν : 0 < ν) {f : ℝ → E} (hf : IntegrableOn f (Ioc 0 T))
    (hx : x ∈ Ioc 0 T)
    (hfgk : ConvolutionExistsAt (fun t ↦ ‖(Ioc 0 T).indicator f t‖)
      ((fun t ↦ ‖kernel ν T t‖) ⋆[ContinuousLinearMap.mul ℝ ℝ] fun t ↦ ‖kernel μ T t‖) x
      (ContinuousLinearMap.mul ℝ ℝ)) :
    fractionalIntegral μ (fractionalIntegral ν f) x = fractionalIntegral (μ + ν) f x := by
  set F := (Ioc 0 T).indicator f
  set L : E →L[ℝ] ℝ →L[ℝ] E := (lsmul ℝ ℝ).flip
  have hF : Integrable F := (integrable_indicator_iff measurableSet_Ioc).2 hf
  have hkμ := integrable_kernel hμ T
  have hkν := integrable_kernel hν T
  have hF0 : support F ⊆ Ioi 0 := support_indicator_subset.trans Ioc_subset_Ioi_self
  -- `I^μ I^ν f(x) = Γ(μ)⁻¹ Γ(ν)⁻¹ ((F ⋆ k_ν) ⋆ k_μ)(x)`
  have h₁ : fractionalIntegral μ (fractionalIntegral ν f) x =
      (Real.Gamma μ)⁻¹ • (Real.Gamma ν)⁻¹ • ((F ⋆[L] kernel ν T) ⋆[L] kernel μ T) x := by
    rw [fractionalIntegral_congr hx.1.le (g₂ := fun t ↦ (Real.Gamma ν)⁻¹ • (F ⋆[L] kernel ν T) t)
        fun t ht ↦ fractionalIntegral_eq_smul_convolution_indicator ν f ⟨ht.1, ht.2.trans hx.2⟩,
      fractionalIntegral_smul, fractionalIntegral_eq_smul_convolution μ
        (support_convolution_kernel_subset L hF0 ν T) hx]
    exact smul_comm _ _ _
  -- associativity of convolution at `x`
  have h₂ : ((F ⋆[L] kernel ν T) ⋆[L] kernel μ T) x =
      (F ⋆[L] (kernel ν T ⋆[ContinuousLinearMap.mul ℝ ℝ] kernel μ T)) x :=
    convolution_assoc L L L (ContinuousLinearMap.mul ℝ ℝ)
      (fun e a b ↦ by simp [L, smul_smul]) hF.aestronglyMeasurable
      hkν.aestronglyMeasurable hkμ.aestronglyMeasurable (hF.ae_convolution_exists L hkν)
      (hkν.norm.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hkμ.norm) hfgk
  -- the kernels convolve to a multiple of the kernel of order `μ + ν` where `F` lives
  have h₃ : (F ⋆[L] (kernel ν T ⋆[ContinuousLinearMap.mul ℝ ℝ] kernel μ T)) x =
      (Real.Gamma μ * Real.Gamma ν / Real.Gamma (μ + ν)) • (F ⋆[L] kernel (μ + ν) T) x := by
    rw [convolution_def, convolution_def, ← integral_smul]
    congr 1
    ext t
    by_cases ht : 0 < t
    · rw [kernel_convolution_kernel hμ hν (by linarith [hx.2])]
      simp [L, smul_smul]
    · simp [F, indicator_of_notMem (fun h : t ∈ Ioc 0 T ↦ ht h.1)]
  have hΓμ := (Real.Gamma_pos_of_pos hμ).ne'
  have hΓν := (Real.Gamma_pos_of_pos hν).ne'
  have hΓμν := (Real.Gamma_pos_of_pos (add_pos hμ hν)).ne'
  rw [h₁, h₂, h₃, fractionalIntegral_eq_smul_convolution_indicator (μ + ν) f hx, smul_smul,
    smul_smul]
  congr 1
  field_simp

/-- **Semigroup law of the Riemann–Liouville integral**: for `μ, ν > 0` and `f` integrable on
`(0, T]`, `I^μ I^ν f = I^(μ + ν) f` almost everywhere on `(0, T]`. -/
theorem fractionalIntegral_fractionalIntegral_ae {μ ν T : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    {f : ℝ → E} (hf : IntegrableOn f (Ioc 0 T)) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 T)),
      fractionalIntegral μ (fractionalIntegral ν f) x = fractionalIntegral (μ + ν) f x := by
  by_cases hE : CompleteSpace E
  · have hF := ((integrable_indicator_iff measurableSet_Ioc).2 hf).norm
    have hK := (integrable_kernel hν T).norm.integrable_convolution
      (ContinuousLinearMap.mul ℝ ℝ) (integrable_kernel hμ T).norm
    filter_upwards [ae_restrict_of_ae (hF.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hK),
      ae_restrict_mem measurableSet_Ioc] with x hx hxT
    exact fractionalIntegral_fractionalIntegral_of_convolutionExistsAt hμ hν hf hxT hx
  · -- in an incomplete space every Bochner integral, hence every fractional integral, is `0`
    exact ae_of_all _ fun x ↦ by
      simp [fractionalIntegral_def, intervalIntegral, integral_of_not_completeSpace hE]

/-- **Semigroup law of the Riemann–Liouville integral at every point**: for `μ, ν > 0` and `f`
integrable on `(0, T]`, `I^μ I^ν f(x) = I^(μ + ν) f(x)` at every `x ∈ (0, T]` when `μ + ν ≥ 1`
or `f` is continuous on `[0, T]`. -/
theorem fractionalIntegral_fractionalIntegral {μ ν T : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    {f : ℝ → E} (hf : IntegrableOn f (Ioc 0 T)) (h : 1 ≤ μ + ν ∨ ContinuousOn f (Icc 0 T))
    {x : ℝ} (hx : x ∈ Ioc 0 T) :
    fractionalIntegral μ (fractionalIntegral ν f) x = fractionalIntegral (μ + ν) f x := by
  by_cases hE : CompleteSpace E
  swap
  · -- in an incomplete space every Bochner integral, hence every fractional integral, is `0`
    simp [fractionalIntegral_def, intervalIntegral, integral_of_not_completeSpace hE]
  refine fractionalIntegral_fractionalIntegral_of_convolutionExistsAt hμ hν hf hx ?_
  set F := (Ioc 0 T).indicator f
  have hF : Integrable F := (integrable_indicator_iff measurableSet_Ioc).2 hf
  have hk := (integrable_kernel (add_pos hμ hν) T).comp_sub_left x
  -- the iterated convolution of the norms is a multiple of `‖F‖ ⋆ k_(μ + ν)`
  suffices hint : Integrable fun t ↦ ‖F t‖ * kernel (μ + ν) T (x - t) by
    unfold ConvolutionExistsAt
    refine (hint.const_mul (Real.Gamma μ * Real.Gamma ν / Real.Gamma (μ + ν))).congr
      (ae_of_all _ fun t ↦ ?_)
    by_cases ht : 0 < t
    · simp only [norm_kernel, ContinuousLinearMap.mul_apply',
        kernel_convolution_kernel hμ hν (by linarith [hx.2] : x - t ≤ T)]
      ring
    · simp [F, indicator_of_notMem (fun h : t ∈ Ioc 0 T ↦ ht h.1)]
  have hmeas : AEStronglyMeasurable (fun t ↦ ‖F t‖ * kernel (μ + ν) T (x - t)) volume :=
    hF.norm.aestronglyMeasurable.mul hk.aestronglyMeasurable
  rcases h with h | h
  · -- the power `(x - t)^(μ + ν - 1)` is at most `T^(μ + ν - 1)`
    refine (hF.norm.mul_const (T ^ (μ + ν - 1))).mono' hmeas (ae_of_all _ fun t ↦ ?_)
    rw [norm_mul, norm_norm, Real.norm_of_nonneg (kernel_nonneg _ _ _)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases hxt : x - t ∈ Ioc 0 T
    · rw [kernel_of_mem hxt]
      exact Real.rpow_le_rpow hxt.1.le hxt.2 (by linarith)
    · rw [kernel, indicator_of_notMem hxt]
      exact Real.rpow_nonneg (hx.1.le.trans hx.2) _
  · -- `f` is bounded on `[0, T]`
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h
    refine (hk.const_mul M).mono' hmeas (ae_of_all _ fun t ↦ ?_)
    rw [norm_mul, norm_norm, Real.norm_of_nonneg (kernel_nonneg _ _ _)]
    refine mul_le_mul_of_nonneg_right ?_ (kernel_nonneg _ _ _)
    by_cases ht : t ∈ Ioc 0 T
    · rw [show F t = f t from indicator_of_mem ht f]
      exact hM t (Ioc_subset_Icc_self ht)
    · rw [show F t = 0 from indicator_of_notMem ht f, norm_zero]
      exact (norm_nonneg _).trans (hM 0 ⟨le_rfl, hx.1.le.trans hx.2⟩)

/-- The fractional integrals of orders `μ, ν ≥ 0` commute almost everywhere on `(0, T]` on
functions integrable there. For `μ = 0` or `ν = 0` both sides vanish, through Mathlib's
`Γ(0)⁻¹ = 0`. -/
theorem fractionalIntegral_fractionalIntegral_comm_ae {μ ν T : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    {f : ℝ → E} (hf : IntegrableOn f (Ioc 0 T)) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 T)), fractionalIntegral μ (fractionalIntegral ν f) x =
      fractionalIntegral ν (fractionalIntegral μ f) x := by
  rcases hμ.eq_or_lt with rfl | hμ
  · exact ae_of_all _ fun x ↦ by simp [fractionalIntegral_def]
  rcases hν.eq_or_lt with rfl | hν
  · exact ae_of_all _ fun x ↦ by simp [fractionalIntegral_def]
  filter_upwards [fractionalIntegral_fractionalIntegral_ae hμ hν hf,
    fractionalIntegral_fractionalIntegral_ae hν hμ hf] with x h₁ h₂
  rw [h₁, h₂, add_comm]

end TauCeti
