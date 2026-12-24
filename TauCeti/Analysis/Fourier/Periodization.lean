/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Periodization of functions on the real line

The `T`-periodization of `f : ℝ → E` is `x ↦ ∑' r : ℤ, f (x + r * T)` (`TauCeti.periodize`). It
is always `T`-periodic, and for `T ≠ 0` it is continuous when `f` is continuous with compact
support, since then near every point only finitely many translates are nonzero.

For an integrable `f` and `T > 0`, the Fourier coefficients of the periodization on `[0, T]` are
the samples of the Fourier transform of `f` at the frequencies `k / T`:

`c_k(periodize T f) = T⁻¹ • 𝓕 f (k / T)`.

The proof unfolds the integral over `ℝ` into the integrals over the period intervals
`(rT, (r + 1)T]`. This is the identity behind Poisson summation (Mathlib's
`Real.fourierCoeff_tsum_comp_add`, for period `1`, continuous `f` and locally uniformly summable
translates); here only integrability is assumed. It computes the Fourier coefficients of periodized
windows, such as the dilated B-splines of the nonequispaced fast Fourier transform.

## Main definitions

* `TauCeti.periodize T f`: the `T`-periodization of `f`.

## Main results

* `TauCeti.periodic_periodize`: the periodization is `T`-periodic.
* `TauCeti.continuous_periodize`: the periodization of a continuous compactly supported function
  is continuous.
* `TauCeti.intervalIntegral_periodize`: the integral of the periodization over a period is the
  integral of the function over `ℝ`.
* `TauCeti.fourierCoeffOn_periodize`: the Fourier coefficients of the periodization are samples
  of the Fourier transform.
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter Topology
open scoped FourierTransform

namespace TauCeti

section Zero

variable {E : Type*} [Zero E]

/-- Near each point, only finitely many translates of a compactly supported function by the
integer multiples of `T ≠ 0` are nonzero. This is the one-dimensional, period-`T` analogue of
`HasCompactSupport.exists_finset_eventually_comp_add_eq_zero` in
`TauCeti.Analysis.Fourier.Torus.Periodization`. -/
theorem _root_.HasCompactSupport.exists_finset_eventually_comp_add_mul_eq_zero {f : ℝ → E}
    (hf : HasCompactSupport f) {T : ℝ} (hT : T ≠ 0) (x₀ : ℝ) :
    ∃ s : Finset ℤ, ∀ᶠ x in 𝓝 x₀, ∀ r ∉ s, f (x + r * T) = 0 := by
  -- the proof follows `HasCompactSupport.exists_finset_eventually_comp_add_eq_zero` on the torus
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall 0
  set N : ℕ := ⌈(R + |x₀| + 1) / |T|⌉₊
  refine ⟨Finset.Icc (-(N : ℤ)) N, ?_⟩
  filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx r hr
  refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hr ?_
  have h1 : |x + r * T| ≤ R := by
    simpa [Real.norm_eq_abs] using mem_closedBall_zero_iff.1 (hR hmem)
  have h2 : |x| ≤ |x₀| + 1 := by
    rw [Real.ball_eq_Ioo, mem_Ioo] at hx
    have := abs_sub_abs_le_abs_sub x x₀
    have : |x - x₀| < 1 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    linarith
  have h3 : |(r : ℝ)| * |T| ≤ R + |x₀| + 1 := by
    have : |(r : ℝ) * T| ≤ |x + r * T| + |x| := by simpa using abs_sub (x + r * T) x
    rw [← abs_mul]
    linarith
  have h4 : |(r : ℝ)| ≤ N :=
    ((le_div_iff₀ (abs_pos.2 hT)).2 h3).trans (Nat.le_ceil _)
  rw [Finset.mem_Icc, ← abs_le]
  exact_mod_cast h4

end Zero

section Topological

variable {E : Type*} [AddCommMonoid E] [TopologicalSpace E]

/-- The `T`-periodization `x ↦ ∑' r : ℤ, f (x + r * T)` of a function `f` on the real line. -/
def periodize (T : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  ∑' r : ℤ, f (x + r * T)

/-- The defining formula of `periodize`. -/
theorem periodize_def (T : ℝ) (f : ℝ → E) (x : ℝ) :
    periodize T f x = ∑' r : ℤ, f (x + r * T) :=
  (rfl)

/-- The periodization is `T`-periodic. -/
theorem periodic_periodize (T : ℝ) (f : ℝ → E) : Function.Periodic (periodize T f) T := by
  intro x
  rw [periodize_def, periodize_def, ← (Equiv.addRight (1 : ℤ)).tsum_eq fun r : ℤ ↦ f (x + r * T)]
  congr 1 with r
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
  ring_nf

/-- The periodization of the zero function is zero. -/
@[simp]
theorem periodize_zero (T : ℝ) : periodize T (0 : ℝ → E) = 0 := by
  funext x
  simp [periodize_def]

/-- The periodization vanishes at a point where all the translates of `f` vanish. -/
theorem periodize_apply_eq_zero_of_forall {T : ℝ} {f : ℝ → E} {x : ℝ}
    (h : ∀ r : ℤ, f (x + r * T) = 0) : periodize T f x = 0 := by
  simp [periodize_def, h]

/-- The periodization is additive on functions whose translates are summable at every point. -/
theorem periodize_add [ContinuousAdd E] [T2Space E] {T : ℝ} {f g : ℝ → E}
    (hf : ∀ x, Summable fun r : ℤ ↦ f (x + r * T))
    (hg : ∀ x, Summable fun r : ℤ ↦ g (x + r * T)) :
    periodize T (f + g) = periodize T f + periodize T g := by
  funext x
  exact (hf x).tsum_add (hg x)

/-- Near each point, the periodization of a compactly supported function by a nonzero period is a
finite sum of translates. -/
theorem _root_.HasCompactSupport.exists_finset_eventually_periodize_eq_sum {f : ℝ → E}
    (hf : HasCompactSupport f) {T : ℝ} (hT : T ≠ 0) (x₀ : ℝ) :
    ∃ s : Finset ℤ, ∀ᶠ x in 𝓝 x₀, periodize T f x = ∑ r ∈ s, f (x + r * T) := by
  obtain ⟨s, hs⟩ := hf.exists_finset_eventually_comp_add_mul_eq_zero hT x₀
  exact ⟨s, hs.mono fun x hx ↦ tsum_eq_sum hx⟩

/-- The periodization of a continuous compactly supported function by a nonzero period is
continuous. -/
theorem continuous_periodize [ContinuousAdd E] {f : ℝ → E} (hf : Continuous f)
    (hc : HasCompactSupport f) {T : ℝ} (hT : T ≠ 0) : Continuous (periodize T f) := by
  -- as for `UnitAddTorus.contDiff_tsum_comp_add` on the torus: near each point the series is a
  -- finite sum
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  obtain ⟨s, hs⟩ := hc.exists_finset_eventually_periodize_eq_sum hT x₀
  refine ContinuousAt.congr ?_ (hs.mono fun x hx ↦ hx.symm)
  exact (continuous_finsetSum s fun r _ ↦ hf.comp (continuous_id.add continuous_const)).continuousAt

end Topological

section Smul

variable {𝕜 E : Type*} [DivisionSemiring 𝕜] [AddCommMonoid E] [TopologicalSpace E] [Module 𝕜 E]
  [ContinuousConstSMul 𝕜 E] [T2Space E]

/-- The periodization of `e • f` for a `T`-periodic scalar function `e` is `e` times the
periodization of `f`. -/
theorem periodize_smul_of_periodic {T : ℝ} {e : ℝ → 𝕜} (he : Function.Periodic e T)
    (f : ℝ → E) : periodize T (fun y ↦ e y • f y) = fun x ↦ e x • periodize T f x := by
  funext x
  rw [periodize_def, periodize_def, ← tsum_const_smul'']
  exact tsum_congr fun r ↦ by rw [he.int_mul r x]

/-- The periodization commutes with multiplication by a constant scalar. -/
theorem periodize_const_smul (T : ℝ) (c : 𝕜) (f : ℝ → E) :
    periodize T (c • f) = c • periodize T f :=
  periodize_smul_of_periodic (fun _ ↦ rfl) f

end Smul

section Integral

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Unfolding over the period intervals.** For `T > 0` and an integrable `g`, the integrals over
`[0, T]` of the translates `x ↦ g (x + r * T)` sum to the integral of `g` over `ℝ`. This is the
period-`T` version of Mathlib's `MeasureTheory.Integrable.hasSum_intervalIntegral_comp_add_int`. -/
theorem _root_.MeasureTheory.Integrable.hasSum_intervalIntegral_comp_add_mul {g : ℝ → F}
    (hg : Integrable g) {T : ℝ} (hT : 0 < T) :
    HasSum (fun r : ℤ ↦ ∫ x in 0..T, g (x + r * T)) (∫ x, g x) := by
  -- apply the period-`1` version to the rescaled function `x ↦ T • g (T * x)`
  have h := ((hg.comp_mul_left' hT.ne').smul T).hasSum_intervalIntegral_comp_add_int
  simp only [Pi.smul_apply, integral_smul, Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.2 hT), smul_smul, mul_inv_cancel₀ hT.ne', one_smul,
    intervalIntegral.integral_smul, mul_add] at h
  refine h.congr_fun fun r ↦ ?_
  rw [intervalIntegral.smul_integral_comp_mul_left (fun x ↦ g (x + T * r)), mul_zero, mul_one]
  simp only [mul_comm T]

/-- **The unfolding identity.** For `T > 0` and an integrable `g`, the integral of the
`T`-periodization of `g` over one period `[0, T]` is the integral of `g` over `ℝ`. -/
theorem intervalIntegral_periodize {g : ℝ → F} (hg : Integrable g) {T : ℝ} (hT : 0 < T) :
    ∫ x in 0..T, periodize T g x = ∫ x, g x := by
  simp only [periodize_def]
  rw [intervalIntegral.integral_of_le hT.le, ← integral_tsum_of_summable_integral_norm,
    ← (hg.hasSum_intervalIntegral_comp_add_mul hT).tsum_eq]
  · exact tsum_congr fun r ↦ (intervalIntegral.integral_of_le hT.le).symm
  · exact fun r ↦ (hg.comp_add_right (r * T)).integrableOn
  · exact (hg.norm.hasSum_intervalIntegral_comp_add_mul hT).summable.congr fun r ↦
      intervalIntegral.integral_of_le hT.le

end Integral

section FourierCoeff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Fourier coefficients of a periodization.** For `T > 0` and an integrable `f`, the `k`-th
Fourier coefficient on `[0, T]` of the `T`-periodization of `f` is `T⁻¹ • 𝓕 f (k / T)`. -/
theorem fourierCoeffOn_periodize {f : ℝ → E} (hf : Integrable f) {T : ℝ} (hT : 0 < T) (k : ℤ) :
    AddCircle.fourierCoeffOn hT (periodize T f) k = T⁻¹ • 𝓕 f (k / T) := by
  set e : ℝ → ℂ := fun x ↦ cexp (↑(-2 * Real.pi * x * (k / T)) * I)
  have hper : Function.Periodic e T := fun x ↦ by
    have : (↑(-2 * Real.pi * (x + T) * (k / T)) * I : ℂ) =
        ↑(-2 * Real.pi * x * (k / T)) * I + (-k : ℤ) * (2 * Real.pi * I) := by
      push_cast
      field_simp
      ring
    simp only [e, this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hg : Integrable fun x ↦ e x • f x := by
    refine hf.bdd_smul 1 (by fun_prop) (.of_forall fun x ↦ ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [AddCircle.fourierCoeffOn_eq_integral, Real.fourier_real_eq_integral_exp_smul, sub_zero,
    one_div, ← intervalIntegral_periodize hg hT]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [periodize_smul_of_periodic hper, AddCircle.fourier_coe_apply]
  simp only [e]
  congr 2
  push_cast
  ring

end FourierCoeff

end TauCeti
