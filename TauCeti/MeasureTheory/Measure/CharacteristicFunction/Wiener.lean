/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Wiener's lemma on the line

For a finite measure `σ` on `ℝ` with characteristic function `charFun σ t = ∫ exp(itξ) dσ(ξ)`,
the time averages of `|charFun σ t|²` converge to the sum of the squared masses of the atoms of
`σ` (`TauCeti.tendsto_average_norm_charFun_sq`, **Wiener's lemma**):

`T⁻¹ ∫₀ᵀ |charFun σ t|² dt → ∑' ξ, σ({ξ})²` as `T → ∞`.

More generally, for two finite measures `μ` and `ν` the averages of
`charFun μ t * conj (charFun ν t)` converge to the common-atom sum `∑' ξ, μ({ξ}) ν({ξ})`
(`TauCeti.tendsto_average_charFun_mul_conj`). In particular `σ` has no atoms exactly when the
averages of `|charFun σ t|²` tend to `0` (`TauCeti.tendsto_average_norm_charFun_sq_zero_iff`).
This is the criterion through which weak mixing of a measure-preserving flow is read off the
spectral measures of its Koopman group.

Comparing `|charFun σ|` with other moduli bounds the atoms. A lower bound
`0 ≤ c ≤ |charFun σ t|` for every `t` gives `c² ≤ ∑' ξ, σ({ξ})²`
(`TauCeti.sq_le_tsum_measureReal_singleton_sq_of_le_norm_charFun`). An upper bound by the modulus
`exp (Re (charFun ρ t) - ρ(ℝ))` of a compound Poisson characteristic function, with `ρ` finite,
gives `∑' ξ, σ({ξ})² ≤ exp (-ρ(ℝ)) + 4 / ρ(ℝ)² * ∑' ξ, ρ({ξ})²`
(`TauCeti.tsum_measureReal_singleton_sq_le_of_norm_charFun_le`). These decide whether an
infinitely divisible law has atoms.

Three ingredients are of independent use.

* The twisted averages of a characteristic function recover its atoms
  (`TauCeti.tendsto_average_cexp_mul_charFun`): for every frequency `a`,
  `T⁻¹ ∫₀ᵀ exp(-iat) charFun ρ t dt → ρ({a})`. By Fubini the average is the integral against
  `ρ` of the kernel `T⁻¹ ∫₀ᵀ exp(it(ξ - a)) dt`, which is bounded by `1` and tends to the
  indicator of `{a}`. Hence a bound `‖charFun ρ t‖ ≤ b` for all large `t` bounds every atom by `b`
  (`TauCeti.measureReal_singleton_le_of_eventually_norm_charFun_le`).
* For a finite measure and a real function `g`, the averages `T⁻¹ ∫₀ᵀ exp(it g(x)) dt` converge
  in mean square to the indicator of the zero set of `g`
  (`TauCeti.tendsto_integral_norm_sq_average_cexp_sub_indicator`). This is the convergence of time
  averages of a stationary process in its spectral representation.
* The squared modulus `charFun σ t * conj (charFun σ t)` is the characteristic function of the
  law of `ξ - η` under `σ ⊗ σ` (`TauCeti.charFun_map_sub_prod`,
  `MeasureTheory.Measure.charFun_map_sub_prod_self`), whose mass at `0` is the mass
  `∑' ξ, σ({ξ})²` of the diagonal.

## References

* N. Wiener, *The Fourier Integral and Certain of Its Applications*, Cambridge University Press
  (1933).

* M. Hochman, *Notes on ergodic theory* (2012), Proposition 6.6.3, for the analogue on the circle.
* Y. Katznelson, *An Introduction to Harmonic Analysis*, 3rd ed., Cambridge University Press
  (2004), Chapter I, §7, for Wiener's theorem on the Fourier–Stieltjes coefficients of a measure
  on the circle.
-/

public section

open Complex Filter MeasureTheory Topology Set
open scoped RealInnerProductSpace ComplexConjugate

namespace TauCeti

/-- **Mean-square convergence of averaged phases.** For a finite measure `μ` and a real function
`g`, the averages `T⁻¹ ∫₀ᵀ exp(it g(x)) dt` converge in `L²(μ)`, as `T → ∞`, to the indicator of
the zero set of `g`. -/
theorem tendsto_integral_norm_sq_average_cexp_sub_indicator {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {g : α → ℝ} (hg : AEMeasurable g μ) :
    Tendsto (fun T : ℝ ↦ ∫ x, ‖(T : ℂ)⁻¹ * (∫ t in (0 : ℝ)..T, cexp (↑(t * g x) * I)) -
      ({0} : Set ℝ).indicator 1 (g x)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _, (0 : ℝ) ∂μ) by rw [integral_zero]]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 + 1) ^ 2)
    (Eventually.of_forall fun T ↦ ?_) ?_ (integrable_const _) (ae_of_all _ fun x ↦ ?_)
  · have hcont : Continuous fun u : ℝ ↦ (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, cexp (↑(t * u) * I) :=
      continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 T)
    exact ((hcont.measurable.sub (measurable_one.indicator
      (measurableSet_singleton 0))).norm.pow_const 2).comp_aemeasurable hg |>.aestronglyMeasurable
  · refine Eventually.of_forall fun T ↦ ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    refine (norm_sub_le _ _).trans (add_le_add (norm_average_integral_cexp_le_one _ T) ?_)
    exact (norm_indicator_le_norm_self _ _).trans_eq (by simp)
  · simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using
      ((tendsto_average_integral_cexp (g x)).sub_const
        (({0} : Set ℝ).indicator (1 : ℝ → ℂ) (g x))).norm.pow 2

/-- **Atoms from twisted averages of a characteristic function.** For a finite measure `ρ` on `ℝ`
and a frequency `a`, the averages `T⁻¹ ∫₀ᵀ exp(-iat) charFun ρ t dt` converge to the mass
`ρ({a})` as `T → ∞`. -/
theorem tendsto_average_cexp_mul_charFun (ρ : Measure ℝ) [IsFiniteMeasure ρ] (a : ℝ) :
    Tendsto (fun T : ℝ ↦ (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, cexp (-(a * t) * I) * charFun ρ t)
      atTop (𝓝 (ρ.real {a} : ℂ)) := by
  -- By Fubini, the average is the integral against `ρ` of the averaged kernel at `ξ - a`.
  have hcont : Continuous fun p : ℝ × ℝ ↦ cexp (↑(p.1 * (p.2 - a)) * I) := by fun_prop
  have hswap (T : ℝ) : (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, cexp (-(a * t) * I) * charFun ρ t =
      ∫ ξ, (T : ℂ)⁻¹ * (∫ t in (0 : ℝ)..T, cexp (↑(t * (ξ - a)) * I)) ∂ρ := by
    have : IsFiniteMeasure (volume.restrict (uIoc 0 T)) := by
      rw [uIoc]; infer_instance
    have hint : Integrable (Function.uncurry fun t ξ : ℝ ↦ cexp (↑(t * (ξ - a)) * I))
        ((volume.restrict (uIoc 0 T)).prod ρ) :=
      (integrable_const (1 : ℝ)).mono hcont.aestronglyMeasurable
        (ae_of_all _ fun p ↦ by rw [norm_one]; exact (norm_exp_ofReal_mul_I _).le)
    rw [integral_const_mul]
    congr 1
    refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans
      (intervalIntegral_integral_swap hint)
    rw [charFun_apply_real, ← integral_const_mul]
    congr 1 with ξ
    rw [← exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hswap]
  have hlim : ∫ ξ, ({0} : Set ℝ).indicator (1 : ℝ → ℂ) (ξ - a) ∂ρ = ρ.real {a} := by
    have : (fun ξ ↦ ({0} : Set ℝ).indicator (1 : ℝ → ℂ) (ξ - a)) =
        ({a} : Set ℝ).indicator fun _ ↦ 1 := by
      ext ξ
      simp [indicator_apply, sub_eq_zero]
    rw [this, integral_indicator_const _ (measurableSet_singleton a), real_smul, mul_one]
  rw [← hlim]
  refine tendsto_integral_filter_of_dominated_convergence (μ := ρ) (fun _ ↦ 1) ?_ ?_
    (integrable_const 1) (ae_of_all _ fun ξ ↦ tendsto_average_integral_cexp (ξ - a))
  · exact Eventually.of_forall fun T ↦ (continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun ξ t ↦ cexp (↑(t * (ξ - a)) * I)) (by fun_prop) 0 T)).aestronglyMeasurable
  · exact Eventually.of_forall fun T ↦ ae_of_all _ fun ξ ↦ norm_average_integral_cexp_le_one _ T

/-- **An eventual bound on the characteristic function bounds the atoms.** If the characteristic
function of a finite measure `ρ` on `ℝ` satisfies `‖charFun ρ t‖ ≤ b` for all large `t`, then every
atom of `ρ` has mass at most `b`. -/
theorem measureReal_singleton_le_of_eventually_norm_charFun_le (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {b : ℝ} (h : ∀ᶠ t in atTop, ‖charFun ρ t‖ ≤ b) (a : ℝ) : ρ.real {a} ≤ b := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop 0))
  have hR0 : 0 ≤ R := (hR R le_rfl).2
  set g : ℝ → ℂ := fun t ↦ cexp (-(a * t) * I) * charFun ρ t
  have hg (t : ℝ) : ‖g t‖ = ‖charFun ρ t‖ := by
    rw [norm_mul, ← ofReal_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, one_mul]
  have hint (x y : ℝ) : IntervalIntegrable g volume x y :=
    intervalIntegrable_charFun.continuousOn_mul (by fun_prop)
  -- Split the average at `R`: the first part is `O(1 / T)`, the second at most `b`.
  have hbound : ∀ᶠ T : ℝ in atTop, ‖(T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, g t‖ ≤
      T⁻¹ * (ρ.real univ * R) + (1 - T⁻¹ * R) * b := by
    filter_upwards [eventually_ge_atTop R, eventually_gt_atTop 0] with T hT hT0
    have h1 : ‖∫ t in (0 : ℝ)..R, g t‖ ≤ ρ.real univ * R := by
      simpa [abs_of_nonneg hR0] using intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := R) fun t _ ↦ (hg t).trans_le (norm_charFun_le t)
    have h2 : ‖∫ t in R..T, g t‖ ≤ b * (T - R) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
        (hg t).trans_le (hR t ?_).1).trans_eq (by rw [abs_of_nonneg (sub_nonneg.2 hT)])
      rw [uIoc_of_le hT] at ht
      exact ht.1.le
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 R) (hint R T), norm_mul,
      norm_inv, norm_real, Real.norm_of_nonneg hT0.le]
    calc T⁻¹ * ‖(∫ t in (0 : ℝ)..R, g t) + ∫ t in R..T, g t‖
        ≤ T⁻¹ * (ρ.real univ * R + b * (T - R)) := by
          gcongr
          exact (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = T⁻¹ * (ρ.real univ * R) + (1 - T⁻¹ * R) * b := by field_simp
  have hlim : Tendsto (fun T : ℝ ↦ T⁻¹ * (ρ.real univ * R) + (1 - T⁻¹ * R) * b) atTop (𝓝 b) := by
    simpa using (tendsto_inv_atTop_zero.mul_const (ρ.real univ * R)).add
      (((tendsto_inv_atTop_zero.mul_const R).const_sub 1).mul_const b)
  have hle := le_of_tendsto_of_tendsto (tendsto_average_cexp_mul_charFun ρ a).norm hlim hbound
  rwa [norm_real, Real.norm_of_nonneg measureReal_nonneg] at hle

/-- The characteristic function of the law of `x - y` under `μ ⊗ ν` is
`charFun μ t * conj (charFun ν t)`. For `ν = μ` see
`MeasureTheory.Measure.charFun_map_sub_prod_self`. -/
theorem charFun_map_sub_prod {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSub₂ E]
    (μ ν : Measure E) [SFinite μ] [SFinite ν] (t : E) :
    charFun ((μ.prod ν).map fun p ↦ p.1 - p.2) t = charFun μ t * conj (charFun ν t) := by
  rw [← charFun_neg, charFun_apply,
    integral_map measurable_sub.aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable]
  simp_rw [charFun_apply, ← integral_prod_mul, inner_sub_left, inner_neg_right, ← exp_add]
  congr 1 with p
  push_cast
  ring_nf

/-- The characteristic function of the law of `x - y` under `μ ⊗ μ` is the squared modulus of the
characteristic function of `μ`. -/
theorem _root_.MeasureTheory.Measure.charFun_map_sub_prod_self {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSub₂ E] (μ : Measure E) (t : E) :
    charFun ((μ.prod μ).map fun p ↦ p.1 - p.2) t = (‖charFun μ t‖ : ℂ) ^ 2 := by
  by_cases hμ : SFinite μ
  · rw [charFun_map_sub_prod, mul_conj']
  · simp [Measure.prod_eq_zero_of_not_sfinite hμ,
      charFun_of_not_isFiniteMeasure fun _ : IsFiniteMeasure μ ↦ hμ inferInstance]

/-- **Bilinear Wiener lemma** on the line: for finite measures `μ` and `ν` on `ℝ`, the time
averages `T⁻¹ ∫₀ᵀ charFun μ t * conj (charFun ν t) dt` converge, as `T → ∞`, to the common-atom
sum `∑' ξ, μ({ξ}) ν({ξ})`. -/
theorem tendsto_average_charFun_mul_conj (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    Tendsto (fun T : ℝ ↦ (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, charFun μ t * conj (charFun ν t))
      atTop (𝓝 ((∑' ξ : ℝ, μ.real {ξ} * ν.real {ξ} : ℝ) : ℂ)) := by
  set ρ := (μ.prod ν).map fun p : ℝ × ℝ ↦ p.1 - p.2
  -- `ρ` gives the point `0`, that is the diagonal of `μ ⊗ ν`, the mass `∑' ξ, μ({ξ}) ν({ξ})`.
  have hρ : ρ.real {0} = ∑' ξ : ℝ, μ.real {ξ} * ν.real {ξ} := by
    rw [map_measureReal_apply measurable_sub (measurableSet_singleton 0)]
    have hpre : (fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' {0} = diagonal ℝ := by
      ext ⟨x, y⟩
      simp [sub_eq_zero]
    rw [hpre, Measure.prod_real_diagonal]
  rw [← hρ]
  refine (tendsto_average_cexp_mul_charFun ρ 0).congr fun T ↦ ?_
  simp only [ofReal_zero, zero_mul, neg_zero, exp_zero, one_mul]
  simp_rw [ρ, charFun_map_sub_prod]

/-- **Wiener's lemma** on the line: for a finite measure `σ` on `ℝ`, the time averages
`T⁻¹ ∫₀ᵀ |charFun σ t|² dt` of the squared modulus of its characteristic function converge, as
`T → ∞`, to the sum `∑' ξ, σ({ξ})²` of the squared masses of its atoms. All but countably many
terms of the sum vanish. -/
theorem tendsto_average_norm_charFun_sq (σ : Measure ℝ) [IsFiniteMeasure σ] :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ‖charFun σ t‖ ^ 2)
      atTop (𝓝 (∑' ξ : ℝ, σ.real {ξ} ^ 2)) := by
  have h := (continuous_re.tendsto _).comp (tendsto_average_charFun_mul_conj σ σ)
  simp_rw [ofReal_re, ← sq] at h
  refine h.congr fun T ↦ ?_
  simp_rw [Function.comp_apply, mul_conj', ← ofReal_pow, intervalIntegral.integral_ofReal,
    ← ofReal_inv, ← ofReal_mul, ofReal_re]

/-- For a finite measure `σ` on `ℝ`, the time averages `T⁻¹ ∫₀ᵀ |charFun σ t|² dt` tend to `0` as
`T → ∞` if and only if `σ` has no atoms. -/
theorem tendsto_average_norm_charFun_sq_zero_iff (σ : Measure ℝ) [IsFiniteMeasure σ] :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ‖charFun σ t‖ ^ 2) atTop (𝓝 0) ↔
      ∀ ξ : ℝ, σ {ξ} = 0 := by
  rw [← Measure.tsum_measureReal_singleton_sq_eq_zero_iff]
  exact ⟨tendsto_nhds_unique (tendsto_average_norm_charFun_sq σ),
    fun h ↦ h ▸ tendsto_average_norm_charFun_sq σ⟩

/-- **A lower bound on the characteristic function forces atoms.** If `c ≤ ‖charFun μ t‖` for every
`t`, with `0 ≤ c`, then the squared atoms of the measure `μ` on `ℝ` sum to at least `c²`. -/
theorem sq_le_tsum_measureReal_singleton_sq_of_le_norm_charFun (μ : Measure ℝ) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ t, c ≤ ‖charFun μ t‖) : c ^ 2 ≤ ∑' x : ℝ, μ.real {x} ^ 2 := by
  -- For an infinite measure the characteristic function vanishes, which forces `c = 0`.
  by_cases hμ : IsFiniteMeasure μ
  swap
  · have h0 := h 0
    rw [charFun_of_not_isFiniteMeasure hμ, Pi.zero_apply, norm_zero] at h0
    have hc0 : c = 0 := le_antisymm h0 hc
    simpa [hc0] using tsum_nonneg fun x : ℝ ↦ sq_nonneg (μ.real {x})
  refine ge_of_tendsto (tendsto_average_norm_charFun_sq μ) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hint : ∫ _ in (0 : ℝ)..T, c ^ 2 ≤ ∫ t in (0 : ℝ)..T, ‖charFun μ t‖ ^ 2 :=
    intervalIntegral.integral_mono_on hT.le intervalIntegrable_const
      ((by fun_prop : Continuous fun t ↦ ‖charFun μ t‖ ^ 2).intervalIntegrable 0 T)
      fun t _ ↦ pow_le_pow_left₀ hc (h t) 2
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
  rw [le_inv_mul_iff₀ hT]
  linarith

/-- If `|r| ≤ M`, then `exp (2 (r - M)) ≤ exp (-M) + 4 r² / M²`. -/
private theorem exp_two_mul_sub_le {r M : ℝ} (h : |r| ≤ M) :
    Real.exp (2 * (r - M)) ≤ Real.exp (-M) + 4 / M ^ 2 * r ^ 2 := by
  -- Either `r ≤ M / 2`, or `r > M / 2` and then the second term is at least `1`.
  rcases le_or_gt r (M / 2) with hle | hgt
  · exact (Real.exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_right (by positivity))
  · have hM : 0 < M := by linarith [le_abs_self r]
    have h1 : 1 ≤ 4 / M ^ 2 * r ^ 2 := by
      rw [div_mul_eq_mul_div, one_le_div (by positivity)]
      nlinarith
    calc Real.exp (2 * (r - M)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [le_abs_self r])
      _ ≤ _ := h1.trans (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- **Atoms under a compound Poisson bound.** Let `μ` be a finite measure and `ρ` a measure on `ℝ`
such that `‖charFun μ t‖ ≤ exp (Re (charFun ρ t) - ρ(ℝ))` for every `t`; for finite `ρ` the right
side is the modulus of the characteristic function of the compound Poisson law with jump measure
`ρ`. Then the squared atoms of `μ` satisfy
`∑' x, μ({x})² ≤ exp (-ρ(ℝ)) + 4 / ρ(ℝ)² * ∑' x, ρ({x})²`.

If `ρ(ℝ)` is large while the atoms of `ρ` are small, the right side is small; this is how an
infinite Lévy measure makes an infinitely divisible law diffuse. -/
theorem tsum_measureReal_singleton_sq_le_of_norm_charFun_le (μ ρ : Measure ℝ) [IsFiniteMeasure μ]
    (h : ∀ t, ‖charFun μ t‖ ≤ Real.exp ((charFun ρ t).re - ρ.real univ)) :
    ∑' x : ℝ, μ.real {x} ^ 2 ≤
      Real.exp (-ρ.real univ) + 4 / ρ.real univ ^ 2 * ∑' x : ℝ, ρ.real {x} ^ 2 := by
  set M := ρ.real univ
  -- Pointwise, `‖charFun μ t‖² ≤ exp (-M) + 4 / M² * ‖charFun ρ t‖²`.
  have hpt (t : ℝ) : ‖charFun μ t‖ ^ 2 ≤ Real.exp (-M) + 4 / M ^ 2 * ‖charFun ρ t‖ ^ 2 := by
    set r := (charFun ρ t).re
    have hrM : |r| ≤ M := (abs_re_le_norm _).trans (norm_charFun_le t)
    have hr : r ^ 2 ≤ ‖charFun ρ t‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_re_le_norm _) 2
    calc ‖charFun μ t‖ ^ 2 ≤ Real.exp (r - M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h t) 2
      _ = Real.exp (2 * (r - M)) := by rw [sq, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-M) + 4 / M ^ 2 * r ^ 2 := exp_two_mul_sub_le hrM
      _ ≤ _ := by gcongr
  -- Average the pointwise bound and pass to the limit with Wiener's lemma for `μ` and for `ρ`.
  -- When `M = 0` the `ρ`-term carries the factor `4 / 0 = 0`, and `ρ` may be infinite.
  have hρlim : Tendsto (fun T : ℝ ↦ Real.exp (-M) + 4 / M ^ 2 *
      (T⁻¹ * ∫ t in (0 : ℝ)..T, ‖charFun ρ t‖ ^ 2)) atTop
      (𝓝 (Real.exp (-M) + 4 / M ^ 2 * ∑' x : ℝ, ρ.real {x} ^ 2)) := by
    by_cases hM : M = 0
    · simp [hM]
    have : IsFiniteMeasure ρ :=
      ⟨lt_top_iff_ne_top.2 fun h ↦ hM (by simp [M, measureReal_def, h])⟩
    exact ((tendsto_average_norm_charFun_sq ρ).const_mul _).const_add _
  refine le_of_tendsto_of_tendsto (tendsto_average_norm_charFun_sq μ) hρlim ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hρint : IntervalIntegrable (fun t ↦ ‖charFun ρ t‖ ^ 2) volume 0 T :=
    (by fun_prop : Continuous fun t ↦ ‖charFun ρ t‖ ^ 2).intervalIntegrable 0 T
  have hint : ∫ t in (0 : ℝ)..T, ‖charFun μ t‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, (Real.exp (-M) + 4 / M ^ 2 * ‖charFun ρ t‖ ^ 2) :=
    intervalIntegral.integral_mono_on hT.le
      ((by fun_prop : Continuous fun t ↦ ‖charFun μ t‖ ^ 2).intervalIntegrable 0 T)
      (intervalIntegrable_const.add (hρint.const_mul _)) fun t _ ↦ hpt t
  rw [intervalIntegral.integral_add intervalIntegrable_const (hρint.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
    sub_zero] at hint
  calc T⁻¹ * ∫ t in (0 : ℝ)..T, ‖charFun μ t‖ ^ 2
      ≤ T⁻¹ * (T * Real.exp (-M) + 4 / M ^ 2 * ∫ t in (0 : ℝ)..T, ‖charFun ρ t‖ ^ 2) := by
        gcongr
    _ = Real.exp (-M) + 4 / M ^ 2 * (T⁻¹ * ∫ t in (0 : ℝ)..T, ‖charFun ρ t‖ ^ 2) := by
        field_simp

end TauCeti
