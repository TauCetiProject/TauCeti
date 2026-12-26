/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Moments.ComplexMGF
import TauCeti.Probability.PointProcess.Poisson.ComplexMGF
import TauCeti.Probability.PointProcess.Poisson.Dichotomy
import TauCeti.Probability.PointProcess.Poisson.Intensity

/-!
# The characteristic functional of a Poisson random measure

Let `N` be a Poisson random measure with intensity `Λ` on a measurable space `X`, and let
`f : X → ℝ` satisfy `∫ min (|f|, 1) dΛ < ∞`, which is exactly the condition for `f` to be almost
surely integrable against `N`. Then

`𝔼 exp (i ∫ f dN) = exp (∫ (exp (i f) - 1) dΛ)`.

No σ-finiteness of `Λ` is assumed, and `f` need only be almost everywhere strongly measurable for
`Λ`. The condition cannot be weakened to integrability of `exp (i f) - 1`: for `f = 2 π` on a set of
infinite intensity the right-hand side does not see the set, while `f` is almost surely not
integrable against `N`.

For `f` integrable against `Λ` the mean `∫ f dΛ` of `∫ f dN` can be subtracted, which gives the
compensated form

`𝔼 exp (i (∫ f dN - ∫ f dΛ)) = exp (∫ (exp (i f) - 1 - i f) dΛ)`.

## Main results

* `TauCeti.Probability.integrable_cexp_I_mul_sub_one`: `exp (i f) - 1` is integrable when
  `∫ min (|f|, 1) dΛ < ∞`.
* `TauCeti.Probability.IsPoissonRandomMeasure.integral_cexp_integral`: the characteristic
  functional.
* `TauCeti.Probability.IsPoissonRandomMeasure.charFun_map_integral`: the characteristic function of
  the law of `∫ f dN`.
* `TauCeti.Probability.IsPoissonRandomMeasure.integral_cexp_integral_sub_integral`: the
  compensated form, for `f` integrable against `Λ`.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Theorem 3.9 (the nonnegative analogue, the Laplace functional) and Chapter 12.
* For a measurable `f`, the characteristic functional is formalized as `charFun_integral_eq` in
  PaperLib, file `PaperLib/Probability/PointProcess/KingmanCharacteristic.lean` of
  `google-deepmind/formal-papers`, released under the Apache 2.0 license.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Complex
open scoped ENNReal Topology

namespace TauCeti.Probability

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} {f : X → ℝ}

private theorem norm_cexp_I_mul_sub_one_le_two_mul_min (y : ℝ) :
    ‖cexp (I * y) - 1‖ ≤ 2 * min ‖y‖ 1 := by
  rcases le_total ‖y‖ 1 with hy | hy
  · rw [min_eq_left hy]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by linarith [norm_nonneg y])
  · rw [min_eq_right hy]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [mul_comm I, norm_exp_ofReal_mul_I, norm_one]
    norm_num

private theorem integrable_min_norm_one (hf : AEStronglyMeasurable f Λ)
    (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂Λ < ∞) : Integrable (fun x ↦ min ‖f x‖ 1) Λ := by
  refine ⟨hf.norm.inf aestronglyMeasurable_const, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ by positivity)]
  simpa only [ENNReal.ofReal_min, ofReal_norm, ENNReal.ofReal_one] using hfin

/-- If `∫ min (|f|, 1) dΛ` is finite, then `exp (i f) - 1` is integrable against `Λ`. -/
theorem integrable_cexp_I_mul_sub_one (hf : AEStronglyMeasurable f Λ)
    (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂Λ < ∞) : Integrable (fun x ↦ cexp (I * f x) - 1) Λ :=
  ((integrable_min_norm_one hf hfin).const_mul 2).mono'
    ((by fun_prop : Continuous fun y : ℝ ↦ cexp (I * y) - 1).comp_aestronglyMeasurable hf)
    (.of_forall fun x ↦ norm_cexp_I_mul_sub_one_le_two_mul_min (f x))

/-- The function `f` where `1 / (k + 1) ≤ |f| ≤ k + 1`, and zero elsewhere. -/
private noncomputable def window (f : X → ℝ) (k : ℕ) : X → ℝ :=
  {x | ((k : ℝ) + 1)⁻¹ ≤ ‖f x‖ ∧ ‖f x‖ ≤ k + 1}.indicator f

private theorem measurable_window (hf : Measurable f) (k : ℕ) : Measurable (window f k) :=
  hf.indicator ((measurableSet_le measurable_const hf.norm).inter
    (measurableSet_le hf.norm measurable_const))

omit [MeasurableSpace X] in
private theorem norm_window_le (f : X → ℝ) (k : ℕ) (x : X) : ‖window f k x‖ ≤ ‖f x‖ :=
  norm_indicator_le_norm_self _ _

omit [MeasurableSpace X] in
private theorem abs_window_le (f : X → ℝ) (k : ℕ) (x : X) : |window f k x| ≤ k + 1 := by
  rw [window, Set.indicator_apply]
  split_ifs with hx
  · exact hx.2
  · rw [abs_zero]
    positivity

private theorem measure_support_window_lt_top (hf : Measurable f)
    (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂Λ < ∞) (k : ℕ) : Λ (support (window f k)) < ∞ := by
  set ε : ℝ≥0∞ := ((k : ℝ≥0∞) + 1)⁻¹
  have hε : ε ≠ 0 := ENNReal.inv_ne_zero.mpr (by finiteness)
  have hsub : support (window f k) ⊆ {x | ε ≤ min ‖f x‖ₑ 1} := by
    intro x hx
    have hx' := (Set.mem_of_indicator_ne_zero hx).1
    refine le_min ?_ (ENNReal.inv_le_one.mpr le_add_self)
    have h := ENNReal.ofReal_le_ofReal hx'
    rwa [ofReal_norm, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one] at h
  refine (measure_mono hsub).trans_lt ((meas_ge_le_lintegral_div
    (hf.eNorm.min measurable_const).aemeasurable hε (by simp [ε])).trans_lt ?_)
  exact ENNReal.div_lt_top hfin.ne hε

omit [MeasurableSpace X] in
private theorem tendsto_window (f : X → ℝ) (x : X) :
    Tendsto (fun k ↦ window f k x) atTop (𝓝 (f x)) := by
  rcases eq_or_ne (f x) 0 with hx | hx
  · have h (k : ℕ) : window f k x = 0 := by simp [window, Set.indicator_apply, hx]
    simp [h, hx]
  · refine tendsto_const_nhds.congr' ?_
    have h₁ : ∀ᶠ k : ℕ in atTop, ((k : ℝ) + 1)⁻¹ < ‖f x‖ := by
      simpa only [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (norm_pos_iff.mpr hx)
    filter_upwards [h₁, tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖f x‖] with k hk₁ hk₂
    exact (Set.indicator_of_mem (⟨hk₁.le, hk₂.trans (by linarith)⟩ : x ∈ {x | _ ∧ _}) f).symm

/-- The characteristic functional for a measurable integrand. -/
private theorem IsPoissonRandomMeasure.integral_cexp_integral_of_measurable
    (h : IsPoissonRandomMeasure P N Λ) (hf : Measurable f)
    (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂Λ < ∞) :
    ∫ ω, cexp (I * ∫ x, f x ∂N ω) ∂P = cexp (∫ x, (cexp (I * f x) - 1) ∂Λ) := by
  have := h.isProbabilityMeasure
  have hcont : Continuous fun y : ℝ ↦ cexp (I * y) := by fun_prop
  have hformula (k : ℕ) := h.complexMGF_integral (measurable_window hf k) (abs_window_le f k)
    (measure_support_window_lt_top hf hfin k) I
  -- The sample side converges because `f` is almost surely integrable against `N`.
  have hleft : Tendsto (fun k ↦ ∫ ω, cexp (I * ∫ x, window f k x ∂N ω) ∂P) atTop
      (𝓝 (∫ ω, cexp (I * ∫ x, f x ∂N ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun k ↦ ?_)
      (integrable_const 1) (fun k ↦ .of_forall fun ω ↦ ?_) ?_
    · exact hcont.comp_aestronglyMeasurable ((measurable_window hf k).stronglyMeasurable
        |>.integral_kernel (κ := ⟨N, h.measurable⟩)).aestronglyMeasurable
    · rw [mul_comm, norm_exp_ofReal_mul_I]
    · filter_upwards [(h.integrable_dichotomy hf.aestronglyMeasurable).1 hfin] with ω hω
      exact (hcont.tendsto _).comp (tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
        (fun k ↦ (measurable_window hf k).aestronglyMeasurable) hω.norm
        (fun k ↦ .of_forall (norm_window_le f k)) (.of_forall (tendsto_window f)))
  -- The intensity side converges with the bound `2 min (|f|, 1)`.
  have hright : Tendsto (fun k ↦ ∫ x, (cexp (I * window f k x) - 1) ∂Λ) atTop
      (𝓝 (∫ x, (cexp (I * f x) - 1) ∂Λ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 2 * min ‖f x‖ 1) (fun k ↦ ?_)
      ((integrable_min_norm_one hf.aestronglyMeasurable hfin).const_mul 2)
      (fun k ↦ .of_forall fun x ↦ ?_)
      (.of_forall fun x ↦ ((hcont.sub continuous_const).tendsto _).comp (tendsto_window f x))
    · exact (hcont.sub continuous_const).comp_aestronglyMeasurable
        (measurable_window hf k).aestronglyMeasurable
    · refine (norm_cexp_I_mul_sub_one_le_two_mul_min _).trans ?_
      gcongr
      exact norm_window_le f k x
  exact tendsto_nhds_unique (hleft.congr hformula) ((continuous_exp.tendsto _).comp hright)

/-- **The characteristic functional.** For a Poisson random measure `N` with intensity `Λ` and
`f` with `∫ min (|f|, 1) dΛ < ∞`, `𝔼 exp (i ∫ f dN) = exp (∫ (exp (i f) - 1) dΛ)`. No σ-finiteness
of `Λ` is needed. -/
theorem IsPoissonRandomMeasure.integral_cexp_integral (h : IsPoissonRandomMeasure P N Λ)
    (hf : AEStronglyMeasurable f Λ) (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂Λ < ∞) :
    ∫ ω, cexp (I * ∫ x, f x ∂N ω) ∂P = cexp (∫ x, (cexp (I * f x) - 1) ∂Λ) := by
  obtain ⟨g, hg, hfg⟩ := hf
  have hgfin : ∫⁻ x, min ‖g x‖ₑ 1 ∂Λ < ∞ :=
    (lintegral_congr_ae (hfg.mono fun x hx ↦ by simp only [hx])).symm.trans_lt hfin
  rw [integral_congr_ae (hfg.mono fun x hx ↦ by simp only [hx] :
      (fun x ↦ cexp (I * f x) - 1) =ᵐ[Λ] fun x ↦ cexp (I * g x) - 1),
    ← h.integral_cexp_integral_of_measurable hg.measurable hgfin]
  exact integral_congr_ae ((h.ae_integral_eq_of_ae_eq hfg).mono fun ω hω ↦ by simp only [hω])

private theorem lintegral_min_enorm_const_mul_lt_top (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂Λ < ∞) (t : ℝ) :
    ∫⁻ x, min ‖t * f x‖ₑ 1 ∂Λ < ∞ := by
  refine (lintegral_mono fun x ↦ ?_).trans_lt
    ((lintegral_const_mul' (‖t‖ₑ + 1) _ (by finiteness)).trans_lt
      (ENNReal.mul_lt_top (by finiteness) hfin))
  rcases le_total ‖f x‖ₑ 1 with hx | hx
  · rw [min_eq_left hx, eNorm_mul]
    exact (min_le_left _ _).trans (by gcongr; exact le_self_add)
  · rw [min_eq_right hx, mul_one]
    exact (min_le_right _ _).trans le_add_self

/-- The characteristic function of the law of `∫ f dN`, for a Poisson random measure `N` with
intensity `Λ` and `f` with `∫ min (|f|, 1) dΛ < ∞`, is `t ↦ exp (∫ (exp (i t f) - 1) dΛ)`. -/
theorem IsPoissonRandomMeasure.charFun_map_integral (h : IsPoissonRandomMeasure P N Λ)
    (hf : AEStronglyMeasurable f Λ) (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂Λ < ∞) (t : ℝ) :
    charFun (P.map fun ω ↦ ∫ x, f x ∂N ω) t = cexp (∫ x, (cexp (t * f x * I) - 1) ∂Λ) := by
  obtain ⟨g, hg, hfg⟩ := id hf
  have hm : AEMeasurable (fun ω ↦ ∫ x, f x ∂N ω) P :=
    ((hg.integral_kernel (κ := ⟨N, h.measurable⟩)).aestronglyMeasurable.congr
      (h.ae_integral_eq_of_ae_eq hfg).symm).aemeasurable
  have key := h.integral_cexp_integral (hf.const_mul t)
    (lintegral_min_enorm_const_mul_lt_top hfin t)
  simp only [integral_const_mul, ofReal_mul] at key
  rw [← complexMGF_mul_I hm, complexMGF]
  simpa only [mul_comm _ I, mul_assoc] using key

/-- **The compensated characteristic functional.** For a Poisson random measure `N` with
intensity `Λ` and `f` integrable against `Λ`,
`𝔼 exp (i (∫ f dN - ∫ f dΛ)) = exp (∫ (exp (i f) - 1 - i f) dΛ)`. -/
theorem IsPoissonRandomMeasure.integral_cexp_integral_sub_integral
    (h : IsPoissonRandomMeasure P N Λ) (hf : Integrable f Λ) :
    ∫ ω, cexp (I * ((∫ x, f x ∂N ω) - ∫ x, f x ∂Λ : ℝ)) ∂P =
      cexp (∫ x, (cexp (I * f x) - 1 - I * f x) ∂Λ) := by
  have hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂Λ < ∞ :=
    (lintegral_mono fun x ↦ min_le_left _ _).trans_lt hf.hasFiniteIntegral
  have hint : Integrable (fun x ↦ I * (f x : ℂ)) Λ := hf.ofReal.const_mul I
  rw [integral_sub (integrable_cexp_I_mul_sub_one hf.1 hfin) hint,
    integral_const_mul, integral_complex_ofReal, Complex.exp_sub,
    ← h.integral_cexp_integral hf.1 hfin, ← integral_div]
  simp only [ofReal_sub, mul_sub, Complex.exp_sub]

end TauCeti.Probability
