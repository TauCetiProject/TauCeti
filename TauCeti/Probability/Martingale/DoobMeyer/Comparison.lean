/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.Stieltjes.Doleans
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.Stieltjes.Convex
import TauCeti.Probability.Process.MonotoneAE

/-!
# Comparison of predictable increasing processes

Let `A` and `B` be processes with nondecreasing right-continuous paths such that `B - A` is
predictable. This file proves that `B - A` is almost surely nondecreasing if and only if the
expected increments of `A` are at most those of `B`, in the sense that
`E[1_F (A t - A s)] ≤ E[1_F (B t - B s)]` for all `s ≤ t` and all events `F` known at time `s`. This
last condition means that the Doléans measure of `A` is at most the one of `B` on the predictable
σ-algebra. It holds when `B - A` is a submartingale, so a predictable submartingale of this form has
almost surely nondecreasing paths.

Only the increments of `A` are assumed to be integrable, and no usual conditions are needed. The
time index is any linear order with a bottom element, a second-countable order topology and compact
closed intervals. It may have gaps, as `ℕ` does, and it may have a last element.

## Main results

* `MeasureTheory.IsStronglyPredictable.ae_monotone_sub_iff_trim_doleansMeasureOfMono_le`: the
  characterization by Doléans measures. One implication is
  `MeasureTheory.IsStronglyPredictable.ae_monotone_sub_of_trim_doleansMeasureOfMono_le`.
* `MeasureTheory.Submartingale.ae_monotone_of_isStronglyPredictable_sub`: a predictable
  submartingale `B - A` has almost surely nondecreasing paths.
* `MeasureTheory.Submartingale.ae_abs_sub_le_of_isStronglyPredictable`: if `B + C` and `B - C` are
  submartingales, for predictable processes `B` with nondecreasing paths and `C` of finite
  variation, then almost surely `|C t - C s| ≤ B t - B s` for all `s ≤ t`.

## Proof

Fix `a ≤ b`, write `N = B - A`, and let `f` be a nonnegative convex function of class `C¹` which
vanishes at `0`, is positive on `(0, ∞)` and has `0 ≤ f' ≤ 1`. By the convexity inequality for
Stieltjes measures (`ConvexOn.sub_le_setIntegral_deriv_stieltjesMeasureOfMono`),

`f (N a - N b) + ∫_{(a, b]} f' (N a - N s) dB(s) ≤ ∫_{(a, b]} f' (N a - N s) dA(s)`.

On `(a, b]` the integrand is a predictable process with values in `[0, 1]`. So the expectation of
the right side is finite, and by assumption it is at most the expectation of the second term of the
left side. Hence `E[f (N a - N b)] = 0`, that is, `N a ≤ N b` almost surely. Right-continuity then
gives this for all times simultaneously.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §18.
* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B*, North-Holland, 1982,
  Chapter VI.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology

namespace TauCeti

/-- A test function: a nonnegative convex function of class `C¹` which vanishes at `0`, is positive
on `(0, ∞)` and has a derivative with values in `[0, 1]`. -/
private lemma exists_convexOn_contDiff_deriv_mem_Icc :
    ∃ f : ℝ → ℝ, ConvexOn ℝ univ f ∧ ContDiff ℝ 1 f ∧ f 0 = 0 ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x, 0 < x → 0 < f x) ∧ ∀ x, deriv f x ∈ Icc 0 1 := by
  let φ : ℝ → ℝ := fun x ↦ min (max x 0) 1
  have hφ : Continuous φ := by fun_prop
  have hφ_mono : Monotone φ := fun x y hxy ↦ by dsimp only [φ]; gcongr
  have hderiv (x : ℝ) : HasDerivAt (fun x ↦ ∫ t in 0..x, φ t) (φ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable _ _)
      hφ.stronglyMeasurable.stronglyMeasurableAtFilter hφ.continuousAt
  have hdiff : Differentiable ℝ fun x ↦ ∫ t in 0..x, φ t := fun x ↦ (hderiv x).differentiableAt
  have hd : deriv (fun x ↦ ∫ t in 0..x, φ t) = φ := funext fun x ↦ (hderiv x).deriv
  refine ⟨fun x ↦ ∫ t in 0..x, φ t, Monotone.convexOn_univ_of_deriv hdiff (by rwa [hd]),
    contDiff_one_iff_deriv.2 ⟨hdiff, by rwa [hd]⟩, intervalIntegral.integral_same, fun x ↦ ?_,
    fun x hx ↦ ?_, fun x ↦ ?_⟩
  · rcases le_total 0 x with hx | hx
    · exact intervalIntegral.integral_nonneg hx fun t _ ↦ le_min (le_max_right _ _) zero_le_one
    · refine (intervalIntegral.integral_zero_ae (ae_of_all _ fun t ht ↦ ?_)).ge
      simp [φ, (uIoc_of_ge hx ▸ ht : t ∈ Ioc x 0).2]
  · exact intervalIntegral.intervalIntegral_pos_of_pos_on (hφ.intervalIntegrable _ _)
      (fun t ht ↦ lt_min (lt_max_of_lt_left ht.1) one_pos) hx
  · rw [hd]
    exact ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

/-- The convexity inequality for Stieltjes measures, for nonnegative integrals: the increment of a
convex function `f` along `(u - v) - (u - v) a`, plus the integral of `f'` for `dv`, is at most the
integral of `f'` for `du`. -/
private lemma ofReal_add_setLIntegral_deriv_le {ι : Type*} [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι] [MeasurableSpace ι]
    [BorelSpace ι] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ univ f) (hf' : ContDiff ℝ 1 f) (hf0 : f 0 = 0) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_mem : ∀ x, deriv f x ∈ Icc 0 1) {u v : ι → ℝ} (hu : Monotone u)
    (hu_rc : IsRightContinuous u) (hv : Monotone v) (hv_rc : IsRightContinuous v) {a b : ι}
    (hab : a ≤ b) :
    ENNReal.ofReal (f ((v - u) a - (v - u) b))
      + ∫⁻ t in Ioc a b, ENNReal.ofReal (deriv f ((v - u) a - (v - u) t)) ∂stieltjesMeasureOfMono v
      ≤ ∫⁻ t in Ioc a b, ENNReal.ofReal (deriv f ((v - u) a - (v - u) t))
          ∂stieltjesMeasureOfMono u := by
  have hm : Measurable fun t ↦ deriv f ((v - u) a - (v - u) t) :=
    hf'.continuous_deriv_one.measurable.comp ((hv.measurable.sub hu.measurable).const_sub _)
  have h_eq (w : ι → ℝ) : ∫⁻ t in Ioc a b, ENNReal.ofReal (deriv f ((v - u) a - (v - u) t))
        ∂stieltjesMeasureOfMono w
      = ENNReal.ofReal (∫ t in Ioc a b, deriv f ((v - u) a - (v - u) t)
        ∂stieltjesMeasureOfMono w) := by
    have : IsFiniteMeasure ((stieltjesMeasureOfMono w).restrict (Ioc a b)) :=
      isFiniteMeasure_restrict.2 (stieltjesMeasureOfMono_Ioc_ne_top _ _ _)
    refine (ofReal_integral_eq_lintegral_ofReal (.of_bound hm.aestronglyMeasurable 1
      (ae_of_all _ fun t ↦ ?_)) (ae_of_all _ fun t ↦ (hf_mem _).1)).symm
    rw [Real.norm_of_nonneg (hf_mem _).1]
    exact (hf_mem _).2
  have h := hf.sub_le_setIntegral_deriv_stieltjesMeasureOfMono hf' hu hu_rc
    (b := fun t ↦ v t - (v - u) a) (fun s t hst ↦ sub_le_sub_right (hv hst) _)
    (hv_rc.sub IsRightContinuous.const) hab
  have h_arg (t : ι) : u t - (v t - (v - u) a) = (v - u) a - (v - u) t := by
    simp only [Pi.sub_apply]; ring
  simp only [h_arg, sub_self, hf0, sub_zero, stieltjesMeasureOfMono_sub_const] at h
  rw [h_eq, h_eq, ← ENNReal.ofReal_add (hf_nonneg _) (integral_nonneg fun t ↦ (hf_mem _).1)]
  exact ENNReal.ofReal_le_ofReal (le_sub_iff_add_le.1 h)

end TauCeti

namespace MeasureTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι]
  {P : Measure Ω} {𝓕 : Filtration ι mΩ} {A B : ι → Ω → ℝ}

/-- The comparison at two fixed times `a ≤ b`: if the Doléans measure of `A` is at most the one of
`B` on the predictable σ-algebra and `B - A` is predictable, then almost surely the increment of `A`
on `(a, b]` is at most the increment of `B`. -/
private lemma IsStronglyPredictable.ae_sub_apply_le_of_trim_doleansMeasureOfMono_le
    [MeasurableSpace ι] [BorelSpace ι] [SFinite P] (hBA : IsStronglyPredictable 𝓕 (B - A))
    (hA : ∀ t, Measurable (A t)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hB : ∀ t, Measurable (B t)) (hB_mono : ∀ ω, Monotone (B · ω))
    (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (h : (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
      ≤ (P.doleansMeasureOfMono B).trim 𝓕.predictable_le_prod)
    {a b : ι} (hab : a ≤ b) (hint : Integrable (fun ω ↦ A b ω - A a ω) P) :
    ∀ᵐ ω ∂P, (B - A) a ω ≤ (B - A) b ω := by
  obtain ⟨f, hf, hf', hf0, hf_nonneg, hf_pos, hf_mem⟩ := exists_convexOn_contDiff_deriv_mem_Icc
  have hA_meas := measurable_stieltjesMeasureOfMono hA hA_mono hA_rc
  -- the integrand is equal on `(a, b] × Ω` to a predictable process
  let H (t : ι) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (deriv f ((B - A) a ω - (B - A) t ω))
  have hH : Measurable[𝓕.predictable]
      (Function.uncurry fun t ω ↦ (Ioc a b).indicator (H · ω) t) := by
    have h1 : Measurable[𝓕.predictable] fun p : ι × Ω ↦ ENNReal.ofReal
        (deriv f ((Ioi a).indicator (fun _ ↦ (B - A) a p.2) p.1 - (B - A) p.1 p.2)) :=
      ENNReal.measurable_ofReal.comp (hf'.continuous_deriv_one.measurable.comp
        ((𝓕.stronglyMeasurable_indicator_Ioi_predictable a (hBA.stronglyAdapted a)).sub
          hBA).measurable)
    convert h1.indicator (measurableSet_predictable_Ioc_prod a b .univ) using 1
    ext ⟨t, ω⟩
    by_cases ht : t ∈ Ioc a b
    · simp [H, ht, ht.1]
    · simp [ht]
  have hle := Measure.lintegral_lintegral_stieltjesMeasureOfMono_le_of_trim_le (P := P)
    𝓕.predictable_le_prod h hA_meas (measurable_stieltjesMeasureOfMono hB hB_mono hB_rc) hH
  simp only [lintegral_indicator measurableSet_Ioc] at hle
  -- the integral of the integrand for `dA` has finite expectation
  have hfin : ∫⁻ ω, ∫⁻ t in Ioc a b, H t ω ∂stieltjesMeasureOfMono (A · ω) ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top ((Measure.integrable_sub_iff_doleansMeasureOfMono_ne_top hA hA_mono
      hA_rc hab).1 hint) ?_
    rw [Measure.doleansMeasureOfMono_prod hA_meas measurableSet_Ioc .univ, setLIntegral_univ]
    refine lintegral_mono fun ω ↦ ?_
    rw [← setLIntegral_one]
    exact lintegral_mono fun t ↦ ENNReal.ofReal_le_one.2 (hf_mem _).2
  -- integrate the pathwise inequality
  have hpath : ∫⁻ ω, (ENNReal.ofReal (f ((B - A) a ω - (B - A) b ω))
        + ∫⁻ t in Ioc a b, H t ω ∂stieltjesMeasureOfMono (B · ω)) ∂P
      ≤ ∫⁻ ω, ∫⁻ t in Ioc a b, H t ω ∂stieltjesMeasureOfMono (A · ω) ∂P :=
    lintegral_mono fun ω ↦ ofReal_add_setLIntegral_deriv_le hf hf' hf0 hf_nonneg hf_mem
      (hA_mono ω) (hA_rc ω) (hB_mono ω) (hB_rc ω) hab
  have hf_meas : Measurable fun ω ↦ ENNReal.ofReal (f ((B - A) a ω - (B - A) b ω)) :=
    ENNReal.measurable_ofReal.comp (hf'.continuous.measurable.comp
      (((hB a).sub (hA a)).sub ((hB b).sub (hA b))))
  rw [lintegral_add_left hf_meas] at hpath
  have hzero : ∫⁻ ω, ENNReal.ofReal (f ((B - A) a ω - (B - A) b ω)) ∂P = 0 := by
    have hB_fin := ne_top_of_le_ne_top hfin (le_add_self.trans hpath)
    exact nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_right hB_fin
      ((hpath.trans hle).trans_eq (zero_add _).symm))
  filter_upwards [(lintegral_eq_zero_iff hf_meas).1 hzero] with ω hω
  by_contra! hlt
  exact (hf_pos _ (sub_pos.2 hlt)).not_ge (ENNReal.ofReal_eq_zero.1 hω)

/-- **Comparison of predictable increasing processes.** Let `A` and `B` have nondecreasing
right-continuous paths, let the increments `A t - A ⊥` be integrable, and let `B - A` be
predictable. If the Doléans measure of `A` is at most the one of `B` on the predictable σ-algebra,
then almost surely `B - A` is nondecreasing. -/
theorem IsStronglyPredictable.ae_monotone_sub_of_trim_doleansMeasureOfMono_le
    [MeasurableSpace ι] [BorelSpace ι] [SFinite P] (hBA : IsStronglyPredictable 𝓕 (B - A))
    (hA : ∀ t, Measurable (A t)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_int : ∀ t, Integrable (fun ω ↦ A t ω - A ⊥ ω) P)
    (hB : ∀ t, Measurable (B t)) (hB_mono : ∀ ω, Monotone (B · ω))
    (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (h : (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
      ≤ (P.doleansMeasureOfMono B).trim 𝓕.predictable_le_prod) :
    ∀ᵐ ω ∂P, Monotone ((B - A) · ω) :=
  Probability.ae_monotone_of_ae_le_of_isRightContinuous
    (fun s t hst ↦ hBA.ae_sub_apply_le_of_trim_doleansMeasureOfMono_le hA hA_mono hA_rc hB hB_mono
      hB_rc h hst (((hA_int t).sub (hA_int s)).congr (ae_of_all _ fun ω ↦ by simp)))
    (ae_of_all _ fun ω ↦ (hB_rc ω).sub (hA_rc ω))

/-- Let `A` and `B` have nondecreasing right-continuous paths, let the increments `A t - A ⊥` be
integrable, and let `B - A` be predictable. Then `B - A` is almost surely nondecreasing if and only
if the Doléans measure of `A` is at most the one of `B` on the predictable σ-algebra. -/
theorem IsStronglyPredictable.ae_monotone_sub_iff_trim_doleansMeasureOfMono_le
    [MeasurableSpace ι] [BorelSpace ι] [SFinite P] (hBA : IsStronglyPredictable 𝓕 (B - A))
    (hA : ∀ t, Measurable (A t)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_int : ∀ t, Integrable (fun ω ↦ A t ω - A ⊥ ω) P)
    (hB : ∀ t, Measurable (B t)) (hB_mono : ∀ ω, Monotone (B · ω))
    (hB_rc : ∀ ω, IsRightContinuous (B · ω)) :
    (∀ᵐ ω ∂P, Monotone ((B - A) · ω)) ↔
      (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
        ≤ (P.doleansMeasureOfMono B).trim 𝓕.predictable_le_prod := by
  refine ⟨fun h ↦ trim_mono 𝓕.predictable_le_prod (Measure.le_iff.2 fun S hS ↦ ?_),
    hBA.ae_monotone_sub_of_trim_doleansMeasureOfMono_le hA hA_mono hA_rc hA_int hB hB_mono hB_rc⟩
  rw [Measure.doleansMeasureOfMono_apply (measurable_stieltjesMeasureOfMono hA hA_mono hA_rc) hS,
    Measure.doleansMeasureOfMono_apply (measurable_stieltjesMeasureOfMono hB hB_mono hB_rc) hS]
  exact lintegral_mono_ae (h.mono fun ω hω ↦
    stieltjesMeasureOfMono_le_of_monotone_sub (hA_mono ω) (hA_rc ω) (hB_rc ω) hω _)

/-- **A predictable submartingale of finite variation is nondecreasing.** Let `A` and `B` have
nondecreasing right-continuous paths and let the increments `A t - A ⊥` be integrable. If `B - A` is
a predictable submartingale, then almost surely its path is nondecreasing. -/
theorem Submartingale.ae_monotone_of_isStronglyPredictable_sub [SigmaFiniteFiltration P 𝓕]
    (hBA : Submartingale (B - A) 𝓕 P) (hBA_pred : IsStronglyPredictable 𝓕 (B - A))
    (hA : ∀ t, Measurable (A t)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_int : ∀ t, Integrable (fun ω ↦ A t ω - A ⊥ ω) P)
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_rc : ∀ ω, IsRightContinuous (B · ω)) :
    ∀ᵐ ω ∂P, Monotone ((B - A) · ω) := by
  borelize ι
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hB (t : ι) : Measurable (B t) := by
    simpa using ((hBA.stronglyMeasurable t).mono (𝓕.le t)).measurable.add (hA t)
  exact hBA_pred.ae_monotone_sub_of_trim_doleansMeasureOfMono_le hA hA_mono hA_rc hA_int hB hB_mono
    hB_rc (hBA.trim_doleansMeasureOfMono_le hA hA_mono hA_rc hA_int hB_mono hB_rc)

/-- **Domination of the increments of a predictable process of finite variation.** Let `B`, `C₁` and
`C₂` have nondecreasing right-continuous paths, let the increments `C₁ t - C₁ ⊥` be integrable, and
let `B` and `C₁ - C₂` be predictable. If `B + (C₁ - C₂)` and `B - (C₁ - C₂)` are submartingales,
then almost surely the increments of `B` dominate the absolute values of those of `C₁ - C₂`. -/
theorem Submartingale.ae_abs_sub_le_of_isStronglyPredictable [SigmaFiniteFiltration P 𝓕]
    {C₁ C₂ : ι → Ω → ℝ} (h_add : Submartingale (B + (C₁ - C₂)) 𝓕 P)
    (h_sub : Submartingale (B - (C₁ - C₂)) 𝓕 P) (hB : IsStronglyPredictable 𝓕 B)
    (hC : IsStronglyPredictable 𝓕 (C₁ - C₂))
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (hC₁ : ∀ t, Measurable (C₁ t)) (hC₁_mono : ∀ ω, Monotone (C₁ · ω))
    (hC₁_rc : ∀ ω, IsRightContinuous (C₁ · ω))
    (hC₁_int : ∀ t, Integrable (fun ω ↦ C₁ t ω - C₁ ⊥ ω) P)
    (hC₂_mono : ∀ ω, Monotone (C₂ · ω)) (hC₂_rc : ∀ ω, IsRightContinuous (C₂ · ω)) :
    ∀ᵐ ω ∂P, ∀ ⦃s t⦄, s ≤ t → |(C₁ - C₂) t ω - (C₁ - C₂) s ω| ≤ B t ω - B s ω := by
  borelize ι
  have hC₂ (t : ι) : Measurable (C₂ t) := by
    simpa using (hC₁ t).sub ((hC.stronglyAdapted t).mono (𝓕.le t)).measurable
  have hC₂_int (t : ι) : Integrable (fun ω ↦ C₂ t ω - C₂ ⊥ ω) P := by
    have hC_int (t : ι) : Integrable ((C₁ - C₂) t) P :=
      (((h_add.integrable t).sub (h_sub.integrable t)).const_mul 2⁻¹).congr
        (ae_of_all _ fun ω ↦ by simp only [Pi.sub_apply, Pi.add_apply]; ring)
    exact ((hC₁_int t).sub ((hC_int t).sub (hC_int ⊥))).congr
      (ae_of_all _ fun ω ↦ by simp only [Pi.sub_apply]; ring)
  have h₁ : B + C₂ - C₁ = B - (C₁ - C₂) := by abel
  have h₂ : B + C₁ - C₂ = B + (C₁ - C₂) := by abel
  have hm₁ := Submartingale.ae_monotone_of_isStronglyPredictable_sub (P := P) (𝓕 := 𝓕)
    (A := C₁) (B := B + C₂) (h₁ ▸ h_sub) (h₁ ▸ hB.sub hC) hC₁ hC₁_mono hC₁_rc hC₁_int
    (fun ω ↦ (hB_mono ω).add (hC₂_mono ω)) fun ω ↦ (hB_rc ω).add (hC₂_rc ω)
  have hm₂ := Submartingale.ae_monotone_of_isStronglyPredictable_sub (P := P) (𝓕 := 𝓕)
    (A := C₂) (B := B + C₁) (h₂ ▸ h_add) (h₂ ▸ hB.add hC) hC₂ hC₂_mono hC₂_rc hC₂_int
    (fun ω ↦ (hB_mono ω).add (hC₁_mono ω)) fun ω ↦ (hB_rc ω).add (hC₁_rc ω)
  filter_upwards [hm₁, hm₂] with ω hω₁ hω₂ s t hst
  have h₁ := hω₁ hst
  have h₂ := hω₂ hst
  simp only [Pi.sub_apply, Pi.add_apply] at h₁ h₂ ⊢
  rw [abs_le]
  constructor <;> linarith

end MeasureTheory
