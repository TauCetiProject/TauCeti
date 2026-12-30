/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.MeasureTheory.Integral.EReal.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.Analysis.Convex.EReal
import TauCeti.MeasureTheory.Integral.EReal.Bind

/-!
# Jensen's inequality for concave functions from `[0, ∞]` to `[-∞, ∞]`

Let `U : [0, ∞] → [-∞, ∞]` be a lower semicontinuous function which is real and concave on `(0, ∞)`
and continuous at `∞`, for instance the logarithm, with `U 0 = -∞` and `U ∞ = ∞`. For a probability
measure `μ` and an almost everywhere measurable function `f` with values in `[0, ∞]`, this file
proves `∫ U (f x) dμ(x) ≤ U (∫ f dμ)`, where the left side is the extended integral
`MeasureTheory.erealIntegral`. Nothing is assumed about the integrability of `f` or of `U ∘ f`, and
`f` may take the value `∞`.

A concave function is described here by its real values: `U (ENNReal.ofReal x) = g x` for `0 < x`,
and `g` is concave on `(0, ∞)`. Then `U` is continuous on `(0, ∞)`, and lower semicontinuity at `0`
says that `U 0` is at most the limit of `U` at `0`: a downward jump at `0` is allowed. At `∞`,
continuity is needed: for `U x = x` on `[0, ∞)` and `U ∞ = 0`, Jensen's inequality fails for every
finite `f` with infinite integral.

The second part is about randomization. A Markov kernel `κ` with values in `[0, ∞]` gives a random
number to each observation `a`, and its mean `∫⁻ x, x ∂κ a` is a function of the observation. For a
concave `U`, replacing the random number with its mean does not decrease the expected value of `U`.
So, for every set `𝓔` of measurable functions with values in `[0, ∞]`, the supremum of the expected
values of `U` is the same for the functions of `𝓔` and for the kernels whose mean is in `𝓔`. In
statistics, where `U` is a utility and the elements of `𝓔` are the measurable functions which
satisfy the constraints `∫⁻ X dν ≤ 1` for the measures `ν` of a null hypothesis, this says that
randomized e-variables do no better than e-variables, and that processing the data does not increase
the supremum of the expected utilities. For e-variables and their expected logarithm, see Larsson,
Ramdas and Ruf.

## Main statements

* `ConcaveOn.erealIntegral_le_map_lintegral`: Jensen's inequality.
* `MeasureTheory.erealIntegral_log_le_log_lintegral`: Jensen's inequality for the logarithm.
* `MeasureTheory.erealIntegral_log_prod_le`: Jensen's inequality for the logarithm in the second
  variable of a product.
* `ConcaveOn.erealIntegral_comp_le_erealIntegral_map_lintegral`: Jensen's inequality for a kernel.
* `ConcaveOn.iSup_erealIntegral_kernel_eq`: randomization does not increase the supremum of the
  expected values of a concave function.
* `ConcaveOn.iSup_erealIntegral_comp_le`: a Markov kernel does not increase the supremum of the
  expected values of a concave function.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2025 Rémy Degenne:
file `Statlib/EValues/Utility/Basic.lean` by Rémy Degenne and Gaëtan Serré, declaration
`Utility.eintegral_le_map`, and file `Statlib/EValues/DPI.lean` by Rémy Degenne and Gaëtan Serré,
declarations `maxRandUtility_eq_maxUtility` and `maxUtility_comp_le`.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*,
  Ann. Statist. 53 (2025), 1015–1043.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- For a probability measure and an almost everywhere measurable `f`, the integral of the affine
function `a + c f` of `f` is at most `a + c ∫ f`, if `∫ f` is finite or `c < 0`. -/
private theorem erealIntegral_coe_add_coe_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) (a : ℝ) {c : ℝ}
    (h : ∫⁻ x, f x ∂μ ≠ ∞ ∨ c < 0) :
    erealIntegral μ (fun x ↦ (a : EReal) + c * f x) ≤ a + c * (∫⁻ x, f x ∂μ : ℝ≥0∞) := by
  by_cases hm : ∫⁻ x, f x ∂μ = ∞
  · -- Here `c < 0`, and the integral of the negative part is infinite.
    replace h := h.resolve_left (not_not.2 hm)
    refine (erealIntegral_eq_bot_iff.2 ?_).trans_le bot_le
    by_contra hfin
    have hle (x : α) : ENNReal.ofReal (-c) * f x ≤
        (-((a : EReal) + c * f x)).toENNReal + ENNReal.ofReal a := by
      have hadd : (a : EReal) + -(a + c * f x) = ((-c : ℝ) : EReal) * f x := by
        rw [← sub_eq_add_neg, EReal.sub_add_cancel_left, EReal.coe_neg, EReal.neg_mul]
      have hle := EReal.toENNReal_add_le (x := a) (y := -((a : EReal) + c * f x))
      rw [hadd, EReal.toENNReal_mul' (EReal.coe_ennreal_nonneg _)] at hle
      simpa [add_comm] using hle
    have hint : ∫⁻ x, ENNReal.ofReal (-c) * f x ∂μ ≤
        ∫⁻ x, (-((a : EReal) + c * f x)).toENNReal ∂μ + ENNReal.ofReal a := by
      simpa [lintegral_add_right _ measurable_const] using lintegral_mono (μ := μ) hle
    rw [lintegral_const_mul'' _ hf, hm, ENNReal.mul_top (by simpa using h), top_le_iff] at hint
    simp [hfin] at hint
  · have hfi : Integrable (fun x ↦ (f x).toReal) μ := integrable_toReal_of_lintegral_ne_top hf hm
    have hae : (fun x ↦ (a : EReal) + c * f x) =ᵐ[μ]
        fun x ↦ ((a + c * (f x).toReal : ℝ) : EReal) := by
      filter_upwards [ae_lt_top' hf hm] with x hx
      rw [EReal.coe_add, EReal.coe_mul, EReal.coe_ennreal_toReal hx.ne]
    have hint : Integrable (fun x ↦ a + c * (f x).toReal) μ :=
      (integrable_const a).add (hfi.const_mul c)
    have hreal : ∫ x, (a + c * (f x).toReal) ∂μ = a + c * (∫⁻ x, f x ∂μ).toReal := by
      simp [integral_add (integrable_const a) (hfi.const_mul c), integral_const_mul,
        integral_toReal hf (ae_lt_top' hf hm)]
    rw [erealIntegral_congr_ae hae, erealIntegral_coe hint, hreal]
    simp [EReal.coe_ennreal_toReal hm]

namespace ConcaveOn

variable {U : ℝ≥0∞ → EReal} {g : ℝ → ℝ}

section Jensen

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ≥0∞}

/-- **Jensen's inequality** for a concave function `U : [0, ∞] → [-∞, ∞]` and an almost everywhere
measurable function `f` with values in `[0, ∞]`: the integral of `U ∘ f` against a probability
measure is at most the value of `U` at the integral of `f`. The function `U` is given on `(0, ∞)` by
a concave real function `g`, is lower semicontinuous, and is continuous at `∞`. No integrability is
assumed: the integral of `U ∘ f` is an extended integral, and that of `f` may be infinite. -/
theorem erealIntegral_le_map_lintegral [IsProbabilityMeasure μ] (hg : ConcaveOn ℝ (Ioi 0) g)
    (hU : LowerSemicontinuous U) (hU_top : ContinuousAt U ∞)
    (hUg : ∀ x : ℝ, 0 < x → U (ENNReal.ofReal x) = g x)
    (hf : AEMeasurable f μ) :
    erealIntegral μ (fun x ↦ U (f x)) ≤ U (∫⁻ x, f x ∂μ) := by
  rcases eq_or_ne (∫⁻ x, f x ∂μ) 0 with h0 | h0
  · have hae : (fun x ↦ U (f x)) =ᵐ[μ] fun _ ↦ U 0 := by
      simpa only [Function.comp_def, Pi.zero_apply] using
        ((lintegral_eq_zero_iff' hf).1 h0).fun_comp U
    simp [h0, erealIntegral_congr_ae hae]
  rcases eq_or_ne (∫⁻ x, f x ∂μ) ∞ with htop | htop
  · rw [htop]
    by_cases hc : ∃ a c : ℝ, c < 0 ∧ ∀ x : ℝ≥0∞, U x ≤ a + c * x
    · -- If an affine majorant is decreasing, then the integral of `U ∘ f` is `⊥`.
      obtain ⟨a, c, hc, hle⟩ := hc
      refine ((erealIntegral_mono fun x ↦ hle (f x)).trans
        (erealIntegral_coe_add_coe_mul_le hf a (.inr hc))).trans ?_
      simp [htop, EReal.coe_mul_top_of_neg hc]
    · -- Otherwise `U` is nondecreasing, and is at most `U ∞`.
      push Not at hc
      have hmono (x : ℝ≥0∞) : U x ≤ U ∞ := by
        rcases eq_or_ne x ∞ with rfl | hx
        · rfl
        refine ge_of_tendsto (hU_top.tendsto.comp ENNReal.tendsto_ofReal_atTop) ?_
        filter_upwards [eventually_ge_atTop x.toReal, eventually_gt_atTop 0] with y hxy hy
        obtain ⟨a, c, hy_eq, hle⟩ := hg.exists_le_coe_add_coe_mul hU hUg hy
        have hc0 : 0 ≤ c := by
          by_contra! hneg
          obtain ⟨z, hz⟩ := hc a c hneg
          exact absurd (hle z) hz.not_ge
        refine (hle x).trans ?_
        rw [Function.comp_apply, hUg y hy, hy_eq, ← EReal.coe_ennreal_toReal hx]
        norm_cast
        gcongr
      simpa using erealIntegral_mono (μ := μ) fun x ↦ hmono (f x)
  · have hpos := ENNReal.toReal_pos h0 htop
    obtain ⟨a, c, heq, hle⟩ := hg.exists_le_coe_add_coe_mul hU hUg hpos
    refine ((erealIntegral_mono fun x ↦ hle (f x)).trans
      (erealIntegral_coe_add_coe_mul_le hf a (.inl htop))).trans_eq ?_
    rw [← ENNReal.ofReal_toReal htop, hUg _ hpos, heq, EReal.coe_ennreal_ofReal,
      max_eq_left hpos.le]
    norm_cast

end Jensen

section Kernel

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}

/-- **Jensen's inequality for a Markov kernel.** Let `U : [0, ∞] → [-∞, ∞]` be lower semicontinuous,
continuous at `∞`, and given on `(0, ∞)` by a concave real function `g`. For a function `f` with
values in `[0, ∞]`, almost everywhere measurable for `κ ∘ₘ μ`, the integral of `U ∘ f` against
`κ ∘ₘ μ` is at most the integral against `μ` of `U` of the conditional mean
`a ↦ ∫⁻ b, f b ∂κ a`. -/
theorem erealIntegral_comp_le_erealIntegral_map_lintegral (hg : ConcaveOn ℝ (Ioi 0) g)
    (hU : LowerSemicontinuous U) (hU_top : ContinuousAt U ∞)
    (hUg : ∀ x : ℝ, 0 < x → U (ENNReal.ofReal x) = g x)
    {κ : Kernel α β} [IsMarkovKernel κ] {f : β → ℝ≥0∞} (hf : AEMeasurable f (κ ∘ₘ μ)) :
    erealIntegral (κ ∘ₘ μ) (fun b ↦ U (f b)) ≤ erealIntegral μ (fun a ↦ U (∫⁻ b, f b ∂κ a)) :=
  erealIntegral_bind_le_of_ae_le κ.aemeasurable (hU.measurable.comp_aemeasurable hf) <|
    (κ.aemeasurable.ae_of_bind hf).mono fun _ ha ↦
      hg.erealIntegral_le_map_lintegral hU hU_top hUg ha

/-- **Data processing for the supremum of the expected values of a concave function.** Let
`U : [0, ∞] → [-∞, ∞]` be lower semicontinuous, continuous at `∞`, and given on `(0, ∞)` by a
concave real function `g`. Let `κ` be a Markov kernel, let `𝓕` be a set of functions on `β` which
are almost everywhere measurable for `κ ∘ₘ μ`, and let `𝓔` be a set of functions on `α` which
contains the conditional means `a ↦ ∫⁻ b, Y b ∂κ a` of the elements `Y` of `𝓕`. Then the supremum of
the expected values of `U ∘ Y` under `κ ∘ₘ μ`, for `Y ∈ 𝓕`, is at most the supremum of those of
`U ∘ X` under `μ`, for `X ∈ 𝓔`. -/
theorem iSup_erealIntegral_comp_le (hg : ConcaveOn ℝ (Ioi 0) g)
    (hU : LowerSemicontinuous U) (hU_top : ContinuousAt U ∞)
    (hUg : ∀ x : ℝ, 0 < x → U (ENNReal.ofReal x) = g x) {κ : Kernel α β} [IsMarkovKernel κ]
    {𝓔 : Set (α → ℝ≥0∞)} {𝓕 : Set (β → ℝ≥0∞)} (h𝓕 : ∀ Y ∈ 𝓕, AEMeasurable Y (κ ∘ₘ μ))
    (h : ∀ Y ∈ 𝓕, (fun a ↦ ∫⁻ b, Y b ∂κ a) ∈ 𝓔) :
    ⨆ Y ∈ 𝓕, erealIntegral (κ ∘ₘ μ) (fun b ↦ U (Y b)) ≤
      ⨆ X ∈ 𝓔, erealIntegral μ (fun a ↦ U (X a)) :=
  iSup₂_le fun Y hY ↦
    (hg.erealIntegral_comp_le_erealIntegral_map_lintegral hU hU_top hUg (h𝓕 Y hY)).trans
      (le_iSup₂ (f := fun X (_ : X ∈ 𝓔) ↦ erealIntegral μ (fun a ↦ U (X a))) _ (h Y hY))

/-- **Randomization does not increase the supremum of the expected values of a concave function.**
Let `U : [0, ∞] → [-∞, ∞]` be lower semicontinuous, continuous at `∞`, and given on `(0, ∞)` by a
concave real function `g`. Let `𝓔` be a set of measurable functions with values in `[0, ∞]`. The
supremum of the expected values of `U` for the Markov kernels to `[0, ∞]` whose mean is in `𝓔` is
the supremum of the expected values of `U ∘ X` for `X ∈ 𝓔`. -/
theorem iSup_erealIntegral_kernel_eq (hg : ConcaveOn ℝ (Ioi 0) g)
    (hU : LowerSemicontinuous U) (hU_top : ContinuousAt U ∞)
    (hUg : ∀ x : ℝ, 0 < x → U (ENNReal.ofReal x) = g x) (μ : Measure α) {𝓔 : Set (α → ℝ≥0∞)}
    (h𝓔 : ∀ X ∈ 𝓔, Measurable X) :
    ⨆ (κ : Kernel α ℝ≥0∞) (_ : IsMarkovKernel κ) (_ : (fun a ↦ ∫⁻ x, x ∂κ a) ∈ 𝓔),
        erealIntegral (κ ∘ₘ μ) U =
      ⨆ X ∈ 𝓔, erealIntegral μ (fun a ↦ U (X a)) := by
  refine le_antisymm (iSup_le fun κ ↦ iSup₂_le fun _ hκ ↦ ?_) (iSup₂_le fun X hX ↦ ?_)
  · exact (hg.erealIntegral_comp_le_erealIntegral_map_lintegral hU hU_top hUg
      aemeasurable_id').trans
        (le_iSup₂ (f := fun X (_ : X ∈ 𝓔) ↦ erealIntegral μ (fun a ↦ U (X a))) _ hκ)
  · have hmean : (fun a ↦ ∫⁻ x, x ∂Kernel.deterministic X (h𝓔 X hX) a) = X := by
      ext a
      simp [Kernel.deterministic_apply]
    refine le_iSup_of_le (Kernel.deterministic X (h𝓔 X hX)) <| le_iSup₂_of_le inferInstance
      (by rwa [hmean]) (le_of_eq ?_)
    have hUm := hU.measurable
    rw [Measure.deterministic_comp_eq_map, erealIntegral_def, erealIntegral_def,
      lintegral_map hUm.ereal_toENNReal (h𝓔 X hX),
      lintegral_map (f := fun x ↦ (-U x).toENNReal) (by fun_prop) (h𝓔 X hX)]

end Kernel

end ConcaveOn

namespace MeasureTheory

/-- **Jensen's inequality for the logarithm.** The expected logarithm of an almost everywhere
measurable function with values in `[0, ∞]` under a probability measure is at most the logarithm of
its expectation. No integrability is assumed. -/
theorem erealIntegral_log_le_log_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    erealIntegral μ (fun x ↦ ENNReal.log (f x)) ≤ ENNReal.log (∫⁻ x, f x ∂μ) :=
  strictConcaveOn_log_Ioi.concaveOn.erealIntegral_le_map_lintegral
    ENNReal.continuous_log.lowerSemicontinuous ENNReal.continuous_log.continuousAt
    (fun _ hx ↦ ENNReal.log_ofReal_of_pos hx) hf

/-- **Jensen's inequality for the logarithm in the second variable of a product.** For a probability
measure `ν`, the expected logarithm of `f` under `μ.prod ν` is at most the expected logarithm under
`μ` of the partial mean `x ↦ ∫⁻ y, f (x, y) ∂ν`. No integrability is assumed. -/
theorem erealIntegral_log_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν] {f : α × β → ℝ≥0∞}
    (hf : AEMeasurable f (μ.prod ν)) :
    erealIntegral (μ.prod ν) (fun z ↦ ENNReal.log (f z)) ≤
      erealIntegral μ (fun x ↦ ENNReal.log (∫⁻ y, f (x, y) ∂ν)) := by
  have hm : AEMeasurable (fun x ↦ ν.map (Prod.mk x)) μ := Measurable.map_prodMk_left.aemeasurable
  rw [Measure.prod_eq_of_sfinite] at hf ⊢
  refine erealIntegral_bind_le_of_ae_le hm (ENNReal.measurable_log.comp_aemeasurable hf) ?_
  filter_upwards [hm.ae_of_bind hf] with x hx
  have : IsProbabilityMeasure (ν.map (Prod.mk x)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).2 inferInstance
  exact (erealIntegral_log_le_log_lintegral hx).trans_eq
    (congrArg _ (lintegral_map' hx measurable_prodMk_left.aemeasurable))

end MeasureTheory
