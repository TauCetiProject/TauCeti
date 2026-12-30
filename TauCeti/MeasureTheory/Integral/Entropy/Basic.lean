/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Entropy of a function with respect to a measure

Defines the entropy `Ent_μ(g) = ∫ g log g dμ - (∫ g dμ) log (∫ g dμ)`.
Entropy is nonnegative for an a.e. nonnegative function under a probability measure, assuming
integrability of the function and its `x log x` transform. By strict convexity of `x log x`, it
vanishes exactly when the function equals its mean almost everywhere. The file also gives formulas
for constants, Dirac measures, indicators of measurable sets, and scaling the measure, and proves
entropy invariance under measure-preserving maps. Entropy is continuous under dominated pointwise
convergence of nonnegative functions when the bound and its `x log x` transform are integrable.

## Main results

* `MeasureTheory.Measure.entropy_eq_zero_iff`: entropy vanishes exactly for functions equal
  almost everywhere to their mean under a probability measure.
* `MeasureTheory.MeasurePreserving.entropy_comp`: entropy is invariant under transport by a
  measure-preserving map.
* `MeasureTheory.Measure.tendsto_entropy_of_dominated`: dominated convergence for entropy.
* `MeasureTheory.Measure.exists_entropy_sq_neg_of_singletons`: an infinite atom can force
  negative entropy under the totalized Bochner integral.
-/

public section

open scoped ENNReal Topology
open Set

namespace MeasureTheory.Measure

/-- The **entropy** `Ent_μ(g) = ∫ g log g dμ - (∫ g dμ) log (∫ g dμ)` of a function `g`.
This is real-valued even for nonintegrable inputs: each nonintegrable Bochner integral is zero.
It uses `0 log 0 = 0` and, for signed inputs, `Real.log x = Real.log |x|`. -/
noncomputable def entropy {α : Type*} {_ : MeasurableSpace α} (μ : Measure α) (g : α → ℝ) : ℝ :=
  ∫ x, g x * Real.log (g x) ∂μ - (∫ x, g x ∂μ) * Real.log (∫ x, g x ∂μ)

/-- The defining equation for measure entropy. -/
theorem entropy_def {α : Type*} {_ : MeasurableSpace α} (μ : Measure α) (g : α → ℝ) :
    entropy μ g =
      ∫ x, g x * Real.log (g x) ∂μ - (∫ x, g x ∂μ) * Real.log (∫ x, g x ∂μ) :=
  (rfl)

/-- Dominated convergence for entropy of nonnegative functions, when both the dominating
function and its product with its logarithm are integrable. -/
theorem tendsto_entropy_of_dominated {α ι : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [IsFiniteMeasure μ] {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → α → ℝ} {f : α → ℝ} (bound : α → ℝ)
    (hF_meas : ∀ᶠ n in l, AEStronglyMeasurable (F n) μ)
    (hF_nonneg : ∀ᶠ n in l, 0 ≤ᵐ[μ] F n) (hF_le : ∀ᶠ n in l, F n ≤ᵐ[μ] bound)
    (hbound : Integrable bound μ)
    (hbound_log : Integrable (fun x ↦ bound x * Real.log (bound x)) μ)
    (hlim : ∀ᵐ x ∂μ, Filter.Tendsto (fun n ↦ F n x) l (𝓝 (f x))) :
    Filter.Tendsto (fun n ↦ entropy μ (F n)) l (𝓝 (entropy μ f)) := by
  have hlim_int : Filter.Tendsto (fun n ↦ ∫ x, F n x ∂μ) l (𝓝 (∫ x, f x ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence bound hF_meas
      ((hF_nonneg.and hF_le).mono fun _ ⟨h0, hle⟩ ↦
        (h0.and hle).mono fun _ ⟨hx0, hxle⟩ ↦ by rwa [Real.norm_of_nonneg hx0])
      hbound hlim
  have hlim_log :
      Filter.Tendsto (fun n ↦ ∫ x, F n x * Real.log (F n x) ∂μ) l
        (𝓝 (∫ x, f x * Real.log (f x) ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖bound x * Real.log (bound x)‖ + 1)
      (hF_meas.mono fun _ hn ↦ Real.continuous_mul_log.comp_aestronglyMeasurable hn)
      ((hF_nonneg.and hF_le).mono fun _ ⟨h0, hle⟩ ↦
        (h0.and hle).mono fun _ ⟨hx0, hxle⟩ ↦ by
          exact Real.norm_mul_log_le_of_abs_le (by rwa [abs_of_nonneg hx0]))
      (hbound_log.norm.add (integrable_const 1))
      (hlim.mono fun _ hx ↦ Real.continuous_mul_log.continuousAt.tendsto.comp hx)
  simp_rw [entropy_def]
  exact hlim_log.sub (Real.continuous_mul_log.continuousAt.tendsto.comp hlim_int)

/-- Entropy depends only on the almost-everywhere equivalence class of a function. -/
theorem entropy_congr_ae {α : Type*} {mα : MeasurableSpace α} (μ : Measure α)
    {f g : α → ℝ} (h : f =ᵐ[μ] g) : entropy μ f = entropy μ g := by
  have hlog : (fun x ↦ f x * Real.log (f x)) =ᵐ[μ]
      (fun x ↦ g x * Real.log (g x)) := by
    filter_upwards [h] with x hx
    rw [hx]
  simp only [entropy_def, integral_congr_ae h, integral_congr_ae hlog]

@[simp]
theorem entropy_zero {α : Type*} {mα : MeasurableSpace α} (μ : Measure α) :
    entropy μ (fun _ ↦ (0 : ℝ)) = 0 := by
  simp [entropy]

@[simp]
theorem entropy_zero_measure {α : Type*} {mα : MeasurableSpace α} (g : α → ℝ) :
    entropy (0 : Measure α) g = 0 := by
  simp [entropy]

/-- The entropy of a constant under an arbitrary measure. For infinite total mass,
`μ.real univ` and the entropy are zero. -/
theorem entropy_const {α : Type*} [MeasurableSpace α] (μ : Measure α) (c : ℝ) :
    entropy μ (fun _ ↦ c) =
      μ.real univ * (c * Real.log c) -
        (μ.real univ * c) * Real.log (μ.real univ * c) := by
  simp [entropy_def, integral_const, smul_eq_mul]

@[simp]
theorem entropy_const_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (c : ℝ) :
    entropy μ (fun _ ↦ c) = 0 := by
  simp [entropy_const, probReal_univ]

/-- Every function on a subsingleton probability space has zero entropy. -/
@[simp]
theorem entropy_eq_zero_of_subsingleton {α : Type*} [MeasurableSpace α] [Subsingleton α]
    (μ : Measure α) [IsProbabilityMeasure μ] (g : α → ℝ) :
    entropy μ g = 0 := by
  obtain ⟨a⟩ := nonempty_of_isProbabilityMeasure μ
  have hg : g = fun _ ↦ g a := funext fun x ↦ congrArg g (Subsingleton.elim x a)
  rw [hg, entropy_const_of_isProbabilityMeasure]

@[simp]
theorem entropy_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) (g : α → ℝ) : entropy (dirac a) g = 0 := by
  simp [entropy_def]

/-- The indicator of a measurable set `s` has entropy `-μ(s) log μ(s)`. For `μ s = ∞`, the real
projection and the entropy are zero. -/
@[simp]
theorem entropy_indicator_one {α : Type*} [MeasurableSpace α] (μ : Measure α) {s : Set α}
    (hs : MeasurableSet s) :
    entropy μ (s.indicator 1) = -(μ.real s * Real.log (μ.real s)) := by
  have hlog : (fun x ↦ s.indicator (1 : α → ℝ) x * Real.log (s.indicator 1 x)) = fun _ ↦ 0 := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [entropy_def, hlog, integral_zero, integral_indicator_one hs, zero_sub]

/-- Scaling a measure by `c` scales entropy by `c.toReal` and subtracts the scaled integral of
`g` times `Real.log c.toReal`. For `c = ∞`, the real projection and the entropy are zero. -/
theorem entropy_smul_measure {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : ℝ≥0∞) (g : α → ℝ) :
    entropy (c • μ) g =
      c.toReal * entropy μ g - (c.toReal * (∫ x, g x ∂μ)) * Real.log c.toReal := by
  simp only [entropy_def, integral_smul_measure, smul_eq_mul]
  rw [Real.mul_log_mul]
  ring

/-- Scaling a function scales its entropy by the same factor, when the function and its
`x log x` transform are integrable. -/
theorem entropy_const_mul {α : Type*} [MeasurableSpace α] (μ : Measure α) (c : ℝ)
    (g : α → ℝ) (hg : Integrable g μ)
    (hlog : Integrable (fun x ↦ g x * Real.log (g x)) μ) :
    entropy μ (fun x ↦ c * g x) = c * entropy μ g := by
  have hlog_ae : (fun x ↦ (c * g x) * Real.log (c * g x)) =ᵐ[μ]
      fun x ↦ c * (g x * Real.log (g x)) + (c * Real.log c) * g x := by
    filter_upwards with x
    exact Real.mul_log_mul c (g x)
  have hlog_integral :
      (∫ x, (c * g x) * Real.log (c * g x) ∂μ) =
        c * (∫ x, g x * Real.log (g x) ∂μ) +
          (c * Real.log c) * (∫ x, g x ∂μ) := by
    rw [integral_congr_ae hlog_ae, integral_add (hlog.const_mul c)
      (hg.const_mul (c * Real.log c)), integral_const_mul, integral_const_mul]
  have hmass : (∫ x, c * g x ∂μ) = c * ∫ x, g x ∂μ := integral_const_mul _ _
  rw [entropy_def, entropy_def, hlog_integral, hmass]
  have h := Real.mul_log_mul c (∫ x, g x ∂μ)
  linear_combination -h

/-- On a finite measure space, an a.e. strongly measurable real function is integrable if its
`x log x` transform is integrable. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.integrable_of_integrable_mul_log {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f P)
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) P) : Integrable f P := by
  refine ((integrable_const (1 : ℝ)).add hlog.norm).mono' hf ?_
  filter_upwards with x
  simp only [Pi.add_apply, Real.norm_eq_abs]
  have hbound := Real.self_sub_one_le_mul_log (abs_nonneg (f x))
  rw [Real.log_abs] at hbound
  rw [abs_mul]
  linarith only [hbound,
    mul_le_mul_of_nonneg_left (le_abs_self (Real.log (f x))) (abs_nonneg (f x))]

/-- On a finite measure space, the entropy integrand `f * log f` of a real function in `Lᵖ` with
`p > 1` is integrable. -/
theorem _root_.MeasureTheory.MemLp.integrable_mul_log {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} {p : ℝ≥0∞} (hp : 1 < p) (hf : MemLp f p μ) :
    Integrable (fun x ↦ f x * Real.log (f x)) μ := by
  -- Replace `p` by the finite exponent `min p 2`.
  have hq : 1 < min p 2 := lt_min hp ENNReal.one_lt_two
  have hqt : min p 2 ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top (min_le_right p 2)
  have hr : 1 < (min p 2).toReal := by simpa using ENNReal.toReal_strict_mono hqt hq
  have hfq := (hf.mono_exponent (min_le_left p 2)).integrable_norm_rpow
    (zero_lt_one.trans hq).ne' hqt
  refine ((integrable_const (1 : ℝ)).add (hfq.div_const ((min p 2).toReal - 1))).mono'
    (Real.continuous_mul_log.comp_aestronglyMeasurable hf.aestronglyMeasurable) ?_
  exact .of_forall fun x ↦ by
    simpa only [Real.norm_eq_abs, Pi.add_apply] using
      Real.abs_mul_log_le_one_add_rpow_div (f x) hr

/-- On a finite measure space, the entropy integrand of the square of a real function in `Lᵖ` with
`p > 2` is integrable. -/
theorem _root_.MeasureTheory.MemLp.integrable_sq_mul_log_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} {p : ℝ≥0∞} (hp : 2 < p) (hf : MemLp f p μ) :
    Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ := by
  have hsq : MemLp (fun x ↦ f x ^ 2) (p / 2) μ := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      hf.norm_rpow_div (q := 2) (.inr two_ne_zero) ENNReal.ofNat_ne_top
  exact hsq.integrable_mul_log
    ((ENNReal.lt_div_iff_mul_lt (by simp) (by simp)).2 (by simpa using hp))

/-- Functional entropy is nonnegative under a probability measure for an a.e. nonnegative
function, when the function and its `x log x` transform are integrable. -/
theorem entropy_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : 0 ≤ᵐ[μ] g)
    (hgi : Integrable g μ) (hlog : Integrable (fun x ↦ g x * Real.log (g x)) μ) :
    0 ≤ entropy μ g := by
  have h := Real.convexOn_mul_log.map_integral_le Real.continuous_mul_log.continuousOn
    isClosed_Ici hg hgi hlog
  rw [entropy_def]
  linarith

/-- A measure with a finite positive singleton mass and an infinite singleton mass admits a
squared observable of negative entropy under the totalized Bochner integral. The infinite atom
makes the squared observable nonintegrable, so its integral is zero by convention. The atom
also contributes zero to the integral of the `x log x` transform. -/
theorem exists_entropy_sq_neg_of_singletons {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) {x y : α}
    (hx : 0 < μ.real {x}) (hy : μ {y} = ⊤) :
    ∃ f : α → ℝ, μ.entropy (fun z => f z ^ 2) < 0 := by
  classical
  have hxy : x ≠ y := by
    rintro rfl
    simp [measureReal_def, hy] at hx
  let f (z : α) : ℝ := if z = y then 1 else if z = x then 1 / 2 else 0
  refine ⟨f, ?_⟩
  have hno : ¬ Integrable (fun z => f z ^ 2) μ := by
    intro hi
    have hy' := (integrableOn_singleton_iff (x := y) (f := fun z => f z ^ 2)).mp hi.integrableOn
    simp [f, hy] at hy'
  have hlog : (fun z => f z ^ 2 * Real.log (f z ^ 2)) =
      ({x} : Set α).indicator (fun _ => (1 / 2 : ℝ) ^ 2 * Real.log ((1 / 2 : ℝ) ^ 2)) := by
    funext z
    by_cases hz : z = y
    · subst z
      simp [f, Ne.symm hxy]
    · by_cases hxz : z = x <;> simp [f, hz, hxz, hxy]
  rw [μ.entropy_def, hlog, integral_undef hno]
  have hneg : (1 / 2 : ℝ) ^ 2 * Real.log ((1 / 2 : ℝ) ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))
  simpa only [integral_indicator_const _ (measurableSet_singleton x), smul_eq_mul, zero_mul,
    sub_zero] using mul_neg_of_pos_of_neg hx hneg

/-- **Equality case of entropy nonnegativity.** Under a probability measure, the entropy of an
a.e. nonnegative function `g` with `g` and `g log g` integrable vanishes exactly when `g` is
almost everywhere equal to its mean. -/
theorem entropy_eq_zero_iff {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : 0 ≤ᵐ[μ] g)
    (hgi : Integrable g μ) (hlog : Integrable (fun x ↦ g x * Real.log (g x)) μ) :
    entropy μ g = 0 ↔ g =ᵐ[μ] fun _ ↦ ∫ x, g x ∂μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [entropy_congr_ae μ h, entropy_const_of_isProbabilityMeasure]⟩
  rcases Real.strictConvexOn_mul_log.ae_eq_const_or_map_average_lt
      Real.continuous_mul_log.continuousOn isClosed_Ici hg hgi hlog with hconst | hlt
  · simpa [average_eq_integral, Function.const_def] using hconst
  · simp only [average_eq_integral] at hlt
    rw [entropy_def] at h
    linarith

/-- Entropy is preserved by transporting both the measure and function through a measurable
embedding. -/
theorem entropy_map {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {μ : Measure α} {φ : α → β} (hφ : MeasurableEmbedding φ) (g : β → ℝ) :
    entropy (μ.map φ) g = entropy μ (g ∘ φ) := by
  simp only [entropy, hφ.integral_map, Function.comp_apply]

/-- Composing an a.e. measurable function with a measure-preserving map preserves its entropy. -/
theorem _root_.MeasureTheory.MeasurePreserving.entropy_comp {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {φ : α → β} (hφ : MeasurePreserving φ μ ν) {g : β → ℝ} (hg : AEMeasurable g ν) :
    μ.entropy (fun x ↦ g (φ x)) = ν.entropy g := by
  have hg' : AEMeasurable g (μ.map φ) := hφ.map_eq.symm ▸ hg
  have hlog : AEMeasurable (fun x ↦ g x * Real.log (g x)) (μ.map φ) :=
    Real.continuous_mul_log.measurable.comp_aemeasurable hg'
  rw [← hφ.map_eq, entropy_def, entropy_def,
    integral_map hφ.measurable.aemeasurable hg'.aestronglyMeasurable,
    integral_map hφ.measurable.aemeasurable hlog.aestronglyMeasurable]

end MeasureTheory.Measure
