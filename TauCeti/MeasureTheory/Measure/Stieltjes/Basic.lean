/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.MeasureTheory.Measure.Interval
public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
import TauCeti.MeasureTheory.Integral.Bochner.Cumulative

/-!
# Stieltjes measures, cumulative functions and measurable families

A measure on the real line need not be finite to have a real-valued cumulative function:
it suffices that every interval `(-∞, t]` has finite mass. This file bundles that cumulative
function as a `StieltjesFunction` and proves that its Stieltjes measure is the original measure.
In particular this applies to locally finite measures supported on the nonnegative half-line,
without normalizing them to probability measures.

On the nonnegative half-line, the cumulative mass of a Stieltjes measure is the increment
of its Stieltjes function from zero. For continuous Stieltjes functions, pathwise locally
integrable functions have continuous accumulated integrals.

Since the outer measure of a Stieltjes function is the largest outer measure with its interval
values, an outer measure on `ℝ` bounded on every interval `Ioc a b` by a measure with finite left
tails is bounded by it on every measurable set
(`MeasureTheory.OuterMeasure.le_measure_of_Ioc_le`).

For a family of Stieltjes functions, measurability of evaluations implies measurability of the
associated measures, without normalization or a uniform bound on their masses. On a bounded
interval only evaluations within that interval need be measurable; this is useful for random
Stieltjes measures adapted to a filtration. These are the densely ordered cases of
`StieltjesFunction.measurable_toMeasure` and `StieltjesFunction.measurable_restrict_toMeasure_Ioc`,
stated for Mathlib's `StieltjesFunction.measure`.

A monotone function agrees with its right-continuous version off the countable set of its
discontinuities, hence almost everywhere for every measure that gives zero mass to singletons
(`Monotone.stieltjesFunction_ae_eq`).

The increments of a function that is monotone on `[a, b]`, and not necessarily continuous, are
bounded by a Stieltjes measure of total mass `f b - f a`
(`MonotoneOn.exists_measure_forall_sub_le_measure_Icc`).

A Stieltjes function is continuous exactly at the points its measure does not charge
(`StieltjesFunction.continuousAt_iff_measure_singleton_eq_zero`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-- The right-continuous version of a monotone function `f` agrees with `f` almost everywhere, for
every measure that gives zero mass to singletons. -/
theorem Monotone.stieltjesFunction_ae_eq {R : Type*} [LinearOrder R] [TopologicalSpace R]
    [OrderTopology R] [MeasurableSpace R] {f : R → ℝ} (hf : Monotone f) (μ : Measure R)
    [NullSingletonClass μ] :
    hf.stieltjesFunction =ᵐ[μ] f := by
  filter_upwards [hf.countable_not_continuousAt.ae_notMem μ] with x hx
  rw [hf.stieltjesFunction_eq]
  exact hf.continuousWithinAt_Ioi_iff_rightLim_eq.1 (not_not.1 hx).continuousWithinAt

/-- The increments of a monotone function on `[a, b]`, which need not be continuous, are bounded by
a measure on `ℝ` of total mass `f b - f a`. -/
theorem MonotoneOn.exists_measure_forall_sub_le_measure_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : MonotoneOn f (Icc a b)) (hab : a ≤ b) :
    ∃ ν : Measure ℝ, ν univ = ENNReal.ofReal (f b - f a) ∧
      ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, ENNReal.ofReal (f v - f u) ≤ ν (Icc u v) := by
  -- Extend `f` by constants, and let `g` be the Stieltjes function of the extension.
  let F : ℝ → ℝ := IccExtend hab ((Icc a b).domRestrict f)
  have hFf {x : ℝ} (hx : x ∈ Icc a b) : F x = f x :=
    (IccExtend_of_mem hab _ hx).trans (domRestrict_apply ..)
  have hFa {x : ℝ} (hx : x ≤ a) : F x = f a :=
    (IccExtend_of_le_left hab _ hx).trans (domRestrict_apply ..)
  have hFb {x : ℝ} (hx : b ≤ x) : F x = f b :=
    (IccExtend_of_right_le hab _ hx).trans (domRestrict_apply ..)
  have hF : Monotone F := (monotoneOn_iff_monotone.1 hf).IccExtend hab
  let g := hF.stieltjesFunction
  have hFg (x : ℝ) : F x ≤ g x :=
    (hF.le_rightLim le_rfl).trans_eq (hF.stieltjesFunction_eq x).symm
  have hgF {x y : ℝ} (hxy : x < y) : g x ≤ F y :=
    (hF.stieltjesFunction_eq x).trans_le (hF.rightLim_le hxy)
  refine ⟨g.measure, ?_, fun u hu v hv ↦ ?_⟩
  · refine g.measure_univ (tendsto_const_nhds.congr' ?_) (tendsto_const_nhds.congr' ?_)
    · filter_upwards [Iio_mem_atBot a] with x hx
      exact le_antisymm (hFa (le_of_lt hx) ▸ hFg x) (hFa le_rfl ▸ hgF hx)
    · filter_upwards [Ici_mem_atTop b] with x hx
      exact le_antisymm (hFb hx ▸ hFg x)
        (hFb (le_add_of_le_of_nonneg hx zero_le_one) ▸ hgF (lt_add_one x))
  · rw [g.measure_Icc]
    have hlim : Function.leftLim g u ≤ F u :=
      le_of_tendsto (g.mono.tendsto_leftLim u) (eventually_mem_nhdsWithin.mono fun _ ↦ hgF)
    exact ENNReal.ofReal_le_ofReal (sub_le_sub (hFf hv ▸ hFg v) (hlim.trans_eq (hFf hu)))

namespace StieltjesFunction

/-- The cumulative mass of a Stieltjes measure on the half-line is its increment from zero. -/
@[simp]
theorem measure_Iic_nnreal (f : StieltjesFunction ℝ≥0) (t : ℝ≥0) :
    f.measure (Iic t) = ENNReal.ofReal (f t - f 0) := by
  apply f.measure_Iic
  rw [atBot_eq_pure_of_isBot (isBot_bot : IsBot (0 : ℝ≥0))]
  exact tendsto_pure_nhds _ _

end StieltjesFunction

namespace MeasureTheory.Measure

variable (μ : Measure ℝ) (hμ : ∀ t, μ (Iic t) ≠ ∞)

/-- The cumulative function of a measure with finite left tails, bundled as a Stieltjes
function. Unlike a probability cdf, it need not be bounded above. -/
def cumulativeStieltjes : StieltjesFunction ℝ where
  toFun t := μ.real (Iic t)
  mono' _ _ hab := measureReal_mono (Iic_subset_Iic.mpr hab) (hμ _)
  right_continuous' t := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    exact tendsto_measureReal_Iic_nhdsGT ⟨t + 1, lt_add_one t, hμ _⟩

@[simp]
theorem cumulativeStieltjes_apply (t : ℝ) : μ.cumulativeStieltjes hμ t = μ.real (Iic t) :=
  (rfl)

/-- Recover a measure with finite left tails from its cumulative Stieltjes function. -/
@[simp]
theorem measure_cumulativeStieltjes : (μ.cumulativeStieltjes hμ).measure = μ := by
  refine (μ.cumulativeStieltjes hμ).measure.ext_of_Ioc' μ
    (fun _ _ _ ↦ by simp) ?_
  intro a b hab
  rw [StieltjesFunction.measure_Ioc, cumulativeStieltjes_apply, cumulativeStieltjes_apply,
    ← measureReal_Ioc_eq_sub hab.le (hμ b),
    ofReal_measureReal (measure_ne_top_of_subset Ioc_subset_Iic_self (hμ b))]

end MeasureTheory.Measure

namespace MeasureTheory.OuterMeasure

/-- An outer measure on `ℝ` that is bounded on every interval `Ioc a b` by a measure with finite
left tails is bounded by it on every measurable set. The proof compares the outer measure with
that of the cumulative Stieltjes function of the measure, which is the largest outer measure with
these interval values. -/
theorem le_measure_of_Ioc_le (m : OuterMeasure ℝ) (ν : Measure ℝ)
    (hν : ∀ t, ν (Iic t) ≠ ∞) (h : ∀ a b, m (Ioc a b) ≤ ν (Ioc a b)) {s : Set ℝ}
    (hs : MeasurableSet s) : m s ≤ ν s := by
  set F := ν.cumulativeStieltjes hν
  have hF (a b : ℝ) : ν (Ioc a b) = ENNReal.ofReal (F b - F a) := by
    rw [← F.measure_Ioc, Measure.measure_cumulativeStieltjes]
  have hmF : m ≤ F.outer := by
    refine OuterMeasure.le_ofFunction.2 fun t ↦ ?_
    rw [F.length_eq]
    refine le_iInf₂ fun a b ↦ le_iInf fun hab ↦ ?_
    rw [← hF]
    exact (measure_mono fun x hx ↦ hab ⟨hx, notMem_botSet_of_lt (sub_one_lt x)⟩).trans (h a b)
  have hcar : (inferInstance : MeasurableSpace ℝ) ≤ F.outer.caratheodory := by
    rw [BorelSpace.measurable_eq (X := ℝ)]
    exact F.borel_le_measurable
  have hFν : F.outer.toMeasure hcar = ν := by
    refine Measure.ext_of_Ioc' _ _ (fun a b _ ↦ ?_) fun a b _ ↦ ?_ <;>
      rw [toMeasure_apply _ _ measurableSet_Ioc, F.outer_Ioc]
    · exact ENNReal.ofReal_ne_top
    · exact (hF a b).symm
  calc m s ≤ F.outer s := hmF s
    _ = ν s := by rw [← toMeasure_apply _ hcar hs, hFν]

end MeasureTheory.OuterMeasure

namespace StieltjesFunction

variable {Ω R : Type*} {mΩ : MeasurableSpace Ω}
  [LinearOrder R] [TopologicalSpace R] [OrderTopology R] [CompactIccSpace R]
  [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R] [DenselyOrdered R]

/-- A Stieltjes function is continuous at `x` if and only if its measure does not charge `x`. -/
theorem continuousAt_iff_measure_singleton_eq_zero (f : StieltjesFunction R) (x : R) :
    ContinuousAt f x ↔ f.measure {x} = 0 := by
  rw [f.measure_singleton, ENNReal.ofReal_eq_zero, sub_nonpos,
    f.mono.continuousAt_iff_leftLim_eq_rightLim, (f.right_continuous x).rightLim_eq]
  exact ⟨fun h ↦ h.ge, (f.mono.leftLim_le le_rfl).antisymm⟩

/-- A Stieltjes measure restricted to a set of continuity points vanishes on singletons. -/
theorem nullSingletonClass_restrict_measure (f : StieltjesFunction R) {s : Set R}
    (hf : ∀ t ∈ s, ContinuousAt f t) : NullSingletonClass (f.measure.restrict s) :=
  ⟨fun t ↦ by
    rw [Measure.restrict_apply (measurableSet_singleton t)]
    by_cases ht : t ∈ s
    · rw [singleton_inter_of_mem ht]
      exact (f.continuousAt_iff_measure_singleton_eq_zero t).1 (hf t ht)
    · rw [singleton_inter_of_notMem ht, measure_empty]⟩

/-- The Stieltjes measure of a continuous Stieltjes function vanishes on singletons. -/
theorem nullSingletonClass_measure_of_continuous (f : StieltjesFunction R)
    (hf : Continuous f) : NullSingletonClass f.measure := by
  simpa only [Measure.restrict_univ] using
    f.nullSingletonClass_restrict_measure (s := univ) (fun _ _ ↦ hf.continuousAt)

/-- Integration of a locally integrable Banach-valued function against a Stieltjes function
continuous on `(a,∞)` has a continuous accumulated integral. Jumps at or before `a` are allowed;
no bound on the total mass or integrability beyond each finite horizon is required. -/
theorem continuous_setIntegral_Ioc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : StieltjesFunction R) (a : R) (hf : ContinuousOn f (Ioi a)) {H : R → E}
    (hH : ∀ T, IntegrableOn H (Ioc a T) f.measure) :
    Continuous (fun t ↦ ∫ u in Ioc a t, H u ∂f.measure) := by
  have : NullSingletonClass (f.measure.restrict (Ioi a)) :=
    f.nullSingletonClass_restrict_measure (fun _ ht ↦ isOpen_Ioi.continuousOn_iff.mp hf ht)
  have hi : ∀ T, IntegrableOn H (Ioc a T) (f.measure.restrict (Ioi a)) := by
    intro T
    simpa only [IntegrableOn, Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self] using hH T
  simpa only [Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self] using
    MeasureTheory.continuous_integral_Ioc hi

/-- The Stieltjes measure restricted to `(a,b]` is a measurable family if evaluations inside
`[a,b]` are measurable. No uniform bound on the random interval mass is required. -/
theorem measurable_restrict_measure_Ioc {f : Ω → StieltjesFunction R} {a b : R}
    (hf : ∀ t ∈ Icc a b, Measurable fun ω ↦ f ω t) :
    Measurable fun ω ↦ (f ω).measure.restrict (Ioc a b) := by
  simpa only [toMeasure_eq_measure] using measurable_restrict_toMeasure_Ioc hf

/-- Measurable evaluations give a measurable family of locally finite Stieltjes measures.
Unlike the probability-CDF criterion, this requires neither limits at infinity nor finite
total mass. -/
theorem measurable_measure_of_measurable_eval {f : Ω → StieltjesFunction R}
    (hf : ∀ t, Measurable fun ω ↦ f ω t) : Measurable fun ω ↦ (f ω).measure := by
  simpa only [toMeasure_eq_measure] using measurable_toMeasure hf

end StieltjesFunction
