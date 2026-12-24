/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Condexp
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext

/-!
# Almost-everywhere properties of conditional expectation kernels

An ambient almost-sure property holds under almost every conditional law.
A measurable observable of the conditioning σ-algebra is almost surely
constant under the conditional law, with its value at the conditioning point; in
particular an event of the conditioning σ-algebra has conditional probability
`1_A(x)`. Averaging the conditional laws reconstructs the measure and its integrals,
and the conditional expectations of measurable indicators determine the kernel
almost everywhere. When the conditioning σ-algebra is trivial for a probability
measure, almost every conditional law is the measure itself.

`Measurable.ae_of_ae_condExpKernel` transfers an almost sure property from the
conditional laws to the original measure. The parameter can depend on the
conditioning point.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X]
  [StandardBorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- A conditional kernel is almost surely concentrated on a single value of each
measurable observable of the conditioning σ-algebra. -/
theorem ae_ae_eq_condExpKernel_of_measurable {Y : Type*} [MeasurableSpace Y]
    [MeasurableEq Y] {f : X → Y} (hm : m ≤ mX) (hf : Measurable[m] f) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂condExpKernel μ m x, f y = f x := by
  apply ae_of_ae_trim hm
  refine Measure.ae_ae_of_ae_compProd (p := fun z : X × X ↦ f z.2 = f z.1) ?_
  rw [compProd_trim_condExpKernel hm]
  have h₁ : @Measurable (X × X) Y (m.prod mX) _ (f ∘ Prod.fst) := hf.comp measurable_fst
  have h₂ : @Measurable (X × X) Y (m.prod mX) _ (f ∘ Prod.snd) :=
    (hf.mono hm le_rfl).comp measurable_snd
  let : MeasurableSpace (X × X) := m.prod mX
  exact (ae_map_iff ((measurable_id'' hm).prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun h₂ h₁)).2 (Eventually.of_forall fun _ ↦ rfl)

/-- Every ambient almost-sure property also holds almost surely for almost every
conditional measure. -/
theorem ae_ae_condExpKernel {p : X → Prop} (hm : m ≤ mX) (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂condExpKernel μ m x, p y := by
  apply ae_of_ae_trim hm
  apply Measure.ae_ae_of_ae_comp (κ := condExpKernel μ m)
  rw [condExpKernel_comp_trim hm]
  exact hp

/-- An event of the conditioning σ-algebra has conditional probability `1_A(x)` at almost
every `x`. -/
theorem ae_condExpKernel_apply_eq_indicator (hm : m ≤ mX) {A : Set X}
    (hA : MeasurableSet[m] A) :
    ∀ᵐ x ∂μ, condExpKernel μ m x A = A.indicator 1 x := by
  have hf : Measurable[m] (A.indicator (1 : X → ℝ≥0∞)) :=
    Measurable.indicator (m := m) measurable_const hA
  filter_upwards [ae_ae_eq_condExpKernel_of_measurable (μ := μ) hm hf] with x h
  rw [← lintegral_indicator_one (hm A hA), lintegral_congr_ae h, lintegral_const, measure_univ,
    mul_one]

/-- Each measurable event has measure equal to its average over the conditional laws. -/
theorem measure_eq_lintegral_condExpKernel (hm : m ≤ mX) {s : Set X} (hs : MeasurableSet s) :
    μ s = ∫⁻ x, condExpKernel μ m x s ∂μ := by
  have h := congrArg (fun ν : Measure X ↦ ν s) (condExpKernel_comp_trim (μ := μ) hm)
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_trim hm (Kernel.measurable_coe _ hs)] at h
  exact h.symm

/-- The average of the conditional laws, regarded as a kernel on the ambient σ-algebra, is the
measure. Compare `condExpKernel_comp_trim`, which averages over the trimmed measure. -/
theorem comap_condExpKernel_comp (hm : m ≤ mX) :
    ((condExpKernel μ m).comap id (measurable_id'' hm) : Kernel X X) ∘ₘ μ = μ := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), measure_eq_lintegral_condExpKernel hm hs]
  simp only [Kernel.comap_apply, id_eq]

/-- Suppose `f` is measurable for the sub-σ-algebra `m` and its target has measurable
equality. Assume that the event `{x | p x (f x)}` is measurable. If `p y (f x)` holds
for almost every `y` under almost every conditional law at `x`, then `p x (f x)` holds
almost everywhere under the original measure. -/
theorem _root_.Measurable.ae_of_ae_condExpKernel
    {Y : Type*} [MeasurableSpace Y] [MeasurableEq Y] {f : X → Y} {p : X → Y → Prop}
    (hf : Measurable[m] f) (hm : m ≤ mX) (hp : MeasurableSet {x | p x (f x)})
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂condExpKernel μ m x, p y (f x)) :
    ∀ᵐ x ∂μ, p x (f x) := by
  have hs : MeasurableSet {x | ¬p x (f x)} := hp.compl
  rw [ae_iff, measure_eq_lintegral_condExpKernel hm hs]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [h, ae_ae_eq_condExpKernel_of_measurable (μ := μ) hm hf] with x hx he
  exact (ae_iff (p := fun y ↦ p y (f y))).mp
    ((hx.and he).mono fun y hy ↦ (congrArg (p y) hy.2).mpr hy.1)

/-- The integral of an integrable function is the average of its conditional integrals. -/
theorem integral_eq_integral_condExpKernel (hm : m ≤ mX) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : X → F} (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∫ x, ∫ y, f y ∂condExpKernel μ m x ∂μ := by
  rw [← integral_condExp hm]
  exact integral_congr_ae (condExp_ae_eq_integral_condExpKernel hm hf)

/-- The conditional expectations of measurable indicators determine an almost surely
probability-valued family up to almost-everywhere equality with the conditional expectation
kernel. -/
theorem ae_eq_condExpKernel_of_indicator (hm : m ≤ mX) {ν : X → Measure X}
    (hν : ∀ᵐ x ∂μ, IsProbabilityMeasure (ν x))
    (h : ∀ s : Set X, MeasurableSet s →
      μ[s.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ] fun x ↦ (ν x).real s) :
    ∀ᵐ x ∂μ, ν x = condExpKernel μ m x := by
  classical
  let Q (x : X) : ProbabilityMeasure X := ⟨condExpKernel μ m x, inferInstance⟩
  let P (x : X) : ProbabilityMeasure X :=
    if hx : IsProbabilityMeasure (ν x) then ⟨ν x, hx⟩ else Q x
  have he : P =ᵐ[μ] Q := by
    apply ProbabilityMeasure.ae_eq_of_forall_apply_ae_eq
    intro s hs
    have hi : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const _).indicator hs
    filter_upwards [hν, h s hs, condExp_ae_eq_integral_condExpKernel hm hi] with x hprob hx hy
    have hm : (ν x) s = condExpKernel μ m x s :=
      (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1
        (hx.symm.trans (hy.trans (integral_indicator_one hs)))
    simpa [P, hprob, Q] using hm
  filter_upwards [hν, he] with x hprob hx
  simpa [P, hprob, Q] using congrArg (fun p : ProbabilityMeasure X ↦ (p : Measure X)) hx

/-- If every event of the conditioning σ-algebra is null or conull for a probability measure,
almost every conditional law is the measure itself. -/
theorem ae_condExpKernel_eq_of_forall_zero_or_one {μ : Measure X} [IsProbabilityMeasure μ]
    (hm : m ≤ mX) (h : ∀ s, MeasurableSet[m] s → μ s = 0 ∨ μ s = 1) :
    ∀ᵐ x ∂μ, condExpKernel μ m x = μ := by
  refine (ae_eq_condExpKernel_of_indicator (ν := fun _ ↦ μ) hm (.of_forall fun _ ↦ inferInstance)
    fun s hs ↦ ?_).mono fun _ hx ↦ hx.symm
  exact (MeasureTheory.condExp_ae_eq_integral_of_forall_zero_or_one hm h _).trans
    (.of_forall fun _ ↦ integral_indicator_one hs)

end TauCeti.Probability
