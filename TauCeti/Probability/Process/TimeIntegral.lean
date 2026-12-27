/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.MapComap
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.Probability.Process.Filtration.Progressive

/-!
# Progressive time integrals

Time integration of a strongly progressive process remains strongly progressive on the
original filtration. The integrating measure may depend on the sample, provided its restriction
to each time horizon is an s-finite kernel measurable at that horizon. This applies to signed
and Banach-valued drift integrals, without integrability in the sample variable or usual
conditions on the filtration.

The integral is the ordinary Bochner integral, including its zero value for nonintegrable
sections. Path regularity requires pathwise integrability; measurability alone makes no
continuity assertion.

For nonnegative times, a strongly progressive process whose conditional expectations relax
exponentially towards `0` is integrable jointly in the outcome and in the time in `[0, t]`
(`MeasureTheory.IsStronglyProgressive.integrable_uncurry_of_condExp_ae_eq`). This justifies the use
of Fubini's theorem for its time integrals.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Chapter 1, for progressive measurability.
-/

public section

open Function Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MeasureTheory

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Filtration ι ‹MeasurableSpace Ω›} {H : ι → Ω → E}

/-- Integration over `(a,t]` against a sample-dependent measure preserves strong
progressivity if each finite-horizon restriction is an s-finite kernel measurable at that
horizon. No pathwise or expected integrability is required. -/
theorem IsStronglyProgressive.integral_Ioc_kernel (hH : IsStronglyProgressive F H)
    (μ : Ω → Measure ι) (a : ι)
    (hμ : ∀ T, Measurable[F T] fun ω ↦ (μ ω).restrict (Ioc a T))
    (hκ : ∀ T, letI : MeasurableSpace Ω := F T
      IsSFiniteKernel (⟨fun ω ↦ (μ ω).restrict (Ioc a T), hμ T⟩ : Kernel Ω ι)) :
    IsStronglyProgressive F (fun t ω ↦ ∫ s in Ioc a t, H s ω ∂μ ω) := by
  intro T
  let : MeasurableSpace Ω := F T
  let κ : Kernel Ω ι := ⟨fun ω ↦ (μ ω).restrict (Ioc a T), hμ T⟩
  have : IsSFiniteKernel κ := hκ T
  let η : Kernel (Iic T × Ω) ι := κ.prodMkLeft (Iic T)
  have hG : StronglyMeasurable
      ({p : (Iic T × Ω) × ι | p.2 ≤ (p.1.1 : ι)}.indicator
        (fun p ↦ H (min p.2 T) p.1.2)) := by
    have hinput : Measurable (fun p : (Iic T × Ω) × ι ↦
        (⟨min p.2 T, min_le_right _ _⟩, p.1.2) : (Iic T × Ω) × ι → Iic T × Ω) :=
      ((measurable_snd.min measurable_const).subtype_mk).prodMk measurable_fst.snd
    exact ((hH T).comp_measurable hinput).indicator
      (measurableSet_le measurable_snd measurable_fst.fst.subtypeVal)
  have hm := hG.integral_kernel_prod_right' (κ := η)
  convert hm using 1
  ext p
  simp only [η, Kernel.prodMkLeft_apply, κ, Kernel.coe_mk]
  have heq (s : ι) :
      {p : (Iic T × Ω) × ι | p.2 ≤ (p.1.1 : ι)}.indicator
          (fun p ↦ H (min p.2 T) p.1.2) (p, s) =
        (Iic (p.1 : ι)).indicator (fun s ↦ H (min s T) p.2) s :=
    Set.indicator_eq_indicator (by simp) rfl
  simp_rw [heq]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioc_of_le p.1.prop]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
    rw [min_eq_left (hs.2.trans p.1.prop)]

/-- Integrating a strongly progressive process over `(a,t]` preserves strong progressivity.
No pathwise or expected integrability is required for this measurability assertion. -/
theorem IsStronglyProgressive.integral_Ioc (hH : IsStronglyProgressive F H)
    (μ : Measure ι) [SFinite μ] (a : ι) :
    IsStronglyProgressive F (fun t ω => ∫ s in Ioc a t, H s ω ∂μ) := by
  refine hH.integral_Ioc_kernel (fun _ ↦ μ) a (fun _ ↦ measurable_const) fun T ↦ ?_
  let : MeasurableSpace Ω := F T
  have heq : (⟨fun _ ↦ μ.restrict (Ioc a T), measurable_const⟩ : Kernel Ω ι) =
      Kernel.const Ω (μ.restrict (Ioc a T)) := by
    ext
    simp
  rw [heq]
  infer_instance

/-- Let `Z` be a strongly progressive process whose conditional expectations relax exponentially at
rate `a` towards `0`: for `s ≤ t`, almost surely, `E[Z t | F s] = exp (-a (t - s)) Z s`. Then `Z` is
integrable on `Ω × [0, t]` for the product of the s-finite measure `P` with any measure `μ` on
`ℝ≥0` which is finite on compact sets, for instance Lebesgue measure. The sign of `a` is arbitrary.
The hypothesis for `s = t` says that the values of `Z` are integrable, since the conditional
expectation of a function which is not integrable is `0` by convention. -/
theorem IsStronglyProgressive.integrable_uncurry_of_condExp_ae_eq {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} [SFinite P] {F : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → E}
    (hZ : IsStronglyProgressive F Z) (μ : Measure ℝ≥0) [IsFiniteMeasureOnCompacts μ] (a : ℝ)
    (h : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → P[Z t | F s] =ᵐ[P] fun ω ↦ Real.exp (-(a * (t - s))) • Z s ω)
    (t : ℝ≥0) : Integrable (uncurry fun ω s ↦ Z s ω) (P.prod (μ.restrict (Iic t))) := by
  have hm := hZ.stronglyMeasurable_uncurry.comp_measurable (measurable_swap (α := Ω) (β := ℝ≥0))
  -- The conditional expectation is a contraction in `L¹`, also if `E` is not complete: it is then
  -- `0`, except for the functions which are already measurable.
  have hcond (s t : ℝ≥0) : Integrable (P[Z t | F s]) P ∧
      ∫ ω, ‖(P[Z t | F s]) ω‖ ∂P ≤ ∫ ω, ‖Z t ω‖ ∂P := by
    by_cases hE : CompleteSpace E
    · exact ⟨integrable_condExp, integral_norm_condExp_le _⟩
    by_cases hσ : SigmaFinite (P.trim (F.le s))
    swap
    · simpa [condExp_of_not_sigmaFinite (F.le s) hσ] using
        integral_nonneg fun ω ↦ norm_nonneg (Z t ω)
    by_cases hZt : StronglyMeasurable[F s] (Z t)
    · by_cases hint : Integrable (Z t) P
      · rw [condExp_of_stronglyMeasurable (F.le s) hZt hint]
        exact ⟨hint, le_rfl⟩
      · simpa [condExp_of_not_integrable hint] using
          integral_nonneg fun ω ↦ norm_nonneg (Z t ω)
    · have heq := condExp_ae_eq_zero_of_not_completeSpace (μ := P) hE hZt
      refine ⟨(integrable_zero _ _ _).congr heq.symm, ?_⟩
      rw [integral_congr_ae (heq.mono fun ω hω ↦ congrArg norm hω)]
      simpa using integral_nonneg fun ω ↦ norm_nonneg (Z t ω)
  have hi (t : ℝ≥0) : Integrable (Z t) P := by
    simpa using (hcond t t).1.congr (h (le_refl t))
  -- The `L¹` norms at times `u ≤ t` are controlled by the one at time `t`.
  refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨ae_of_all _ hi, ?_⟩
  refine IntegrableOn.of_bound measure_Iic_lt_top hm.norm.integral_prod_left'.aestronglyMeasurable
    (Real.exp (|a| * t) * ∫ ω, ‖Z t ω‖ ∂P) (ae_restrict_of_forall_mem measurableSet_Iic
      fun u (hu : u ≤ t) ↦ ?_)
  have hut : (0 : ℝ) ≤ t - u := sub_nonneg.2 (mod_cast hu)
  have hle : Real.exp (-(a * (t - u))) * ∫ ω, ‖Z u ω‖ ∂P ≤ ∫ ω, ‖Z t ω‖ ∂P := by
    refine le_of_eq_of_le ?_ (hcond u t).2
    rw [integral_congr_ae ((h hu).mono fun ω h ↦ congrArg norm h), ← integral_const_mul]
    simp only [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [Real.norm_of_nonneg (by positivity)]
  calc ∫ ω, ‖Z u ω‖ ∂P
      = Real.exp (a * (t - u)) * (Real.exp (-(a * (t - u))) * ∫ ω, ‖Z u ω‖ ∂P) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (|a| * t) * ∫ ω, ‖Z t ω‖ ∂P := by
        gcongr
        · exact le_abs_self a
        · simp

end MeasureTheory
