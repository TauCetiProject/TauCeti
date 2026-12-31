/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Process.Stopping
public import TauCeti.Probability.Process.Filtration.Progressive
public import TauCeti.Probability.Process.TimeMeasure
import Mathlib.Probability.Kernel.Composition.MapComap
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Progressive time integrals

Time integration of a strongly progressive process remains strongly progressive on the
original filtration. The integrating measure may depend on the sample, provided its restriction
to each time horizon is an s-finite kernel measurable at that horizon. This applies to signed
and Banach-valued drift integrals, without integrability in the sample variable or usual
conditions on the filtration. The integrals run over all times up to `t`, or over `(a, t]`. For
Lebesgue measure on `(0, t]` see `MeasureTheory.IsStronglyProgressive.integral_timeMeasure`, and
`MeasureTheory.IsStronglyProgressive.stronglyAdapted_integral_timeMeasure_min` for the integral
stopped at a fixed time.
Stopping the integral over all times up to `t` at `τ`, for a measure that does not depend on the
sample, gives the integral over the times up to `t` and up to `τ`
(`MeasureTheory.stoppedProcess_setIntegral_Iic`).

For an integrand that also depends on a point of a space `E`, strongly measurable for the product of
the progressive σ-algebra with the σ-algebra of `E`, the integral over a set of points `(s, z)` with
`s ≤ t`, against an s-finite kernel known at the time `t`, is known at the time `t`
(`MeasureTheory.Filtration.stronglyMeasurable_setIntegral_kernel_of_progressive`).

The integral is the ordinary Bochner integral, including its zero value for nonintegrable
sections. Path regularity requires pathwise integrability; measurability alone makes no
continuity assertion.

The last result concerns a fixed s-finite measure on the outcomes and a fixed measure on `ℝ≥0`
which is finite on `[0, t]`, for a fixed time `t`. For their product, a jointly a.e. strongly
measurable process `Z` such that the conditional expectations of `Z t` relax exponentially towards
`0` is integrable jointly in the outcome and in the time in `[0, t]`
(`MeasureTheory.AEStronglyMeasurable.integrable_uncurry_of_condExp_ae_eq`). This justifies the use
of Fubini's theorem for its time integrals.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Chapter 1, for progressive measurability.
-/

public section

open Function Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MeasureTheory

/-- The process `t ↦ ∫ s in Iic t, H s ∂μ` stopped at `τ` is at time `t` the integral of `H` over
the times `s` with `s ≤ t` and `s ≤ τ`. Neither `H` nor `τ` need be measurable. -/
theorem stoppedProcess_setIntegral_Iic {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι]
    [MeasurableSpace ι] [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure ι) (H : ι → Ω → E)
    (τ : Ω → WithTop ι) (t : ι) (ω : Ω) :
    stoppedProcess (fun t ω ↦ ∫ s in Iic t, H s ω ∂μ) τ t ω =
      ∫ s in {s | s ≤ t ∧ (s : WithTop ι) ≤ τ ω}, H s ω ∂μ := by
  have hset : {s | s ≤ t ∧ (s : WithTop ι) ≤ τ ω} = Iic (min (t : WithTop ι) (τ ω)).untopA := by
    ext s
    rw [mem_Iic, WithTop.le_untopA_iff (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)),
      le_min_iff, WithTop.coe_le_coe, mem_ofPred_eq]
  rw [hset, stoppedProcess]

/-- **Integrals of progressive integrands up to the time `t` are known at the time `t`.** Let `κ` be
an s-finite kernel from `Ω` to `ι × E` which is known at the time `t`, and let `K` be a measurable
set of points `(s, z)` of `ι × E` with `s ≤ t`. Then the integral over `K` against `κ ω` of an
integrand strongly measurable for the product of the progressive σ-algebra with the σ-algebra of `E`
is strongly `ℱ t`-measurable in `ω`. By `MeasureTheory.Filtration.predictable_le_progressive` this
applies to predictable integrands. -/
theorem Filtration.stronglyMeasurable_setIntegral_kernel_of_progressive
    {ι Ω E G : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] [LinearOrder ι]
    [TopologicalSpace ι] [ClosedIicTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (ℱ : Filtration ι mΩ) {t : ι} {κ : @Kernel Ω (ι × E) (ℱ t) _} [IsSFiniteKernel κ]
    {f : (ι × Ω) × E → G} (hf : StronglyMeasurable[ℱ.progressive.prod inferInstance] f)
    {K : Set (ι × E)} (hK : MeasurableSet K) (hKt : K ⊆ Iic t ×ˢ univ) :
    StronglyMeasurable[ℱ t] fun ω ↦ ∫ z in K, f ((z.1, ω), z.2) ∂κ ω := by
  -- On `K` the integrand is that of `f` at the time `min s t`, where it is known at the time `t`.
  have h (ω : Ω) : ∫ z in K, f ((z.1, ω), z.2) ∂κ ω =
      ∫ z, f ((min z.1 t, ω), z.2) ∂(κ ω).restrict K :=
    setIntegral_congr_fun hK fun z hz ↦ by simp only [min_eq_left (hKt hz).1.out]
  simp only [h]
  have hi := ℱ.measurable_inclusion_progressive t
  let _ : MeasurableSpace Ω := ℱ t
  have hmin : Measurable fun s : ι ↦ (⟨min s t, min_le_right s t⟩ : Iic t) := by
    simp only [min_def]
    exact (Measurable.ite measurableSet_Iic measurable_id measurable_const).subtype_mk
  have hm : StronglyMeasurable fun p : Ω × (ι × E) ↦ f ((min p.2.1 t, p.1), p.2.2) :=
    hf.comp_measurable ((hi.comp ((hmin.comp measurable_snd.fst).prodMk measurable_fst)).prodMk
      measurable_snd.snd)
  exact hm.integral_kernel_prod_right' (κ := κ.restrict hK)

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Filtration ι ‹MeasurableSpace Ω›} {H : ι → Ω → E}

/-- Integration over all times up to `t` against a sample-dependent measure preserves strong
progressivity if each finite-horizon restriction is an s-finite kernel measurable at that
horizon. No pathwise or expected integrability is required. -/
theorem IsStronglyProgressive.integral_Iic_kernel (hH : IsStronglyProgressive F H)
    (μ : Ω → Measure ι)
    (hμ : ∀ T, Measurable[F T] fun ω ↦ (μ ω).restrict (Iic T))
    (hκ : ∀ T, letI : MeasurableSpace Ω := F T
      IsSFiniteKernel (⟨fun ω ↦ (μ ω).restrict (Iic T), hμ T⟩ : Kernel Ω ι)) :
    IsStronglyProgressive F (fun t ω ↦ ∫ s in Iic t, H s ω ∂μ ω) := by
  intro T
  let : MeasurableSpace Ω := F T
  let κ : Kernel Ω ι := ⟨fun ω ↦ (μ ω).restrict (Iic T), hμ T⟩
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
    inter_eq_left.2 (Iic_subset_Iic.2 p.1.prop)]
  exact setIntegral_congr_fun measurableSet_Iic fun s hs ↦ by
    rw [min_eq_left (hs.trans p.1.prop)]

/-- Integration over `(a,t]` against a sample-dependent measure preserves strong
progressivity if each finite-horizon restriction is an s-finite kernel measurable at that
horizon. No pathwise or expected integrability is required. -/
theorem IsStronglyProgressive.integral_Ioc_kernel (hH : IsStronglyProgressive F H)
    (μ : Ω → Measure ι) (a : ι)
    (hμ : ∀ T, Measurable[F T] fun ω ↦ (μ ω).restrict (Ioc a T))
    (hκ : ∀ T, letI : MeasurableSpace Ω := F T
      IsSFiniteKernel (⟨fun ω ↦ (μ ω).restrict (Ioc a T), hμ T⟩ : Kernel Ω ι)) :
    IsStronglyProgressive F (fun t ω ↦ ∫ s in Ioc a t, H s ω ∂μ ω) := by
  have h (T : ι) (ω : Ω) :
      ((μ ω).restrict (Ioi a)).restrict (Iic T) = (μ ω).restrict (Ioc a T) := by
    rw [Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
  simpa only [h] using hH.integral_Iic_kernel (fun ω ↦ (μ ω).restrict (Ioi a))
    (by simpa only [h] using hμ) (by simpa only [h] using hκ)

/-- Integrating a strongly progressive process over all times up to `t` preserves strong
progressivity. No pathwise or expected integrability is required for this measurability
assertion. -/
theorem IsStronglyProgressive.integral_Iic (hH : IsStronglyProgressive F H)
    (μ : Measure ι) [SFinite μ] :
    IsStronglyProgressive F (fun t ω ↦ ∫ s in Iic t, H s ω ∂μ) := by
  refine hH.integral_Iic_kernel (fun _ ↦ μ) (fun _ ↦ measurable_const) fun T ↦ ?_
  let : MeasurableSpace Ω := F T
  have heq : (⟨fun _ ↦ μ.restrict (Iic T), measurable_const⟩ : Kernel Ω ι) =
      Kernel.const Ω (μ.restrict (Iic T)) := by
    ext
    simp
  rw [heq]
  infer_instance

/-- Integrating a strongly progressive process over `(a,t]` preserves strong progressivity.
No pathwise or expected integrability is required for this measurability assertion. -/
theorem IsStronglyProgressive.integral_Ioc (hH : IsStronglyProgressive F H)
    (μ : Measure ι) [SFinite μ] (a : ι) :
    IsStronglyProgressive F (fun t ω => ∫ s in Ioc a t, H s ω ∂μ) := by
  have h (t : ι) : (μ.restrict (Ioi a)).restrict (Iic t) = μ.restrict (Ioc a t) := by
    rw [Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
  simpa only [h] using hH.integral_Iic (μ.restrict (Ioi a))

/-- The time integral `t ↦ ∫ s in (0, t], H s` of a strongly progressive process is strongly
progressive. No integrability is required. -/
theorem IsStronglyProgressive.integral_timeMeasure {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {H : ℝ≥0 → Ω → E} (hH : IsStronglyProgressive F H) :
    IsStronglyProgressive F fun t ω ↦ ∫ s, H s ω ∂TauCeti.Probability.timeMeasure t := by
  simpa only [TauCeti.Probability.timeMeasure_eq_nnvolume_restrict] using
    hH.integral_Ioc TauCeti.nnvolume 0

/-- The time integral `t ↦ ∫ s in (0, min t T], H s` of a strongly progressive process, stopped at a
fixed time `T`, is strongly adapted. No integrability is required. -/
theorem IsStronglyProgressive.stronglyAdapted_integral_timeMeasure_min
    {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {H : ℝ≥0 → Ω → E} (hH : IsStronglyProgressive F H)
    (T : ℝ≥0) :
    StronglyAdapted F fun t ω ↦ ∫ s, H s ω ∂TauCeti.Probability.timeMeasure (min t T) := fun t ↦
  (hH.integral_timeMeasure.stronglyAdapted (min t T)).mono (F.mono (min_le_left t T))

/-- Let `P` be an s-finite measure on `Ω`, and let `μ` be a measure on `ℝ≥0` which is finite on
`[0, t]`, for instance Lebesgue measure. Let `Z` be a process which is a.e. strongly measurable
on `Ω × [0, t]` for the product of `P` and `μ`, and such that the conditional expectations of `Z t`
relax exponentially at rate `a` towards `0`: for `s ≤ t`, almost surely,
`E[Z t | F s] = exp (-a (t - s)) Z s`. Then `Z` is integrable on `Ω × [0, t]` for this product. The
process need not be adapted: the σ-algebras `F s` only enter through the relaxation, and they need
not form a filtration. The sign of `a` is arbitrary. The relaxation implies that `Z s` is integrable
for `s ≤ t`, since conditional expectations are. -/
theorem AEStronglyMeasurable.integrable_uncurry_of_condExp_ae_eq {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} [SFinite P] {F : ℝ≥0 → MeasurableSpace Ω} {Z : ℝ≥0 → Ω → E} {μ : Measure ℝ≥0}
    {t : ℝ≥0} [IsFiniteMeasure (μ.restrict (Iic t))]
    (hZ : AEStronglyMeasurable (uncurry fun ω s ↦ Z s ω) (P.prod (μ.restrict (Iic t)))) (a : ℝ)
    (h : ∀ ⦃s : ℝ≥0⦄, s ≤ t → P[Z t | F s] =ᵐ[P] fun ω ↦ Real.exp (-(a * (t - s))) • Z s ω) :
    Integrable (uncurry fun ω s ↦ Z s ω) (P.prod (μ.restrict (Iic t))) := by
  have hi (u : ℝ≥0) (hu : u ≤ t) : Integrable (Z u) P :=
    (integrable_fun_smul_iff (Real.exp_ne_zero _) _).1 (integrable_condExp'.congr (h hu))
  -- The conditional expectation is a contraction in `L¹`, so the `L¹` norms at times `u ≤ t` are
  -- controlled by the one at time `t`.
  refine (integrable_prod_iff' hZ).2 ⟨ae_restrict_of_forall_mem measurableSet_Iic hi, ?_⟩
  refine Integrable.of_bound hZ.norm.prod_swap.integral_prod_right'
    (Real.exp (|a| * t) * ∫ ω, ‖Z t ω‖ ∂P) (ae_restrict_of_forall_mem measurableSet_Iic
      fun u (hu : u ≤ t) ↦ ?_)
  have hut : (0 : ℝ) ≤ t - u := sub_nonneg.2 (mod_cast hu)
  have hle : Real.exp (-(a * (t - u))) * ∫ ω, ‖Z u ω‖ ∂P ≤ ∫ ω, ‖Z t ω‖ ∂P := by
    refine le_of_eq_of_le ?_ (integral_norm_condExp_le' (m := F u) (Z t))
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
