/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Predictable.Field
import TauCeti.MeasureTheory.Function.Lp.DenseSpan
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Elementary predictable fields and their density

The elementary fields on time and a space `E` are the finite sums of the fields
`1_{(r, r']}(s) a(ω) 1_A(y)`, where `a` is bounded and known at the time `r` and `A ⊆ E` is a
measurable set of finite measure. Their integral against a noise on `ℝ≥0 × E`, such as a white noise
or a compensated Poisson random measure, is a finite sum.

For a σ-finite measure on `E`, every predictable field of finite mean energy is the limit in mean
energy of elementary fields, because the rectangles `(r, r'] × B × A`, with `B ∈ ℱ r` and `A` of
finite measure, generate the predictable σ-algebra on `(0, T] × Ω × E`. So an isometry on the
elementary fields extends to the predictable fields of finite mean energy.

## Main definitions

* `MeasureTheory.Filtration.elementaryField ℱ ν`: the space of the elementary fields.

## Main results

* `MeasureTheory.Measure.integral_step_mul_step`: the integral of the product of two of the fields
  `1_{(r, r']}(s) a(ω) 1_A(y)`.
* `MeasureTheory.Filtration.elementaryField.induction_on`: induction on elementary fields.
* `MeasureTheory.Filtration.elementaryField.isPredictableField`: elementary fields are predictable.
* `MeasureTheory.Filtration.elementaryField.memLp`: elementary fields are in every `Lᵖ` up to each
  horizon.
* `MeasureTheory.Filtration.elementaryField.integrable_section`: at each sample point, elementary
  fields are integrable in time and space.
* `MeasureTheory.Filtration.elementaryField.exists_mem_lintegral_fieldEnergy_sub_lt`: density of the
  elementary fields among the predictable fields of finite mean energy.
* `MeasureTheory.Filtration.elementaryField.exists_seq_forall_tendsto_lintegral_fieldEnergy_sub`: a
  predictable field whose mean energy is finite up to every horizon is the limit of one sequence of
  elementary fields in mean energy up to every horizon.

## References

* J. B. Walsh, *An introduction to stochastic partial differential equations*, École d'Été de
  Probabilités de Saint-Flour XIV, Lecture Notes in Mathematics 1180, Springer, 1986, Chapter 2.
-/

public section

open TauCeti Set Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-- The integral of the product of two fields of the form `1_{(r, r']}(s) a(ω) 1_A(y)` over
`(0, T] × Ω × E`. -/
theorem Measure.integral_step_mul_step {E Ω : Type*} [MeasurableSpace E]
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) [SFinite P] (ν : Measure E) [SFinite ν]
    (r r' u u' T : ℝ≥0) (a b : Ω → ℝ) {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫ z : (ℝ≥0 × Ω) × E, (Ioc r r').indicator 1 z.1.1 * a z.1.2 * A.indicator 1 z.2 *
        ((Ioc u u').indicator 1 z.1.1 * b z.1.2 * B.indicator 1 z.2)
        ∂((Probability.timeMeasure T).prod P).prod ν =
      (Probability.timeMeasure T).real (Ioc r r' ∩ Ioc u u') * (∫ ω, a ω * b ω ∂P) *
        ν.real (A ∩ B) := by
  have hprod : ∀ z : (ℝ≥0 × Ω) × E, (Ioc r r').indicator 1 z.1.1 * a z.1.2 *
      A.indicator 1 z.2 * ((Ioc u u').indicator 1 z.1.1 * b z.1.2 * B.indicator 1 z.2) =
      (Ioc r r' ∩ Ioc u u').indicator 1 z.1.1 * (a z.1.2 * b z.1.2) *
        (A ∩ B).indicator (1 : E → ℝ) z.2 := fun z ↦ by
    simp only [inter_indicator_one, Pi.mul_apply]; ring
  simp only [hprod]
  rw [integral_prod_mul (μ := (Probability.timeMeasure T).prod P) (ν := ν)
    (fun q ↦ (Ioc r r' ∩ Ioc u u').indicator 1 q.1 * (a q.2 * b q.2)),
    integral_prod_mul (μ := Probability.timeMeasure T) (ν := P) _ (fun ω ↦ a ω * b ω),
    integral_indicator_one (measurableSet_Ioc.inter measurableSet_Ioc),
    integral_indicator_one (hA.inter hB)]

namespace Filtration

variable {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ν : Measure E} {ℱ : Filtration ℝ≥0 mΩ} {f g : ℝ≥0 → E → Ω → ℝ} {T : ℝ≥0}

/-- The space of the **elementary fields**: the linear span of the fields
`1_{(r, r']}(s) a(ω) 1_A(y)`, for `r ≤ r'`, a bounded `ℱ r`-measurable `a` and a measurable set `A`
of finite measure. -/
def elementaryField (ℱ : Filtration ℝ≥0 mΩ) (ν : Measure E) : Submodule ℝ (ℝ≥0 → E → Ω → ℝ) :=
  Submodule.span ℝ {f | ∃ r r' : ℝ≥0, r ≤ r' ∧ ∃ a : Ω → ℝ, (∃ C, ∀ ω, |a ω| ≤ C) ∧
    Measurable[ℱ r] a ∧ ∃ A : Set E, MeasurableSet A ∧ ν A ≠ ∞ ∧
      f = fun s y ω ↦ (Ioc r r').indicator 1 s * a ω * A.indicator 1 y}

/-- The defining formula of the space of elementary fields. -/
theorem elementaryField_def (ℱ : Filtration ℝ≥0 mΩ) (ν : Measure E) :
    ℱ.elementaryField ν =
      Submodule.span ℝ {f | ∃ r r' : ℝ≥0, r ≤ r' ∧ ∃ a : Ω → ℝ, (∃ C, ∀ ω, |a ω| ≤ C) ∧
        Measurable[ℱ r] a ∧ ∃ A : Set E, MeasurableSet A ∧ ν A ≠ ∞ ∧
          f = fun s y ω ↦ (Ioc r r').indicator 1 s * a ω * A.indicator 1 y} :=
  (rfl)

namespace elementaryField

/-- The field `1_{(r, r']}(s) a(ω) 1_A(y)`, for `a` bounded and known at the time `r`, and `A`
measurable of finite measure, is elementary. -/
theorem step_mem {r r' : ℝ≥0} (h : r ≤ r') {a : Ω → ℝ} (hC : ∃ C, ∀ ω, |a ω| ≤ C)
    (ha : Measurable[ℱ r] a) {A : Set E} (hA : MeasurableSet A) (hνA : ν A ≠ ∞) :
    (fun s y ω ↦ (Ioc r r').indicator 1 s * a ω * A.indicator 1 y) ∈ ℱ.elementaryField ν :=
  Submodule.subset_span ⟨r, r', h, a, hC, ha, A, hA, hνA, rfl⟩

/-- **Induction on elementary fields.** A property of the elementary fields holds for all of them if
it holds for the fields `1_{(r, r']}(s) a(ω) 1_A(y)`, with `a` and `A` as in `step_mem`, and for
zero, and is preserved by sums and constant multiples. -/
@[elab_as_elim]
theorem induction_on {motive : ∀ f, f ∈ ℱ.elementaryField ν → Prop} (hf : f ∈ ℱ.elementaryField ν)
    (step : ∀ (r r' : ℝ≥0) (h : r ≤ r') (a : Ω → ℝ) (hC : ∃ C, ∀ ω, |a ω| ≤ C)
      (ha : Measurable[ℱ r] a) (A : Set E) (hA : MeasurableSet A) (hνA : ν A ≠ ∞),
      motive _ (step_mem h hC ha hA hνA))
    (zero : motive 0 (zero_mem _))
    (add : ∀ f g hf hg, motive f hf → motive g hg → motive (f + g) (add_mem hf hg))
    (smul : ∀ (c : ℝ) f hf, motive f hf → motive (c • f) (Submodule.smul_mem _ c hf)) :
    motive f hf := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨r, r', h, a, hC, ha, A, hA, hνA, rfl⟩ := hf
    exact step r r' h a hC ha A hA hνA
  | zero => exact zero
  | add f g hf hg h h' => exact add f g hf hg h h'
  | smul c f hf h => exact smul c f hf h

/-- Elementary fields are predictable. -/
theorem isPredictableField (hf : f ∈ ℱ.elementaryField ν) : IsPredictableField ℱ f := by
  induction hf using elementaryField.induction_on with
  | step r r' _ a _ ha A hA _ =>
    exact (IsPredictableField.of_isStronglyPredictable
      (isStronglyPredictable_indicator_Ioc_mul ha.stronglyMeasurable r')).mul
      (.of_measurable ((measurable_one.indicator hA).comp measurable_snd))
  | zero => exact .zero
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact hf.const_smul c

/-- Elementary fields are in `Lᵖ` in time, sample point and space, for every exponent `p`. -/
theorem memLp [IsFiniteMeasure P] (hf : f ∈ ℱ.elementaryField ν) (T : ℝ≥0) (p : ℝ≥0∞) :
    MemLp (fun z : (ℝ≥0 × Ω) × E ↦ f z.1.1 z.2 z.1.2) p
      (((Probability.timeMeasure T).prod P).prod ν) := by
  induction hf using elementaryField.induction_on with
  | step r r' _ a haC ha A hA hνA =>
    obtain ⟨C, hC⟩ := haC
    exact (((memLp_const (1 : ℝ)).indicator measurableSet_Ioc.nullMeasurableSet).mul_prod
      (.of_bound (ha.mono (ℱ.le r) le_rfl).aestronglyMeasurable C (.of_forall hC))).mul_prod
      (memLp_indicator_const p hA.nullMeasurableSet (1 : ℝ) (.inr hνA))
  | zero => exact MemLp.zero
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact hf.const_smul c

/-- The sections of an elementary field are integrable in time and space. -/
theorem integrable_section (hf : f ∈ ℱ.elementaryField ν) (ω : Ω) :
    Integrable (fun z : ℝ≥0 × E ↦ f z.1 z.2 ω) (nnvolume.prod ν) := by
  induction hf using elementaryField.induction_on with
  | step r r' _ a _ _ A hA hνA =>
    exact Integrable.mul_prod (f := fun s ↦ (Ioc r r').indicator 1 s * a ω)
      (((integrable_indicator_iff measurableSet_Ioc).2
        (integrableOn_const (by simp))).mul_const _)
      ((integrable_indicator_iff hA).2 (integrableOn_const hνA))
  | zero => exact integrable_zero _ _ _
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact hf.const_mul c

/-- The indicator of `R × A`, for `R` an elementary predictable set and `A` a set of finite measure,
is an elementary field up to a null set. -/
private theorem exists_mem_ae_eq_rectangle (P : Measure Ω) (T : ℝ≥0)
    {R : Set (ℝ≥0 × Ω)} (hR : R ∈ ℱ.elementarySets) {A : Set E} (hA : MeasurableSet A)
    (hνA : ν A < ∞) :
    ∃ f ∈ ℱ.elementaryField ν, (fun z : (ℝ≥0 × Ω) × E ↦ f z.1.1 z.2 z.1.2)
      =ᵐ[((Probability.timeMeasure T).prod P).prod ν] (R ×ˢ A).indicator 1 := by
  rcases ℱ.mem_elementarySets_iff.1 hR with ⟨B, -, rfl⟩ | ⟨s, t, B, hB, rfl⟩
  · refine ⟨0, zero_mem _, ?_⟩
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (Probability.ae_mem_Ioc_timeMeasure_prod P T)] with z hz
    simp [hz.1.ne']
  · rcases le_total s t with hst | hts
    · refine ⟨_, step_mem hst (a := B.indicator fun _ ↦ 1)
        ⟨1, fun ω ↦ by by_cases h : ω ∈ B <;> simp [h]⟩
        ((measurable_const : Measurable[ℱ s] fun _ ↦ (1 : ℝ)).indicator hB) hA hνA.ne,
        .of_forall fun z ↦ ?_⟩
      obtain ⟨⟨r, ω⟩, y⟩ := z
      rw [indicator_prod_one, indicator_prod_one]
      rfl
    · refine ⟨0, zero_mem _, .of_forall fun z ↦ ?_⟩
      simp [Ioc_eq_empty hts.not_gt]

/-- A field as a function of `((s, ω), y)`, linearly in the field. -/
private def uncurryField : (ℝ≥0 → E → Ω → ℝ) →ₗ[ℝ] ((ℝ≥0 × Ω) × E → ℝ) where
  toFun f z := f z.1.1 z.2 z.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [MeasurableSpace E] in
private theorem uncurryField_apply (f : ℝ≥0 → E → Ω → ℝ) :
    uncurryField f = fun z ↦ f z.1.1 z.2 z.1.2 :=
  rfl

/-- **Density of the elementary fields.** A predictable field of finite mean energy is approximated
in mean energy by elementary fields. -/
theorem exists_mem_lintegral_fieldEnergy_sub_lt [IsFiniteMeasure P] [SigmaFinite ν]
    (hg : IsPredictableField ℱ g) (hfin : ∫⁻ ω, ν.fieldEnergy g T ω ∂P ≠ ∞) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ f ∈ ℱ.elementaryField ν, ∫⁻ ω, ν.fieldEnergy (f - g) T ω ∂P < ε := by
  set μ := ((Probability.timeMeasure T).prod P).prod ν
  let m : MeasurableSpace ((ℝ≥0 × Ω) × E) := ℱ.predictable.prod inferInstance
  have hm : m ≤ Prod.instMeasurableSpace :=
    MeasurableSpace.prod_mono ℱ.predictable_le_prod le_rfl
  let 𝒞 : Set (Set ((ℝ≥0 × Ω) × E)) :=
    image2 (· ×ˢ ·) ℱ.elementarySets {A | MeasurableSet A ∧ ν A < ∞}
  have hgen : m = _ := ℱ.predictable_prod_eq_generateFrom ν
  have hS : ∀ s ∈ 𝒞, MeasurableSet[m] s := fun s hs ↦
    hgen ▸ MeasurableSpace.measurableSet_generateFrom hs
  have hV : ∀ s ∈ 𝒞, μ.trim hm s ≠ ∞ → ∀ c ∈ ({1} : Set ℝ),
      ∃ f ∈ (ℱ.elementaryField ν).map uncurryField, f =ᵐ[μ.trim hm] s.indicator fun _ ↦ c := by
    rintro s hs - _ rfl
    have hsm := hS s hs
    obtain ⟨R, hR, A, hA, rfl⟩ := hs
    obtain ⟨f, hf, hfe⟩ := exists_mem_ae_eq_rectangle P T hR hA.1 hA.2
    refine ⟨uncurryField f, Submodule.mem_map_of_mem hf, ?_⟩
    rw [uncurryField_apply]
    exact StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable hm
      (isPredictableField_iff.1 (isPredictableField hf)).stronglyMeasurable
      ((measurable_const : Measurable[m] fun _ ↦ (1 : ℝ)).indicator hsm).stronglyMeasurable hfe
  have hgL : MemLp (fun z : (ℝ≥0 × Ω) × E ↦ g z.1.1 z.2 z.1.2) 2 (μ.trim hm) := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
      eLpNorm_trim hm (isPredictableField_iff.1 hg).stronglyMeasurable]
    exact ((memLp_two_iff_lintegral_fieldEnergy_ne_top
      hg.measurable.aemeasurable).2 hfin).eLpNorm_lt_top
  obtain ⟨v, hv, hvu⟩ := ℱ.isCountablySpanning_elementarySets.prod
    ν.isCountablySpanning_measurableSet_measure_lt_top
  have hvfin (n : ℕ) : μ.trim hm (v n) < ∞ := by
    rw [trim_measurableSet_eq hm (hS _ (hv n))]
    obtain ⟨R, -, A, hA, h⟩ := hv n
    rw [← h, Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) hA.2
  obtain ⟨_, ⟨f, hf, rfl⟩, hfg⟩ := hgL.exists_mem_eLpNorm_sub_lt_of_isPiSystem
    (ℱ.isPiSystem_image2_prod_elementarySets ν) hgen ⟨v, hv, hvfin, hvu⟩ ENNReal.ofNat_ne_top
    (by simp) hV (lt_min hε one_pos)
  have hfg' := (isPredictableField hf).sub hg
  have hsub : (uncurryField f - fun z ↦ g z.1.1 z.2 z.1.2) =
      fun z ↦ (f - g) z.1.1 z.2 z.1.2 := by
    ext z
    simp only [uncurryField_apply, Pi.sub_apply]
  rw [hsub, eLpNorm_trim hm (isPredictableField_iff.1 hfg').stronglyMeasurable] at hfg
  refine ⟨f, hf, ?_⟩
  rw [← eLpNorm_two_sq_eq_lintegral_fieldEnergy hfg'.measurable.aemeasurable]
  exact (ENNReal.pow_lt_pow_left two_ne_zero hfg).trans_le
    ((pow_le_of_le_one zero_le (min_le_right _ _) two_ne_zero).trans (min_le_left _ _))

/-- A predictable field whose mean energy is finite up to every horizon has a sequence of elementary
approximants that converges to it in mean energy up to every horizon. -/
theorem exists_seq_forall_tendsto_lintegral_fieldEnergy_sub [IsFiniteMeasure P] [SigmaFinite ν]
    (hg : IsPredictableField ℱ g) (hfin : ∀ T, ∫⁻ ω, ν.fieldEnergy g T ω ∂P ≠ ∞) :
    ∃ K : ℕ → ℝ≥0 → E → Ω → ℝ, (∀ n, K n ∈ ℱ.elementaryField ν) ∧
      ∀ T, Tendsto (fun n ↦ ∫⁻ ω, ν.fieldEnergy (K n - g) T ω ∂P) atTop (𝓝 0) := by
  have hr (n : ℕ) : 0 < ((n : ℝ≥0∞))⁻¹ := by simp
  choose K hK hKg using fun n : ℕ ↦ exists_mem_lintegral_fieldEnergy_sub_lt hg (hfin n) (hr n)
  refine ⟨K, hK, fun T ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ENNReal.tendsto_inv_nat_nhds_zero (.of_forall fun _ ↦ zero_le) ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop T] with n hn
  exact (lintegral_mono fun ω ↦ ν.monotone_fieldEnergy _ ω hn).trans (hKg n).le

end elementaryField

end Filtration

end MeasureTheory
