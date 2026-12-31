/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Process.AccumulatedEnergy
public import TauCeti.Probability.Process.Predictable.Basic
public import TauCeti.Probability.Process.TimeMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Lebesgue.Norm
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Process.TimeIntegral

/-!
# Predictable random fields and their energy

A random field `g : ℝ≥0 → E → Ω → ℝ` on time and a space `E` is predictable for a filtration `ℱ`
when it is measurable for the product of the predictable σ-algebra on `ℝ≥0 × Ω` with the σ-algebra
of `E`. These are the integrands of stochastic integrals against a space-time noise. Their size on
`(0, T] × E` is measured by the energy `∫_(0,T] ∫_E g(s, y)² ν(dy) ds`, which depends on the sample
point and has values in `[0, ∞]`.

For a predictable field and an s-finite measure `ν`, the energy is a predictable process in the
horizon `T`, so the field may be switched off as soon as its energy exceeds a level `c`, without
looking into the future. The field so obtained has energy at most `c`, and up to `T` it is the
original field on the event where the energy up to `T` is at most `c`.
For processes without a space variable, `TauCeti.Probability.Process.AccumulatedEnergy` has the
corresponding energy, and a cutoff once it is infinite. The two are related by the process of the
`L²(ν)` norms of the sections `g(s, ·)`: its accumulated energy is the energy of `g` wherever the
latter is finite.

An integrand with values in a general space `G` is called predictable if it is strongly measurable
for the product of the predictable σ-algebra with the σ-algebra of `E`. For real fields this is the
same as measurability.

## Main definitions

* `TauCeti.IsPredictableField ℱ g`: the field `g` is predictable.
* `MeasureTheory.Measure.fieldEnergy ν g T ω`: the energy of `g` on `(0, T] × E`.
* `MeasureTheory.Measure.fieldSectionNorm ν g`: the process `s ↦ ‖g(s, ·)‖` of `L²(ν)` norms.
* `MeasureTheory.Measure.fieldEnergyCutoff ν c g`: the field `g`, switched off when its energy
  exceeds `c`.
* `TauCeti.TendstoInFieldEnergy P ν T f l g`: the fields `f i` converge to `g` in energy, in
  probability.

## Main results

* `TauCeti.IsPredictableField.of_measurable`: deterministic measurable fields are predictable, and
  so are random variables known at the time zero, as fields constant in time and space
  (`TauCeti.IsPredictableField.of_measurable_zero`).
* `TauCeti.IsPredictableField.measurable_apply`: a predictable field at the time `s` is known at the
  time `s`.
* `TauCeti.IsPredictableField.measurable_fieldEnergy`: the energy up to `T` is known at time `T`.
* `MeasureTheory.Filtration.predictable_prod_eq_generateFrom`: for a σ-finite measure on `E`, the
  products of elementary predictable sets and sets of finite measure generate the σ-algebra of the
  predictable fields.
* `MeasureTheory.Filtration.ext_predictable_prod`: a measure on this σ-algebra which is finite on
  these products is determined by its values there.
* `MeasureTheory.Filtration.measurable_prodMk_predictable_prod`: the coordinates
  `(ω, (s, z)) ↦ ((s, ω), z)` are measurable for the σ-algebra of the predictable fields.
* `MeasureTheory.Filtration.integrable_prod_of_stronglyMeasurable_predictable`: a predictable
  integrand whose extended norm has a finite mean integral against a measure on time and space is
  integrable on the product with the sample space.
* `TauCeti.lintegral_fieldEnergy`: the mean energy is a squared `L²` norm.
* `TauCeti.IsPredictableField.measurable_integral`: the integral over `(0, T] × E` is known at the
  time `T`.
* `TauCeti.IsPredictableField.exists_ae_eq_const_of_indep`: a random factor independent of the past
  of `T` turns a nonzero deterministic field on `(0, T] × E` into a predictable one only if it is
  almost surely constant.
* `MeasureTheory.Measure.continuous_fieldEnergy`: an energy that is finite at every horizon is
  continuous in the horizon.
* `MeasureTheory.Measure.accumulatedEnergy_fieldSectionNorm`: at a horizon at which the energy of
  the field is finite, it is the accumulated energy of the norms of the sections.
* `TauCeti.IsPredictableField.isStronglyPredictable_fieldSectionNorm`: the norms of the sections of
  a predictable field form a predictable process.
* `TauCeti.IsPredictableField.fieldEnergyCutoff`: the cutoff field is predictable.
* `MeasureTheory.Measure.fieldEnergy_fieldEnergyCutoff_le`: its energy is at most `c`.
* `TauCeti.tendstoInFieldEnergy_of_tendsto_lintegral` and
  `TauCeti.tendstoInFieldEnergy_of_ae_tendsto`: if the energies of the differences `f i - g` tend to
  zero in mean or almost surely, then `f i` converges to `g` in energy, in probability.
* `TauCeti.IsPredictableField.tendstoInFieldEnergy_fieldEnergyCutoff`: a predictable field of almost
  surely finite energy is the limit in energy of its cutoffs.

## References

* J. B. Walsh, *An introduction to stochastic partial differential equations*, École d'Été de
  Probabilités de Saint-Flour XIV, Lecture Notes in Mathematics 1180, Springer, 1986, Chapter 2,
  for predictable random fields as integrands.
* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer, 1991,
  §3.2.D, for the cutoff of an integrand by its energy.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

variable {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {g h : ℝ≥0 → E → Ω → ℝ} {ν : Measure E}

namespace TauCeti

/-- A random field `g : ℝ≥0 → E → Ω → ℝ` is **predictable** for `ℱ` if it is measurable for the
product of the predictable σ-algebra of `ℱ`, on `ℝ≥0 × Ω`, with the σ-algebra of `E`. -/
def IsPredictableField (ℱ : Filtration ℝ≥0 mΩ) (g : ℝ≥0 → E → Ω → ℝ) : Prop :=
  Measurable[ℱ.predictable.prod inferInstance] fun p : (ℝ≥0 × Ω) × E ↦ g p.1.1 p.2 p.1.2

/-- The defining property of a predictable field. -/
theorem isPredictableField_iff : IsPredictableField ℱ g ↔
    Measurable[ℱ.predictable.prod inferInstance] fun p : (ℝ≥0 × Ω) × E ↦ g p.1.1 p.2 p.1.2 :=
  Iff.rfl

/-- The products `R ×ˢ A` of elementary predictable sets and measurable sets of finite measure
generate the σ-algebra for which predictable fields are measurable, if the measure on `E` is
σ-finite. -/
theorem _root_.MeasureTheory.Filtration.predictable_prod_eq_generateFrom {ι : Type*} [LinearOrder ι]
    [OrderBot ι] [(atTop : Filter ι).IsCountablyGenerated] (ℱ : Filtration ι mΩ) (ν : Measure E)
    [SigmaFinite ν] : ℱ.predictable.prod ‹MeasurableSpace E› = MeasurableSpace.generateFrom
      (image2 (· ×ˢ ·) ℱ.elementarySets {A | MeasurableSet A ∧ ν A < ∞}) := by
  have h := generateFrom_prod_eq ℱ.isCountablySpanning_elementarySets
    ν.isCountablySpanning_measurableSet_measure_lt_top
  rwa [← ℱ.predictable_eq_generateFrom_elementarySets,
    ν.generateFrom_measurableSet_measure_lt_top] at h

/-- The map `(ω, (s, z)) ↦ ((s, ω), z)` is measurable for the product of the predictable σ-algebra
with the σ-algebra of `E`. -/
theorem _root_.MeasureTheory.Filtration.measurable_prodMk_predictable_prod {ι : Type*}
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [ClosedIicTopology ι] [MeasurableSpace ι]
    [OpensMeasurableSpace ι] (ℱ : Filtration ι mΩ) :
    Measurable[_, ℱ.predictable.prod ‹MeasurableSpace E›]
      fun q : Ω × (ι × E) ↦ ((q.2.1, q.1), q.2.2) :=
  Measurable.mono (by fun_prop) le_rfl (MeasurableSpace.prod_mono ℱ.predictable_le_prod le_rfl)

/-- Let `f` be an integrand that is strongly measurable for the product of the predictable σ-algebra
with the σ-algebra of `E`. If its extended norm has a finite mean integral against a measure `μ` on
`ι × E`, then `f` is integrable for the product of `P` with `μ`. So, if `μ` is s-finite, almost
surely `f` is integrable against `μ`, and if moreover `f` has values in a normed space, its integral
against `μ` is integrable in the sample point. If `μ` is not s-finite, the product is `0` by the
convention of Mathlib. -/
theorem _root_.MeasureTheory.Filtration.integrable_prod_of_stronglyMeasurable_predictable
    {ι G : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [ClosedIicTopology ι]
    [MeasurableSpace ι] [OpensMeasurableSpace ι] [TopologicalSpace G] [ContinuousENorm G]
    (ℱ : Filtration ι mΩ) {P : Measure Ω} {μ : Measure (ι × E)}
    {f : (ι × Ω) × E → G} (hf : StronglyMeasurable[ℱ.predictable.prod inferInstance] f)
    (hfin : ∫⁻ ω, ∫⁻ z, ‖f ((z.1, ω), z.2)‖ₑ ∂μ ∂P ≠ ∞) :
    Integrable (fun q : Ω × (ι × E) ↦ f ((q.2.1, q.1), q.2.2)) (P.prod μ) := by
  by_cases hμ : SFinite μ
  swap
  · simp [Measure.prod_eq_zero_of_not_sfinite hμ]
  have hm : StronglyMeasurable fun q : Ω × (ι × E) ↦ f ((q.2.1, q.1), q.2.2) :=
    hf.comp_measurable (ℱ.measurable_prodMk_predictable_prod (E := E))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def, lintegral_prod _ hm.eNorm.aemeasurable]
  exact hfin.lt_top

/-- The products `R ×ˢ A` of elementary predictable sets and measurable sets of finite measure form
a π-system. -/
theorem _root_.MeasureTheory.Filtration.isPiSystem_image2_prod_elementarySets {ι : Type*}
    [LinearOrder ι] [OrderBot ι] (ℱ : Filtration ι mΩ) (ν : Measure E) :
    IsPiSystem (image2 (· ×ˢ ·) ℱ.elementarySets {A | MeasurableSet A ∧ ν A < ∞}) :=
  ℱ.isPiSystem_elementarySets.prod
    fun _ hA _ hB _ ↦ ⟨hA.1.inter hB.1, (measure_mono inter_subset_left).trans_lt hA.2⟩

/-- **Uniqueness of measures on the σ-algebra of the predictable fields.** Let `ν` be a σ-finite
measure on `E`. Two measures on the σ-algebra for which predictable fields are measurable are equal
if they agree and are finite on the products `R ×ˢ A` of an elementary predictable set `R` and a
measurable set `A` with `ν A < ∞`. -/
theorem _root_.MeasureTheory.Filtration.ext_predictable_prod {ι : Type*} [LinearOrder ι]
    [OrderBot ι] [(atTop : Filter ι).IsCountablyGenerated] (ℱ : Filtration ι mΩ) (ν : Measure E)
    [SigmaFinite ν] {μ₁ μ₂ : @Measure ((ι × Ω) × E) (ℱ.predictable.prod inferInstance)}
    (hfin : ∀ R ∈ ℱ.elementarySets, ∀ A, MeasurableSet A → ν A < ∞ → μ₁ (R ×ˢ A) ≠ ∞)
    (h : ∀ R ∈ ℱ.elementarySets, ∀ A, MeasurableSet A → ν A < ∞ → μ₁ (R ×ˢ A) = μ₂ (R ×ˢ A)) :
    μ₁ = μ₂ := by
  obtain ⟨C, hC, hCu⟩ := ℱ.isCountablySpanning_elementarySets.prod
    ν.isCountablySpanning_measurableSet_measure_lt_top
  refine @Measure.ext_of_generateFrom_of_iUnion _ (ℱ.predictable.prod _) _ _ _ C
    (ℱ.predictable_prod_eq_generateFrom ν) (ℱ.isPiSystem_image2_prod_elementarySets ν) hCu hC
    (fun n ↦ ?_) ?_
  · obtain ⟨R, hR, A, hA, hRA⟩ := hC n
    exact hRA ▸ hfin R hR A hA.1 hA.2
  · rintro _ ⟨R, hR, A, hA, rfl⟩
    exact h R hR A hA.1 hA.2

namespace IsPredictableField

/-- A predictable process, constant in space, is a predictable field. -/
theorem of_isStronglyPredictable {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H) :
    IsPredictableField ℱ fun s (_ : E) ω ↦ H s ω := by
  rw [isPredictableField_iff]
  exact hH.stronglyMeasurable_uncurry.measurable.comp measurable_fst

/-- A deterministic field that is jointly measurable in time and space is predictable. -/
theorem of_measurable {f : ℝ≥0 → E → ℝ} (hf : Measurable fun z : ℝ≥0 × E ↦ f z.1 z.2) :
    IsPredictableField ℱ fun s y _ ↦ f s y := by
  rw [isPredictableField_iff]
  exact hf.comp ((ℱ.measurable_fst_predictable.comp measurable_fst).prodMk measurable_snd)

/-- A random variable known at the time zero, constant in time and space, is a predictable field. -/
theorem of_measurable_zero {F : Ω → ℝ} (hF : Measurable[ℱ 0] F) :
    IsPredictableField ℱ fun _ (_ : E) ω ↦ F ω :=
  of_isStronglyPredictable <| isStronglyPredictable_const_bot <| by
    simpa only [bot_eq_zero] using hF.stronglyMeasurable

/-- The zero field is predictable. -/
protected theorem zero : IsPredictableField ℱ (0 : ℝ≥0 → E → Ω → ℝ) := by
  simp only [isPredictableField_iff, Pi.zero_apply]
  exact measurable_const

/-- Sums of predictable fields are predictable. -/
protected theorem add (hg : IsPredictableField ℱ g) (hh : IsPredictableField ℱ h) :
    IsPredictableField ℱ (g + h) := by
  simp only [isPredictableField_iff, Pi.add_apply] at *
  exact hg.add hh

/-- The negative of a predictable field is predictable. -/
protected theorem neg (hg : IsPredictableField ℱ g) : IsPredictableField ℱ (-g) := by
  simp only [isPredictableField_iff, Pi.neg_apply] at *
  exact hg.neg

/-- Differences of predictable fields are predictable. -/
protected theorem sub (hg : IsPredictableField ℱ g) (hh : IsPredictableField ℱ h) :
    IsPredictableField ℱ (g - h) := by
  simp only [isPredictableField_iff, Pi.sub_apply] at *
  exact hg.sub hh

/-- Constant multiples of predictable fields are predictable. -/
protected theorem const_smul (hg : IsPredictableField ℱ g) (c : ℝ) :
    IsPredictableField ℱ (c • g) := by
  simp only [isPredictableField_iff, Pi.smul_apply] at *
  exact hg.const_smul c

/-- Products of predictable fields are predictable. -/
protected theorem mul (hg : IsPredictableField ℱ g) (hh : IsPredictableField ℱ h) :
    IsPredictableField ℱ fun s y ω ↦ g s y ω * h s y ω := by
  rw [isPredictableField_iff] at *
  exact hg.mul hh

/-- A predictable field is jointly measurable. -/
theorem measurable (hg : IsPredictableField ℱ g) :
    Measurable fun p : (ℝ≥0 × Ω) × E ↦ g p.1.1 p.2 p.1.2 :=
  (isPredictableField_iff.1 hg).mono
    (MeasurableSpace.prod_mono ℱ.predictable_le_prod le_rfl) le_rfl

/-- The sections of a predictable field at a sample point are measurable in time and space. -/
theorem measurable_section (hg : IsPredictableField ℱ g) (ω : Ω) :
    Measurable fun z : ℝ≥0 × E ↦ g z.1 z.2 ω :=
  hg.measurable.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

/-- A predictable field at the time `s` is known at the time `s`, jointly with its dependence on the
point of `E`. -/
theorem measurable_apply (hg : IsPredictableField ℱ g) (s : ℝ≥0) :
    Measurable[(ℱ s).prod inferInstance] fun p : Ω × E ↦ g s p.2 p.1 :=
  (isPredictableField_iff.1 hg).comp
    (((ℱ.measurable_prodMk_predictable s).comp measurable_fst).prodMk measurable_snd)

/-- The value of a predictable field at the time `s` and a point of `E` is known at the time
`s`. -/
theorem measurable_apply_apply (hg : IsPredictableField ℱ g) (s : ℝ≥0) (y : E) :
    Measurable[ℱ s] (g s y) :=
  (hg.measurable_apply s).comp (measurable_id.prodMk measurable_const)

/-- Enlarging the filtration preserves predictability of a field. -/
theorem mono_filtration {𝒢 : Filtration ℝ≥0 mΩ} (hg : IsPredictableField ℱ g) (h : ℱ ≤ 𝒢) :
    IsPredictableField 𝒢 g :=
  isPredictableField_iff.2 <| (isPredictableField_iff.1 hg).mono
    (MeasurableSpace.prod_mono (Filtration.predictable_mono h) le_rfl) le_rfl

end IsPredictableField

end TauCeti

/-! ### The energy of a random field -/

namespace MeasureTheory.Measure

open TauCeti

/-- The **energy** `∫_(0,T] ∫_E g(s, y)² ν(dy) ds` of a random field on `(0, T] × E` at the sample
point `ω`, as a lower integral. If the section of `g` at `ω` is measurable in time and space, the
energy is infinite exactly when this section is not square integrable on `(0, T] × E`. -/
noncomputable def fieldEnergy (ν : Measure E) (g : ℝ≥0 → E → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ z, ‖g z.1 z.2 ω‖ₑ ^ 2 ∂(Probability.timeMeasure T).prod ν

/-- The defining formula of the energy. -/
theorem fieldEnergy_def (ν : Measure E) (g : ℝ≥0 → E → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    ν.fieldEnergy g T ω = ∫⁻ z, ‖g z.1 z.2 ω‖ₑ ^ 2 ∂(Probability.timeMeasure T).prod ν :=
  (rfl)

/-- For a measure on `E` that is not s-finite, the product measure and hence all energies are
`0`. -/
theorem fieldEnergy_of_not_sfinite (hν : ¬ SFinite ν) (g : ℝ≥0 → E → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    ν.fieldEnergy g T ω = 0 := by
  rw [fieldEnergy_def, Measure.prod_eq_zero_of_not_sfinite hν, lintegral_zero_measure]

/-- Fields that agree almost everywhere in time and space at a sample point have the same energy
there. -/
theorem fieldEnergy_congr {T : ℝ≥0} {ω : Ω}
    (hgh : ∀ᵐ z ∂(Probability.timeMeasure T).prod ν, g z.1 z.2 ω = h z.1 z.2 ω) :
    ν.fieldEnergy g T ω = ν.fieldEnergy h T ω := by
  rw [fieldEnergy_def, fieldEnergy_def]
  exact lintegral_congr_ae (hgh.mono fun z hz ↦ by simp only [hz])

/-- The field `g`, switched off at the times `s` at which its energy up to `s` exceeds `c`. -/
noncomputable def fieldEnergyCutoff (ν : Measure E) (c : ℝ≥0∞) (g : ℝ≥0 → E → Ω → ℝ) :
    ℝ≥0 → E → Ω → ℝ :=
  fun s y ω ↦ {r | ν.fieldEnergy g r ω ≤ c}.indicator (fun r ↦ g r y ω) s

/-- The energy grows with the horizon. -/
theorem monotone_fieldEnergy (ν : Measure E) [SFinite ν] (g : ℝ≥0 → E → Ω → ℝ) (ω : Ω) :
    Monotone fun T ↦ ν.fieldEnergy g T ω := fun _ _ h ↦ by
  simp only [fieldEnergy_def]
  exact lintegral_mono' (Measure.prod_mono (Probability.timeMeasure_mono h) le_rfl) le_rfl

/-- The zero field has no energy. -/
@[simp]
theorem fieldEnergy_zero (ν : Measure E) (T : ℝ≥0) (ω : Ω) : ν.fieldEnergy 0 T ω = 0 := by
  simp [fieldEnergy_def]

/-- The energy of a difference is at most twice the sum of the energies. -/
theorem fieldEnergy_sub_le_two_mul {T : ℝ≥0} {ω : Ω}
    (hg : AEMeasurable (fun z : ℝ≥0 × E ↦ g z.1 z.2 ω) ((Probability.timeMeasure T).prod ν)) :
    ν.fieldEnergy (g - h) T ω ≤ 2 * (ν.fieldEnergy g T ω + ν.fieldEnergy h T ω) := by
  simp only [fieldEnergy_def]
  simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero] using lintegral_enorm_sub_sq_le_two_mul
    (μ := (Probability.timeMeasure T).prod ν) (f := fun z ↦ g z.1 z.2 ω)
    (g := fun z ↦ h z.1 z.2 ω) (h := 0)
    (by simpa only [Pi.zero_apply, sub_zero] using hg.eNorm.pow_const 2)

/-- There is no energy up to the time zero. -/
@[simp]
theorem fieldEnergy_zero_horizon (ν : Measure E) (g : ℝ≥0 → E → Ω → ℝ) (ω : Ω) :
    ν.fieldEnergy g 0 ω = 0 := by
  simp [fieldEnergy_def]

/-- A constant factor `c` multiplies the energy by `c²`. -/
theorem fieldEnergy_const_smul (ν : Measure E) (g : ℝ≥0 → E → Ω → ℝ) (c : ℝ) (T : ℝ≥0) (ω : Ω) :
    ν.fieldEnergy (c • g) T ω = ‖c‖ₑ ^ 2 * ν.fieldEnergy g T ω := by
  simp only [fieldEnergy_def, Pi.smul_apply, eNorm_smul, mul_pow]
  exact lintegral_const_mul' _ _ (by finiteness)

/-- A field and its negative have the same energy. -/
@[simp]
theorem fieldEnergy_neg (ν : Measure E) (g : ℝ≥0 → E → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    ν.fieldEnergy (-g) T ω = ν.fieldEnergy g T ω := by
  simp [fieldEnergy_def]

/-- The square root of the energy is subadditive: if the energies of `g` and `h` are at most `a²`
and `b²`, then the energy of `g + h` is at most `(a + b)²`. Only `g` needs to be
almost everywhere measurable. -/
theorem fieldEnergy_add_le_sq {T : ℝ≥0} {ω : Ω}
    (hg : AEMeasurable (fun z : ℝ≥0 × E ↦ g z.1 z.2 ω) ((Probability.timeMeasure T).prod ν))
    {a b : ℝ≥0∞} (hga : ν.fieldEnergy g T ω ≤ a ^ 2) (hhb : ν.fieldEnergy h T ω ≤ b ^ 2) :
    ν.fieldEnergy (g + h) T ω ≤ (a + b) ^ 2 := by
  rw [fieldEnergy_def] at hga hhb ⊢
  rw [add_comm a]
  refine (lintegral_mono fun z ↦ ?_).trans
    (lintegral_add_sq_le_of_le hg.eNorm hhb hga)
  gcongr
  rw [add_comm]
  exact eNorm_add_le _ _

/-- The defining formula of the cutoff field. -/
theorem fieldEnergyCutoff_def (ν : Measure E) (c : ℝ≥0∞) (g : ℝ≥0 → E → Ω → ℝ) :
    ν.fieldEnergyCutoff c g =
      fun s y ω ↦ {r | ν.fieldEnergy g r ω ≤ c}.indicator (fun r ↦ g r y ω) s :=
  (rfl)

open Classical in
/-- The cutoff field at a point, by cases on whether the energy exceeds `c`. -/
theorem fieldEnergyCutoff_apply (ν : Measure E) (c : ℝ≥0∞) (g : ℝ≥0 → E → Ω → ℝ) (s : ℝ≥0) (y : E)
    (ω : Ω) : ν.fieldEnergyCutoff c g s y ω = if ν.fieldEnergy g s ω ≤ c then g s y ω else 0 := by
  simp only [fieldEnergyCutoff_def, indicator_apply, mem_ofPred_eq]

/-- At a time at which the energy is at most `c`, the cutoff field is the original one. -/
@[simp]
theorem fieldEnergyCutoff_of_fieldEnergy_le {c : ℝ≥0∞} {s : ℝ≥0} {ω : Ω}
    (h : ν.fieldEnergy g s ω ≤ c) (y : E) : ν.fieldEnergyCutoff c g s y ω = g s y ω := by
  simp [fieldEnergyCutoff_apply, h]

/-- At a time at which the energy exceeds `c`, the cutoff field vanishes. -/
@[simp]
theorem fieldEnergyCutoff_of_lt_fieldEnergy {c : ℝ≥0∞} {s : ℝ≥0} {ω : Ω}
    (h : c < ν.fieldEnergy g s ω) (y : E) : ν.fieldEnergyCutoff c g s y ω = 0 := by
  simp [fieldEnergyCutoff_apply, h.not_ge]

/-- Up to a horizon at which its energy is at most `c`, the cutoff field is the original one. -/
theorem fieldEnergyCutoff_of_le [SFinite ν] {c : ℝ≥0∞} {s T : ℝ≥0} (hs : s ≤ T) {ω : Ω}
    (h : ν.fieldEnergy g T ω ≤ c) (y : E) : ν.fieldEnergyCutoff c g s y ω = g s y ω :=
  fieldEnergyCutoff_of_fieldEnergy_le ((ν.monotone_fieldEnergy g ω hs).trans h) y

variable [SFinite ν]

/-- The energy as an iterated integral. -/
theorem fieldEnergy_eq_setLIntegral {T : ℝ≥0} {ω : Ω}
    (hg : AEMeasurable (fun z : ℝ≥0 × E ↦ g z.1 z.2 ω) ((Probability.timeMeasure T).prod ν)) :
    ν.fieldEnergy g T ω = ∫⁻ s in Ioc 0 T, ∫⁻ y, ‖g s y ω‖ₑ ^ 2 ∂ν ∂nnvolume := by
  rw [fieldEnergy_def, lintegral_prod _ (hg.eNorm.pow_const 2),
    Probability.timeMeasure_eq_nnvolume_restrict]

/-- The energy up to `v` is the energy up to `u ≤ v` plus the energy over the times in `(u, v]`. -/
theorem fieldEnergy_add_setLIntegral_prod (g : ℝ≥0 → E → Ω → ℝ) {u v : ℝ≥0} (huv : u ≤ v) (ω : Ω) :
    ν.fieldEnergy g u ω + ∫⁻ z in Ioc u v ×ˢ univ, ‖g z.1 z.2 ω‖ₑ ^ 2 ∂nnvolume.prod ν =
      ν.fieldEnergy g v ω := by
  have h (T : ℝ≥0) : (Probability.timeMeasure T).prod ν =
      (nnvolume.prod ν).restrict (Ioc 0 T ×ˢ univ) := by
    rw [Probability.timeMeasure_eq_nnvolume_restrict, Measure.restrict_prod_eq_prod_univ]
  rw [fieldEnergy_def, fieldEnergy_def, h, h, ← lintegral_union (measurableSet_Ioc.prod .univ)
    ((Ioc_disjoint_Ioc_of_le le_rfl).set_prod_left _ _), ← union_prod,
    Ioc_union_Ioc_eq_Ioc zero_le huv]

/-- The energy does not grow beyond a time after which the field vanishes. -/
theorem fieldEnergy_eq_of_forall_eq_zero {S T : ℝ≥0} (hST : S ≤ T) {ω : Ω}
    (hg : ∀ s y, S < s → g s y ω = 0) : ν.fieldEnergy g T ω = ν.fieldEnergy g S ω := by
  rw [← fieldEnergy_add_setLIntegral_prod g hST, setLIntegral_eq_zero (measurableSet_Ioc.prod .univ)
    fun z hz ↦ by simp [hg _ _ hz.1.1], add_zero]

/-- If the sections of a field at fixed times have squared `L²(ν)` norm at most `K`, its energy
grows at most at the rate `K`. -/
theorem fieldEnergy_le_add_mul {u v : ℝ≥0} (huv : u ≤ v) {ω : Ω}
    (hg : AEMeasurable (fun z : ℝ≥0 × E ↦ g z.1 z.2 ω) ((Probability.timeMeasure v).prod ν))
    {K : ℝ≥0∞} (hK : ∀ s, ∫⁻ y, ‖g s y ω‖ₑ ^ 2 ∂ν ≤ K) :
    ν.fieldEnergy g v ω ≤ ν.fieldEnergy g u ω + K * (v - u : ℝ≥0) := by
  rw [Probability.timeMeasure_eq_nnvolume_restrict] at hg
  have hg' := hg.mono_measure (Measure.prod_mono
    (Measure.restrict_mono_set nnvolume (Ioc_subset_Ioc_left (zero_le (a := u)))) (le_refl ν))
  rw [← fieldEnergy_add_setLIntegral_prod g huv, ← Measure.restrict_prod_eq_prod_univ,
    lintegral_prod _ (hg'.eNorm.pow_const 2)]
  gcongr
  exact (lintegral_mono hK).trans_eq (by simp)

/-- The energy of the cutoff field is at most the level, at every horizon. -/
theorem fieldEnergy_fieldEnergyCutoff_le {T : ℝ≥0} {ω : Ω}
    (hg : AEMeasurable (fun z : ℝ≥0 × E ↦ g z.1 z.2 ω) ((Probability.timeMeasure T).prod ν))
    (c : ℝ≥0∞) :
    ν.fieldEnergy (ν.fieldEnergyCutoff c g) T ω ≤ c := by
  let L : Set ℝ≥0 := {s | ν.fieldEnergy g s ω ≤ c}
  have hL : IsLowerSet L := fun s t hts hs ↦ (ν.monotone_fieldEnergy g ω hts).trans hs
  have hcut : AEMeasurable (fun z : ℝ≥0 × E ↦ ν.fieldEnergyCutoff c g z.1 z.2 ω)
      ((Probability.timeMeasure T).prod ν) := by
    convert hg.indicator (hL.ordConnected.measurableSet.preimage measurable_fst) using 1
    ext z
    simp [fieldEnergyCutoff_apply, indicator, L]
  calc ν.fieldEnergy (ν.fieldEnergyCutoff c g) T ω
      = ∫⁻ s in Ioc 0 T, L.indicator (fun s ↦ ∫⁻ y, ‖g s y ω‖ₑ ^ 2 ∂ν) s ∂nnvolume := by
        rw [fieldEnergy_eq_setLIntegral hcut]
        refine lintegral_congr fun s ↦ ?_
        by_cases hs : ν.fieldEnergy g s ω ≤ c <;> simp [fieldEnergyCutoff_apply, L, hs]
    _ = ∫⁻ s in L ∩ Iic T ∩ Ioi 0, ∫⁻ y, ‖g s y ω‖ₑ ^ 2 ∂ν ∂nnvolume := by
        rw [setLIntegral_indicator hL.ordConnected.measurableSet, inter_assoc, Iic_inter_Ioi]
    _ ≤ c := by
        rw [(hL.inter (IsLowerSet.Iic T)).setLIntegral_inter_Ioi_eq_iSup]
        exact iSup₂_le fun t ht ↦ (fieldEnergy_eq_setLIntegral (hg.mono_measure
          (Measure.prod_mono (Probability.timeMeasure_mono ht.2) le_rfl))).symm.trans_le ht.1

omit [SFinite ν] in
/-- An energy that is finite at every horizon is a continuous function of the horizon. No
measurability is needed. -/
theorem continuous_fieldEnergy {ω : Ω} (hfin : ∀ T, ν.fieldEnergy g T ω ≠ ∞) :
    Continuous fun T ↦ ν.fieldEnergy g T ω := by
  by_cases hν : SFinite ν
  swap
  · simp only [fieldEnergy_of_not_sfinite hν, continuous_const]
  -- replace the squared field by a measurable function with the same integrals over all sets
  obtain ⟨f, hf, -, hfg⟩ := exists_measurable_le_forall_setLIntegral_eq (nnvolume.prod ν)
    fun z ↦ ‖g z.1 z.2 ω‖ₑ ^ 2
  have h (T : ℝ≥0) : ν.fieldEnergy g T ω = ∫⁻ s in Ioc 0 T, ∫⁻ y, f (s, y) ∂ν ∂nnvolume := by
    rw [← fieldEnergy_add_setLIntegral_prod g (zero_le (a := T)), fieldEnergy_zero_horizon,
      zero_add, hfg, ← Measure.restrict_prod_eq_prod_univ, lintegral_prod _ hf.aemeasurable]
  simp only [h] at hfin ⊢
  simpa [lt_top_iff_ne_top, hfin] using
    nnvolume.continuous_setLIntegral_indicator_cumulative_lt_top (fun s ↦ ∫⁻ y, f (s, y) ∂ν) 0

/-! ### The norms of the sections -/

/-- The process `s ↦ ‖g(s, ·)‖` of the `L²(ν)` norms of the sections of a random field at fixed
times. It is `0` at the times at which the section is not square integrable. -/
noncomputable def fieldSectionNorm (ν : Measure E) (g : ℝ≥0 → E → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  lpNorm (fun y ↦ g s y ω) 2 ν

/-- The defining formula of the norm of a section. -/
theorem fieldSectionNorm_def (ν : Measure E) (g : ℝ≥0 → E → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    ν.fieldSectionNorm g s ω = lpNorm (fun y ↦ g s y ω) 2 ν :=
  (rfl)

/-- The norm of a section is nonnegative. -/
@[simp]
theorem fieldSectionNorm_nonneg (ν : Measure E) (g : ℝ≥0 → E → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    0 ≤ ν.fieldSectionNorm g s ω :=
  lpNorm_nonneg

/-- The sections of the zero field have norm zero. -/
@[simp]
theorem fieldSectionNorm_zero (ν : Measure E) :
    ν.fieldSectionNorm (0 : ℝ≥0 → E → Ω → ℝ) = 0 := by
  ext s ω
  simp [fieldSectionNorm_def]

omit [SFinite ν] in
/-- Sections that agree almost everywhere have the same norm. -/
theorem fieldSectionNorm_congr {s : ℝ≥0} {ω : Ω} (hgh : ∀ᵐ y ∂ν, g s y ω = h s y ω) :
    ν.fieldSectionNorm g s ω = ν.fieldSectionNorm h s ω :=
  lpNorm_congr_ae hgh

/-- The sections of a field and of its negative have the same norms. -/
@[simp]
theorem fieldSectionNorm_neg (ν : Measure E) (g : ℝ≥0 → E → Ω → ℝ) :
    ν.fieldSectionNorm (-g) = ν.fieldSectionNorm g := by
  ext s ω
  simp [fieldSectionNorm_def]

/-- A constant factor `c` multiplies the norms of the sections by `|c|`. -/
theorem fieldSectionNorm_const_smul (ν : Measure E) (g : ℝ≥0 → E → Ω → ℝ) (c : ℝ) (s : ℝ≥0)
    (ω : Ω) : ν.fieldSectionNorm (c • g) s ω = ‖c‖ * ν.fieldSectionNorm g s ω := by
  rw [fieldSectionNorm_def, fieldSectionNorm_def, ← coe_nnNorm]
  exact lpNorm_const_smul c (fun y ↦ g s y ω) ν

omit [SFinite ν] in
/-- The norm of a section that is not square integrable is zero.

Not a `simp` lemma: to discharge its hypothesis, `simp` tries `MeasureTheory.MemLp.of_discrete`,
whose `DiscreteMeasurableSpace` search times out in large environments. -/
theorem fieldSectionNorm_of_not_memLp {s : ℝ≥0} {ω : Ω} (hg : ¬ MemLp (fun y ↦ g s y ω) 2 ν) :
    ν.fieldSectionNorm g s ω = 0 :=
  lpNorm_of_not_memLp hg

omit [SFinite ν] in
/-- The squared norm of a square integrable section is the integral of its square. -/
theorem eNorm_fieldSectionNorm_sq {s : ℝ≥0} {ω : Ω} (hg : MemLp (fun y ↦ g s y ω) 2 ν) :
    ‖ν.fieldSectionNorm g s ω‖ₑ ^ 2 = ∫⁻ y, ‖g s y ω‖ₑ ^ 2 ∂ν := by
  rw [fieldSectionNorm_def, Real.eNorm_of_nonneg lpNorm_nonneg, ofReal_lpNorm hg,
    eLpNorm_two_sq_eq_lintegral hg.aestronglyMeasurable]

omit [SFinite ν] in
/-- The squared norm of a section is at most the integral of its square, which may be infinite. No
measurability is needed. -/
theorem eNorm_fieldSectionNorm_sq_le (ν : Measure E) (g : ℝ≥0 → E → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    ‖ν.fieldSectionNorm g s ω‖ₑ ^ 2 ≤ ∫⁻ y, ‖g s y ω‖ₑ ^ 2 ∂ν := by
  by_cases hg : MemLp (fun y ↦ g s y ω) 2 ν
  · exact (eNorm_fieldSectionNorm_sq hg).le
  · simp [fieldSectionNorm_of_not_memLp hg]

/-- The accumulated energy of the norms of the sections is at most the energy of the field. -/
theorem accumulatedEnergy_fieldSectionNorm_le {T : ℝ≥0} {ω : Ω}
    (hg : AEMeasurable (fun z : ℝ≥0 × E ↦ g z.1 z.2 ω) ((Probability.timeMeasure T).prod ν)) :
    nnvolume.accumulatedEnergy (ν.fieldSectionNorm g) T ω ≤ ν.fieldEnergy g T ω := by
  rw [accumulatedEnergy_eq_setLIntegral_Ioc, fieldEnergy_eq_setLIntegral hg]
  exact lintegral_mono fun s ↦ eNorm_fieldSectionNorm_sq_le ν g s ω

/-- At a horizon at which the energy of the field is finite, it is the accumulated energy of the
norms of the sections. -/
theorem accumulatedEnergy_fieldSectionNorm {T : ℝ≥0} {ω : Ω}
    (hg : AEMeasurable (fun z : ℝ≥0 × E ↦ g z.1 z.2 ω) ((Probability.timeMeasure T).prod ν))
    (hfin : ν.fieldEnergy g T ω ≠ ∞) :
    nnvolume.accumulatedEnergy (ν.fieldSectionNorm g) T ω = ν.fieldEnergy g T ω := by
  rw [fieldEnergy_eq_setLIntegral hg] at hfin
  rw [accumulatedEnergy_eq_setLIntegral_Ioc, fieldEnergy_eq_setLIntegral hg]
  rw [Probability.timeMeasure_eq_nnvolume_restrict] at hg
  refine lintegral_congr_ae ?_
  filter_upwards [hg.aestronglyMeasurable.prodMk_left,
    ae_lt_top' (hg.eNorm.pow_const 2).lintegral_prod_right' hfin] with s hs hs'
  exact eNorm_fieldSectionNorm_sq (hs.memLp_two_iff_lintegral_enorm_sq_lt_top.2 hs')

/-- At a horizon at which the energy of the field is finite, cutting the norms of the sections off
at infinite energy does not change their accumulated energy. -/
theorem accumulatedEnergy_finiteEnergyCutoff_fieldSectionNorm {T : ℝ≥0} {ω : Ω}
    (hg : AEMeasurable (fun z : ℝ≥0 × E ↦ g z.1 z.2 ω) ((Probability.timeMeasure T).prod ν))
    (hfin : ν.fieldEnergy g T ω ≠ ∞) :
    nnvolume.accumulatedEnergy (nnvolume.finiteEnergyCutoff (ν.fieldSectionNorm g)) T ω =
      ν.fieldEnergy g T ω := by
  have h := accumulatedEnergy_fieldSectionNorm hg hfin
  rw [accumulatedEnergy_finiteEnergyCutoff_of_lt_top _ (h ▸ hfin.lt_top), h]

end MeasureTheory.Measure

namespace TauCeti

variable [SFinite ν]

omit [SFinite ν] in
/-- If the energy is almost surely finite at each horizon, then almost surely it is finite at all
horizons. -/
theorem ae_forall_fieldEnergy_lt_top {P : Measure Ω}
    (hfin : ∀ T, ∀ᵐ ω ∂P, ν.fieldEnergy g T ω < ∞) :
    ∀ᵐ ω ∂P, ∀ T, ν.fieldEnergy g T ω < ∞ := by
  by_cases hν : SFinite ν
  swap
  · simp [Measure.fieldEnergy_of_not_sfinite hν]
  filter_upwards [ae_all_iff.2 fun n : ℕ ↦ hfin n] with ω hω T
  obtain ⟨n, hn⟩ := exists_nat_ge T
  exact (ν.monotone_fieldEnergy g ω hn).trans_lt (hω n)

omit [SFinite ν] in
/-- The energy of an almost everywhere jointly measurable field is an almost everywhere measurable
function of the sample point. -/
theorem aemeasurable_fieldEnergy {P : Measure Ω} [SFinite P] {T : ℝ≥0}
    (hg : AEMeasurable (fun z : (ℝ≥0 × Ω) × E ↦ g z.1.1 z.2 z.1.2)
      (((Probability.timeMeasure T).prod P).prod ν)) : AEMeasurable (ν.fieldEnergy g T) P := by
  by_cases hν : SFinite ν
  swap
  · exact aemeasurable_const.congr
      (.of_forall fun ω ↦ (Measure.fieldEnergy_of_not_sfinite hν g T ω).symm)
  -- exchange the sample point and the point of `E`
  have he := measurePreserving_prodRightComm (Probability.timeMeasure T) ν P
  have hm : AEMeasurable (fun z : (ℝ≥0 × E) × Ω ↦ ‖g z.1.1 z.1.2 z.2‖ₑ ^ 2)
      (((Probability.timeMeasure T).prod ν).prod P) :=
    (hg.comp_quasiMeasurePreserving he.quasiMeasurePreserving).eNorm.pow_const 2
  refine AEMeasurable.congr ?_ (.of_forall fun ω ↦ (Measure.fieldEnergy_def ν g T ω).symm)
  exact hm.lintegral_prod_left'

/-- The mean energy of an almost everywhere jointly measurable field is its squared `L²` norm in
time, sample point and space. -/
theorem lintegral_fieldEnergy {P : Measure Ω} [SFinite P] {T : ℝ≥0}
    (hg : AEMeasurable (fun z : (ℝ≥0 × Ω) × E ↦ g z.1.1 z.2 z.1.2)
      (((Probability.timeMeasure T).prod P).prod ν)) : ∫⁻ ω, ν.fieldEnergy g T ω ∂P =
      ∫⁻ z, ‖g z.1.1 z.2 z.1.2‖ₑ ^ 2 ∂((Probability.timeMeasure T).prod P).prod ν := by
  -- exchange the sample point and the point of `E`
  have he := measurePreserving_prodRightComm (Probability.timeMeasure T) ν P
  simp only [Measure.fieldEnergy_def]
  rw [← he.lintegral_comp' (hg.eNorm.pow_const 2)]
  exact (lintegral_prod_symm _
    ((hg.comp_quasiMeasurePreserving he.quasiMeasurePreserving).eNorm.pow_const 2)).symm

/-- The squared `L²` norm of an almost everywhere jointly measurable field in time, sample point and
space is its mean energy. -/
theorem eLpNorm_two_sq_eq_lintegral_fieldEnergy {P : Measure Ω} [SFinite P] {T : ℝ≥0}
    (hg : AEMeasurable (fun z : (ℝ≥0 × Ω) × E ↦ g z.1.1 z.2 z.1.2)
      (((Probability.timeMeasure T).prod P).prod ν)) :
    eLpNorm (fun z : (ℝ≥0 × Ω) × E ↦ g z.1.1 z.2 z.1.2) 2
      (((Probability.timeMeasure T).prod P).prod ν) ^ 2 = ∫⁻ ω, ν.fieldEnergy g T ω ∂P := by
  rw [eLpNorm_two_sq_eq_lintegral hg.aestronglyMeasurable, lintegral_fieldEnergy hg]

/-- An almost everywhere jointly measurable field is square integrable in time, sample point and
space exactly when its mean energy is finite. -/
theorem memLp_two_iff_lintegral_fieldEnergy_ne_top {P : Measure Ω} [SFinite P] {T : ℝ≥0}
    (hg : AEMeasurable (fun z : (ℝ≥0 × Ω) × E ↦ g z.1.1 z.2 z.1.2)
      (((Probability.timeMeasure T).prod P).prod ν)) :
    MemLp (fun z : (ℝ≥0 × Ω) × E ↦ g z.1.1 z.2 z.1.2) 2
      (((Probability.timeMeasure T).prod P).prod ν) ↔ ∫⁻ ω, ν.fieldEnergy g T ω ∂P ≠ ∞ := by
  rw [hg.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top, lintegral_fieldEnergy hg,
    lt_top_iff_ne_top]

/-- The energy of a predictable field is a predictable process in the horizon. -/
theorem IsPredictableField.measurable_uncurry_fieldEnergy (hg : IsPredictableField ℱ g) :
    Measurable[ℱ.predictable] fun p : ℝ≥0 × Ω ↦ ν.fieldEnergy g p.1 p.2 := by
  let F : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω ↦ ∫⁻ y, ‖g s y ω‖ₑ ^ 2 ∂ν
  have hF : IsStronglyPredictable ℱ F := by
    have hg' := isPredictableField_iff.1 hg
    -- integrate over `E` with the predictable σ-algebra on `ℝ≥0 × Ω`
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    rw [IsStronglyPredictable, Function.uncurry_def]
    exact ((hg'.eNorm.pow_const 2).lintegral_prod_right' (ν := ν)).stronglyMeasurable
  have h := (hF.isStronglyProgressive.isProgressive.isStronglyPredictable_setLIntegral_Iic
    nnvolume).stronglyMeasurable_uncurry.measurable
  convert h using 2 with p
  rw [Measure.fieldEnergy_eq_setLIntegral (hg.measurable_section _).aemeasurable]
  exact setLIntegral_congr ((Ioc_ae_eq_Icc (μ := nnvolume)).trans (by rw [← bot_eq_zero, Icc_bot]))

/-- The norms of the sections of a predictable field form a predictable process. -/
theorem IsPredictableField.isStronglyPredictable_fieldSectionNorm (hg : IsPredictableField ℱ g) :
    IsStronglyPredictable ℱ (ν.fieldSectionNorm g) := by
  have hg' := isPredictableField_iff.1 hg
  have h (p : ℝ≥0 × Ω) : ν.fieldSectionNorm g p.1 p.2 =
      (eLpNorm (fun y ↦ ‖g p.1 y p.2‖ₑ) 2 ν).toReal := by
    have hm : Measurable fun y ↦ g p.1 y p.2 := hg.measurable.comp measurable_prodMk_left
    rw [eLpNorm_eNorm _ hm.aestronglyMeasurable, toReal_eLpNorm, Measure.fieldSectionNorm_def]
  -- take norms over `E` with the predictable σ-algebra on `ℝ≥0 × Ω`
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  rw [IsStronglyPredictable, Function.uncurry_def]
  simp only [h]
  exact (hg'.eNorm.eLpNorm_prod_right (p := 2) (ν := ν)).ennreal_toReal.stronglyMeasurable

/-- The energy up to the time `T` is known at the time `T`. -/
theorem IsPredictableField.measurable_fieldEnergy (hg : IsPredictableField ℱ g) (T : ℝ≥0) :
    Measurable[ℱ T] (ν.fieldEnergy g T) :=
  hg.measurable_uncurry_fieldEnergy.comp (ℱ.measurable_prodMk_predictable T)

omit [SFinite ν] in
/-- The integral of a predictable field over `(0, T] × E` is known at the time `T`. -/
theorem IsPredictableField.measurable_integral (hg : IsPredictableField ℱ g)
    (T : ℝ≥0) : Measurable[ℱ T] fun ω ↦ ∫ z, g z.1 z.2 ω ∂(Probability.timeMeasure T).prod ν := by
  by_cases hν : SFinite ν
  swap
  · simp only [Measure.prod_eq_zero_of_not_sfinite hν, integral_zero_measure, measurable_const]
  have h := ℱ.stronglyMeasurable_setIntegral_kernel_of_progressive
    (κ := @Kernel.const _ _ (ℱ T) _ (nnvolume.prod ν))
    ((isPredictableField_iff.1 hg).stronglyMeasurable.mono
      (MeasurableSpace.prod_mono ℱ.predictable_le_progressive le_rfl))
    (measurableSet_Ioc.prod .univ) (prod_mono_left (Ioc_subset_Iic_self (a := 0) (b := T)))
  simpa only [Kernel.const_apply, ← Measure.prod_restrict, Measure.restrict_univ,
    ← Probability.timeMeasure_eq_nnvolume_restrict] using h.measurable

omit [SFinite ν] in
/-- If a predictable field on `(0, T] × E` is almost surely the product of a random variable `F`
independent of `ℱ T` and a deterministic function that does not vanish almost everywhere, then `F`
is almost surely constant. -/
theorem IsPredictableField.exists_ae_eq_const_of_indep {P : Measure Ω} {T : ℝ≥0}
    (hg : IsPredictableField ℱ g) {F : Ω → ℝ} (hF : Indep (.comap F inferInstance) (ℱ T) P)
    {f : ℝ≥0 × E → ℝ} (hf : ¬ f =ᵐ[(Probability.timeMeasure T).prod ν] 0)
    (h : ∀ᵐ ω ∂P, ∀ᵐ z ∂(Probability.timeMeasure T).prod ν, g z.1 z.2 ω = F ω * f z) :
    ∃ c, F =ᵐ[P] fun _ ↦ c := by
  by_cases hν : SFinite ν
  swap
  · refine absurd ?_ hf
    rw [Measure.prod_eq_zero_of_not_sfinite hν, EventuallyEq, ae_zero]
    exact eventually_bot
  by_cases hF₀ : F =ᵐ[P] 0
  · exact ⟨0, hF₀⟩
  -- `f` is a multiple of a section of `g`, so it may be taken measurable
  obtain ⟨ω₀, hω₀, hω₀'⟩ := ((not_eventually.1 hF₀).and_eventually h).exists
  rw [Pi.zero_apply] at hω₀
  set k : ℝ≥0 × E → ℝ := fun z ↦ g z.1 z.2 ω₀ / F ω₀
  have hk : Measurable k := (hg.measurable_section ω₀).div_const _
  have hfk : f =ᵐ[(Probability.timeMeasure T).prod ν] k := hω₀'.mono fun z hz ↦ by
    simp only [k, hz, mul_div_cancel_left₀ _ hω₀]
  set τ := (Probability.timeMeasure T).prod ν.toFinite
  have hτ : τ ≪ (Probability.timeMeasure T).prod ν :=
    Measure.AbsolutelyContinuous.rfl.prod (toFinite_absolutelyContinuous ν)
  have hτ' : (Probability.timeMeasure T).prod ν ≪ τ :=
    Measure.AbsolutelyContinuous.rfl.prod (absolutelyContinuous_toFinite ν)
  -- integrate the field against `k⁻¹`; the product `k k⁻¹` is the indicator of `k ≠ 0`
  have hc : ∫ z, k z * (k z)⁻¹ ∂τ ≠ 0 := fun hc ↦ hf <| by
    have h₀ (z : ℝ≥0 × E) : 0 ≤ k z * (k z)⁻¹ := by
      by_cases h : k z = 0 <;> simp [h]
    have hint : Integrable (fun z ↦ k z * (k z)⁻¹) τ :=
      .of_bound (hk.mul hk.inv).aestronglyMeasurable 1 (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (h₀ z)]
        exact mul_inv_le_one)
    refine hfk.trans (hτ'.ae_le ?_)
    filter_upwards [(integral_eq_zero_iff_of_nonneg h₀ hint).1 hc] with z hz
    simpa using hz
  set G : Ω → ℝ := fun ω ↦ (∫ z, g z.1 z.2 ω * (k z)⁻¹ ∂τ) / ∫ z, k z * (k z)⁻¹ ∂τ
  have hG : Measurable[ℱ T] G := ((hg.mul (.of_measurable (f := fun s y ↦ (k (s, y))⁻¹)
    hk.inv)).measurable_integral (ν := ν.toFinite) T).div_const _
  have hFG : F =ᵐ[P] G := by
    filter_upwards [h] with ω hω
    rw [eq_div_iff hc, ← integral_const_mul]
    refine integral_congr_ae (hτ.ae_le ?_)
    filter_upwards [hω, hfk] with z hz hzk
    rw [hz, hzk, mul_assoc]
  have hind : IndepFun F G P := indep_of_indep_of_le_right hF hG.comap_le
  exact (hind.congr .rfl hFG.symm).exists_ae_eq_const

/-- Switching a predictable field off when its energy exceeds a level leaves it predictable. -/
theorem IsPredictableField.fieldEnergyCutoff (hg : IsPredictableField ℱ g) (c : ℝ≥0∞) :
    IsPredictableField ℱ (ν.fieldEnergyCutoff c g) := by
  have hpred := hg.measurable_uncurry_fieldEnergy (ν := ν)
  rw [isPredictableField_iff] at hg ⊢
  convert hg.indicator (s := {p | ν.fieldEnergy g p.1.1 p.1.2 ≤ c})
    ((hpred.comp measurable_fst) measurableSet_Iic) using 1
  ext p
  simp [Measure.fieldEnergyCutoff_apply, indicator]

/-! ### Convergence in energy, in probability -/

section TendstoInFieldEnergy

variable {ν : Measure E} {ι : Type*} {P : Measure Ω} {T : ℝ≥0} {l : Filter ι}
  {f f' : ι → ℝ≥0 → E → Ω → ℝ}

/-- The fields `f i` **converge in energy, in probability** to `g` on `(0, T] × E`: for every
`ε > 0`, the probability that the energy of `f i - g` is at least `ε` tends to zero. -/
def TendstoInFieldEnergy (P : Measure Ω) (ν : Measure E) (T : ℝ≥0) (f : ι → ℝ≥0 → E → Ω → ℝ)
    (l : Filter ι) (g : ℝ≥0 → E → Ω → ℝ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun i ↦ P {ω | ε ≤ ν.fieldEnergy (f i - g) T ω}) l (𝓝 0)

/-- The defining property of convergence in energy, in probability. -/
theorem tendstoInFieldEnergy_iff : TendstoInFieldEnergy P ν T f l g ↔
    ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun i ↦ P {ω | ε ≤ ν.fieldEnergy (f i - g) T ω}) l (𝓝 0) :=
  Iff.rfl

/-- A constant family of fields converges in energy to its value. -/
theorem tendstoInFieldEnergy_const (g : ℝ≥0 → E → Ω → ℝ) :
    TendstoInFieldEnergy P ν T (fun _ ↦ g) l g := fun ε hε ↦ by
  simp [hε.ne', tendsto_const_nhds]

/-- Convergence of the mean energies of the differences to zero implies convergence in energy, in
probability. -/
theorem tendstoInFieldEnergy_of_tendsto_lintegral
    (hfg : ∀ᶠ i in l, AEMeasurable (ν.fieldEnergy (f i - g) T) P)
    (h : Tendsto (fun i ↦ ∫⁻ ω, ν.fieldEnergy (f i - g) T ω ∂P) l (𝓝 0)) :
    TendstoInFieldEnergy P ν T f l g := fun _ hε ↦
  tendsto_measure_ge_of_tendsto_lintegral hfg h hε

/-- If the mean energies of the differences tend to zero, the fields converge in `L²`, in time,
sample point and space. -/
theorem tendsto_eLpNorm_sub_of_tendsto_lintegral_fieldEnergy [SFinite P] [SFinite ν]
    (hfg : ∀ᶠ i in l, AEMeasurable (fun z : (ℝ≥0 × Ω) × E ↦ (f i - g) z.1.1 z.2 z.1.2)
      (((Probability.timeMeasure T).prod P).prod ν))
    (h : Tendsto (fun i ↦ ∫⁻ ω, ν.fieldEnergy (f i - g) T ω ∂P) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (fun z : (ℝ≥0 × Ω) × E ↦ (f i - g) z.1.1 z.2 z.1.2) 2
      (((Probability.timeMeasure T).prod P).prod ν)) l (𝓝 0) := by
  have h' := ((ENNReal.continuous_rpow_const (y := ((2 : ℕ) : ℝ)⁻¹)).tendsto 0).comp h
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h'
  refine h'.congr' (hfg.mono fun i hi ↦ ?_)
  rw [Function.comp_apply, ← eLpNorm_two_sq_eq_lintegral_fieldEnergy hi,
    ENNReal.pow_rpow_inv_natCast two_ne_zero]

/-- If the energies of the differences tend to zero almost surely, the fields converge in energy, in
probability. -/
theorem tendstoInFieldEnergy_of_ae_tendsto [IsFiniteMeasure P] [l.IsCountablyGenerated]
    (hfg : ∀ᶠ i in l, AEMeasurable (ν.fieldEnergy (f i - g) T) P)
    (h : ∀ᵐ ω ∂P, Tendsto (fun i ↦ ν.fieldEnergy (f i - g) T ω) l (𝓝 0)) :
    TendstoInFieldEnergy P ν T f l g := fun _ hε ↦
  tendsto_measure_ge_of_ae_tendsto_zero hfg h hε.ne'

/-- The cutoffs of a predictable field at the levels `n` converge to it in energy, in probability,
if its energy is almost surely finite: almost surely they are eventually inactive. -/
theorem IsPredictableField.tendstoInFieldEnergy_fieldEnergyCutoff [SFinite ν] [IsFiniteMeasure P]
    (hg : IsPredictableField ℱ g) (hfin : ∀ᵐ ω ∂P, ν.fieldEnergy g T ω < ∞) :
    TendstoInFieldEnergy P ν T (fun n : ℕ ↦ ν.fieldEnergyCutoff n g) atTop g := by
  refine tendstoInFieldEnergy_of_ae_tendsto (.of_forall fun n ↦
    (((hg.fieldEnergyCutoff n).sub hg).measurable_fieldEnergy T).mono (ℱ.le T) le_rfl
      |>.aemeasurable) ?_
  filter_upwards [hfin] with ω hω
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [ENNReal.tendsto_nat_nhds_top.eventually (eventually_ge_nhds hω)] with n hn
  rw [← ν.fieldEnergy_zero T ω]
  refine Measure.fieldEnergy_congr ?_
  filter_upwards [Probability.ae_mem_Ioc_timeMeasure_prod ν T] with z hz
  simp [Measure.fieldEnergyCutoff_of_le hz.2 hn]

namespace TendstoInFieldEnergy

/-- Reindexing preserves convergence in energy. -/
theorem comp (h : TendstoInFieldEnergy P ν T f l g) {κ : Type*} {l' : Filter κ} {k : κ → ι}
    (hk : Tendsto k l' l) : TendstoInFieldEnergy P ν T (fun i ↦ f (k i)) l' g := fun ε hε ↦
  (h ε hε).comp hk

/-- Convergence in energy up to a horizon gives convergence up to all smaller horizons. -/
theorem mono_horizon [SFinite ν] (h : TendstoInFieldEnergy P ν T f l g) {S : ℝ≥0} (hS : S ≤ T) :
    TendstoInFieldEnergy P ν S f l g := fun _ hε ↦ by
  simp only [TendstoInFieldEnergy, Measure.fieldEnergy_def] at h ⊢
  exact tendsto_measure_lintegral_mono
    (Measure.prod_mono (Probability.timeMeasure_mono hS) le_rfl) h hε

/-- For fields that vanish after `S`, convergence in energy up to `S` gives convergence up to all
larger horizons. -/
theorem of_forall_eq_zero [SFinite ν] {S : ℝ≥0} (h : TendstoInFieldEnergy P ν S f l g)
    (hS : S ≤ T) (hf : ∀ᶠ i in l, ∀ s y ω, S < s → f i s y ω = 0)
    (hg : ∀ s y ω, S < s → g s y ω = 0) :
    TendstoInFieldEnergy P ν T f l g := fun ε hε ↦
  (h ε hε).congr' <| hf.mono fun i hi ↦ by
  have h' (ω : Ω) : ν.fieldEnergy (f i - g) T ω = ν.fieldEnergy (f i - g) S ω :=
    Measure.fieldEnergy_eq_of_forall_eq_zero hS fun s y hs ↦ by
      simp only [Pi.sub_apply, hi s y ω hs, hg s y ω hs, sub_zero]
  simp only [h']

/-- Fields that converge in energy may be added. Only the differences for one of the two families
need to be measurable, eventually and at each sample point. -/
protected theorem add
    (hfg : ∀ᶠ i in l, ∀ ω, AEMeasurable (fun z : ℝ≥0 × E ↦ (f i - g) z.1 z.2 ω)
      ((Probability.timeMeasure T).prod ν))
    (h₁ : TendstoInFieldEnergy P ν T f l g) (h₂ : TendstoInFieldEnergy P ν T f' l h) :
    TendstoInFieldEnergy P ν T (fun i ↦ f i + f' i) l (g + h) := fun ε hε ↦ by
  simp only [TendstoInFieldEnergy, Measure.fieldEnergy_def] at h₁ h₂
  simp only [add_sub_add_comm, Measure.fieldEnergy_def]
  exact tendsto_measure_lintegral_enorm_add_sq
    (hfg.mono fun _ hi ω ↦ (hi ω).eNorm.pow_const 2) h₁ h₂ hε

/-- Multiplying by a bounded field that does not depend on the index preserves convergence in
energy. -/
theorem bdd_mul {H : ℝ≥0 → E → Ω → ℝ} {C : ℝ} (hC : ∀ s y ω, |H s y ω| ≤ C)
    (h : TendstoInFieldEnergy P ν T f l g) :
    TendstoInFieldEnergy P ν T (fun i s y ω ↦ H s y ω * f i s y ω) l
      (fun s y ω ↦ H s y ω * g s y ω) := fun ε hε ↦ by
  simp only [TendstoInFieldEnergy, Measure.fieldEnergy_def] at h ⊢
  exact tendsto_measure_lintegral_enorm_sq_bdd_mul (ξ := fun _ : Ω ↦ C) (fun _ ↦ le_rfl) h
    (fun i z ω ↦ by
      simp only [Pi.sub_apply, ← mul_sub, eNorm_mul]
      gcongr
      exact eNorm_le_iff_norm_le.2 ((hC z.1 z.2 ω).trans (le_abs_self C))) hε

/-- Constant multiples of fields that converge in energy converge in energy. -/
protected theorem const_smul (c : ℝ) (h : TendstoInFieldEnergy P ν T f l g) :
    TendstoInFieldEnergy P ν T (fun i ↦ c • f i) l (c • g) :=
  h.bdd_mul (H := fun _ _ _ ↦ c) fun _ _ _ ↦ le_rfl

/-- The negatives of fields that converge in energy converge in energy. -/
protected theorem neg (h : TendstoInFieldEnergy P ν T f l g) :
    TendstoInFieldEnergy P ν T (fun i ↦ -f i) l (-g) := by
  simpa using h.const_smul (-1)

/-- Fields that converge in energy may be subtracted, with measurability as for sums. -/
protected theorem sub
    (hfg : ∀ᶠ i in l, ∀ ω, AEMeasurable (fun z : ℝ≥0 × E ↦ (f i - g) z.1 z.2 ω)
      ((Probability.timeMeasure T).prod ν))
    (h₁ : TendstoInFieldEnergy P ν T f l g) (h₂ : TendstoInFieldEnergy P ν T f' l h) :
    TendstoInFieldEnergy P ν T (fun i ↦ f i - f' i) l (g - h) := by
  simpa only [sub_eq_add_neg] using h₁.add hfg h₂.neg

end TendstoInFieldEnergy

end TendstoInFieldEnergy

end TauCeti
