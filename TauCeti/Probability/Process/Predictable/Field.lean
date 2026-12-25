/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Predictable.Basic
public import TauCeti.Probability.Process.TimeMeasure
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.Probability.Process.AccumulatedEnergy

/-!
# Predictable random fields and their energy

A random field `g : ℝ≥0 → E → Ω → ℝ` on time and a space `E` is predictable for a filtration `ℱ`
when it is measurable for the product of the predictable σ-algebra on `ℝ≥0 × Ω` with the σ-algebra
of `E`. These are the integrands of stochastic integrals against a space-time noise. Their size on
`(0, T] × E` is measured by the energy `∫_(0,T] ∫_E g(s, y)² ν(dy) ds`, a random variable with
values in `[0, ∞]`.

The energy is a predictable process in the horizon `T`, so a field may be switched off as soon as
its energy exceeds a level `c`, without looking into the future. The field so obtained has energy at
most `c`, and it is the original field on the event where the energy up to `T` is at most `c`.

## Main definitions

* `TauCeti.IsPredictableField ℱ g`: the field `g` is predictable.
* `TauCeti.fieldEnergy ν g T ω`: the energy of `g` on `(0, T] × E`.
* `TauCeti.fieldEnergyCutoff ν c g`: the field `g`, switched off when its energy exceeds `c`.
* `TauCeti.TendstoInFieldEnergy P ν T f l g`: the fields `f i` converge to `g` in energy, in
  probability.

## Main results

* `TauCeti.IsPredictableField.measurable_fieldEnergy`: the energy up to `T` is known at time `T`.
* `TauCeti.IsPredictableField.lintegral_fieldEnergy`: the mean energy is a squared `L²` norm.
* `TauCeti.IsPredictableField.fieldEnergyCutoff`: the cutoff field is predictable.
* `TauCeti.fieldEnergy_fieldEnergyCutoff_le`: its energy is at most `c`.
* `TauCeti.tendstoInFieldEnergy_of_tendsto_lintegral` and
  `TauCeti.tendstoInFieldEnergy_of_ae_tendsto`: convergence of the energies in mean or almost surely
  implies convergence in energy, in probability.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {g h : ℝ≥0 → E → Ω → ℝ} {ν : Measure E}

/-- A random field `g : ℝ≥0 → E → Ω → ℝ` is **predictable** for `ℱ` if it is measurable for the
product of the predictable σ-algebra of `ℱ`, on `ℝ≥0 × Ω`, with the σ-algebra of `E`. -/
def IsPredictableField (ℱ : Filtration ℝ≥0 mΩ) (g : ℝ≥0 → E → Ω → ℝ) : Prop :=
  Measurable[ℱ.predictable.prod inferInstance] fun p : (ℝ≥0 × Ω) × E ↦ g p.1.1 p.2 p.1.2

/-- The defining property of a predictable field. -/
theorem isPredictableField_iff : IsPredictableField ℱ g ↔
    Measurable[ℱ.predictable.prod inferInstance] fun p : (ℝ≥0 × Ω) × E ↦ g p.1.1 p.2 p.1.2 :=
  Iff.rfl

/-- The **energy** `∫_(0,T] ∫_E g(s, y)² ν(dy) ds` of a random field on `(0, T] × E`, as a lower
integral, so that it is infinite when `g` is not square integrable. -/
noncomputable def fieldEnergy (ν : Measure E) (g : ℝ≥0 → E → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ z, ‖g z.1 z.2 ω‖ₑ ^ 2 ∂(Probability.timeMeasure T).prod ν

/-- The defining formula of the energy. -/
theorem fieldEnergy_def (ν : Measure E) (g : ℝ≥0 → E → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    fieldEnergy ν g T ω = ∫⁻ z, ‖g z.1 z.2 ω‖ₑ ^ 2 ∂(Probability.timeMeasure T).prod ν :=
  (rfl)

/-- Fields that agree almost everywhere in time and space at a sample point have the same energy
there. -/
theorem fieldEnergy_congr {T : ℝ≥0} {ω : Ω}
    (hgh : ∀ᵐ z ∂(Probability.timeMeasure T).prod ν, g z.1 z.2 ω = h z.1 z.2 ω) :
    fieldEnergy ν g T ω = fieldEnergy ν h T ω := by
  rw [fieldEnergy_def, fieldEnergy_def]
  exact lintegral_congr_ae (hgh.mono fun z hz ↦ by simp only [hz])

/-- The field `g`, switched off at the times `s` at which its energy up to `s` exceeds `c`. -/
noncomputable def fieldEnergyCutoff (ν : Measure E) (c : ℝ≥0∞) (g : ℝ≥0 → E → Ω → ℝ) :
    ℝ≥0 → E → Ω → ℝ :=
  fun s y ω ↦ {r | fieldEnergy ν g r ω ≤ c}.indicator (fun r ↦ g r y ω) s

namespace IsPredictableField

/-- The product of a predictable process and a function on `E` is a predictable field. -/
theorem mul_of_measurable {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H) {f : E → ℝ}
    (hf : Measurable f) : IsPredictableField ℱ fun s y ω ↦ H s ω * f y := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact (hH.stronglyMeasurable_uncurry.measurable.comp measurable_fst).mul (hf.comp measurable_snd)

/-- The zero field is predictable. -/
protected theorem zero : IsPredictableField ℱ (0 : ℝ≥0 → E → Ω → ℝ) :=
  @measurable_const _ _ _ (ℱ.predictable.prod inferInstance) _

/-- Sums of predictable fields are predictable. -/
protected theorem add (hg : IsPredictableField ℱ g) (hh : IsPredictableField ℱ h) :
    IsPredictableField ℱ (g + h) :=
  Measurable.add hg hh

/-- Differences of predictable fields are predictable. -/
protected theorem sub (hg : IsPredictableField ℱ g) (hh : IsPredictableField ℱ h) :
    IsPredictableField ℱ (g - h) :=
  Measurable.sub hg hh

/-- Constant multiples of predictable fields are predictable. -/
protected theorem const_smul (hg : IsPredictableField ℱ g) (c : ℝ) : IsPredictableField ℱ (c • g) :=
  Measurable.const_smul hg c

/-- A predictable process times a predictable field is a predictable field. -/
theorem process_mul {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H)
    (hg : IsPredictableField ℱ g) : IsPredictableField ℱ fun s y ω ↦ H s ω * g s y ω := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact (hH.stronglyMeasurable_uncurry.measurable.comp measurable_fst).mul hg

/-- A predictable field is jointly measurable. -/
theorem measurable (hg : IsPredictableField ℱ g) :
    Measurable fun p : (ℝ≥0 × Ω) × E ↦ g p.1.1 p.2 p.1.2 :=
  Measurable.mono hg (sup_le_sup_right (MeasurableSpace.comap_mono ℱ.predictable_le_prod) _) le_rfl

/-- The sections of a predictable field at a sample point are measurable in time and space. -/
theorem measurable_section (hg : IsPredictableField ℱ g) (ω : Ω) :
    Measurable fun z : ℝ≥0 × E ↦ g z.1 z.2 ω :=
  hg.measurable.comp (((measurable_fst).prodMk measurable_const).prodMk measurable_snd)

end IsPredictableField

/-- The energy grows with the horizon. -/
theorem monotone_fieldEnergy (ν : Measure E) [SFinite ν] (g : ℝ≥0 → E → Ω → ℝ) (ω : Ω) :
    Monotone fun T ↦ fieldEnergy ν g T ω := fun _ _ h ↦ by
  simp only [fieldEnergy_def]
  exact lintegral_mono' (Measure.prod_mono (Probability.timeMeasure_mono h) le_rfl) le_rfl

/-- The zero field has no energy. -/
@[simp]
theorem fieldEnergy_zero (ν : Measure E) (T : ℝ≥0) (ω : Ω) : fieldEnergy ν 0 T ω = 0 := by
  simp [fieldEnergy_def]

/-- The energy does not grow beyond a time after which the field vanishes. -/
theorem fieldEnergy_eq_of_forall_eq_zero [SFinite ν] {S T : ℝ≥0} (hST : S ≤ T) {ω : Ω}
    (hg : ∀ s y, S < s → g s y ω = 0) : fieldEnergy ν g T ω = fieldEnergy ν g S ω := by
  rw [fieldEnergy_def, fieldEnergy_def, ← Probability.timeMeasure_restrict_of_le hST,
    ← Measure.restrict_univ (μ := ν), Measure.prod_restrict, Measure.restrict_univ,
    ← lintegral_indicator (measurableSet_Ioc.prod .univ)]
  refine lintegral_congr_ae ?_
  filter_upwards [Probability.ae_mem_Ioc_timeMeasure_prod ν T] with z hz
  by_cases hzS : z.1 ≤ S
  · simp [hz.1, hzS]
  · simp [hzS, hg z.1 z.2 (not_le.1 hzS)]

/-- The defining formula of the cutoff field. -/
theorem fieldEnergyCutoff_def (ν : Measure E) (c : ℝ≥0∞) (g : ℝ≥0 → E → Ω → ℝ) :
    fieldEnergyCutoff ν c g =
      fun s y ω ↦ {r | fieldEnergy ν g r ω ≤ c}.indicator (fun r ↦ g r y ω) s :=
  (rfl)

/-- Up to a horizon at which its energy is at most `c`, the cutoff field is the original one. -/
theorem fieldEnergyCutoff_of_le [SFinite ν] {c : ℝ≥0∞} {s T : ℝ≥0} (hs : s ≤ T) {ω : Ω}
    (h : fieldEnergy ν g T ω ≤ c) (y : E) : fieldEnergyCutoff ν c g s y ω = g s y ω :=
  indicator_of_mem (s := {r | fieldEnergy ν g r ω ≤ c})
    ((monotone_fieldEnergy ν g ω hs).trans h) _

variable [SFinite ν]

/-- The energy as an iterated integral. -/
theorem IsPredictableField.fieldEnergy_eq_setLIntegral (hg : IsPredictableField ℱ g) (T : ℝ≥0)
    (ω : Ω) : fieldEnergy ν g T ω = ∫⁻ s in Ioc 0 T, ∫⁻ y, ‖g s y ω‖ₑ ^ 2 ∂ν ∂nnvolume := by
  rw [fieldEnergy_def,
    lintegral_prod _ ((hg.measurable_section ω).eNorm.pow_const 2).aemeasurable,
    Probability.timeMeasure_eq_nnvolume_restrict]

/-- The mean energy of a predictable field is its squared `L²` norm in time, sample point and
space. -/
theorem IsPredictableField.lintegral_fieldEnergy (hg : IsPredictableField ℱ g) (P : Measure Ω)
    [SFinite P] (T : ℝ≥0) : ∫⁻ ω, fieldEnergy ν g T ω ∂P =
      ∫⁻ z, ‖g z.1.1 z.2 z.1.2‖ₑ ^ 2 ∂((Probability.timeMeasure T).prod P).prod ν := by
  have hm := hg.measurable.eNorm.pow_const 2
  rw [lintegral_prod _ hm.aemeasurable, lintegral_prod_symm' _ hm.lintegral_prod_right']
  refine lintegral_congr fun ω ↦ ?_
  rw [fieldEnergy_def,
    lintegral_prod _ ((hg.measurable_section ω).eNorm.pow_const 2).aemeasurable]

/-- The squared `L²` norm of a predictable field in time, sample point and space is its mean
energy. -/
theorem IsPredictableField.eLpNorm_two_sq (hg : IsPredictableField ℱ g) (P : Measure Ω)
    [SFinite P] (T : ℝ≥0) :
    eLpNorm (fun z : (ℝ≥0 × Ω) × E ↦ g z.1.1 z.2 z.1.2) 2
      (((Probability.timeMeasure T).prod P).prod ν) ^ 2 = ∫⁻ ω, fieldEnergy ν g T ω ∂P := by
  rw [eLpNorm_two_sq_eq_lintegral hg.measurable.aestronglyMeasurable, hg.lintegral_fieldEnergy]

/-- A predictable field is square integrable in time, sample point and space exactly when its mean
energy is finite. -/
theorem IsPredictableField.memLp_two_iff (hg : IsPredictableField ℱ g) (P : Measure Ω)
    [SFinite P] (T : ℝ≥0) :
    MemLp (fun z : (ℝ≥0 × Ω) × E ↦ g z.1.1 z.2 z.1.2) 2
      (((Probability.timeMeasure T).prod P).prod ν) ↔ ∫⁻ ω, fieldEnergy ν g T ω ∂P ≠ ∞ := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, ← hg.eLpNorm_two_sq, lt_top_iff_ne_top, ne_eq,
    ne_eq, ENNReal.pow_eq_top_iff]
  simp

/-- The energy of a predictable field is a predictable process in the horizon. -/
theorem IsPredictableField.measurable_uncurry_fieldEnergy (hg : IsPredictableField ℱ g) :
    Measurable[ℱ.predictable] fun p : ℝ≥0 × Ω ↦ fieldEnergy ν g p.1 p.2 := by
  let F : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω ↦ ∫⁻ y, ‖g s y ω‖ₑ ^ 2 ∂ν
  have hF : IsStronglyPredictable ℱ F := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    rw [IsStronglyPredictable, Function.uncurry_def]
    exact (Measurable.lintegral_prod_right' (ν := ν) (Measurable.pow_const (Measurable.eNorm hg) 2)
      ).stronglyMeasurable
  have h := (hF.isStronglyProgressive.isProgressive.isStronglyPredictable_setLIntegral_Iic
    nnvolume).stronglyMeasurable_uncurry.measurable
  convert h using 2 with p
  rw [hg.fieldEnergy_eq_setLIntegral]
  exact setLIntegral_congr ((Ioc_ae_eq_Icc (μ := nnvolume)).trans (by rw [← bot_eq_zero, Icc_bot]))

/-- The energy up to the time `T` is known at the time `T`. -/
theorem IsPredictableField.measurable_fieldEnergy (hg : IsPredictableField ℱ g) (T : ℝ≥0) :
    Measurable[ℱ T] (fieldEnergy ν g T) :=
  hg.measurable_uncurry_fieldEnergy.comp (ℱ.measurable_prodMk_predictable T)

/-- Switching a predictable field off when its energy exceeds a level leaves it predictable. -/
theorem IsPredictableField.fieldEnergyCutoff (hg : IsPredictableField ℱ g) (c : ℝ≥0∞) :
    IsPredictableField ℱ (fieldEnergyCutoff ν c g) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact Measurable.indicator hg
    ((hg.measurable_uncurry_fieldEnergy.comp measurable_fst) measurableSet_Iic)

/-- The energy of the cutoff field is at most the level, at every horizon. -/
theorem fieldEnergy_fieldEnergyCutoff_le (hg : IsPredictableField ℱ g) (c : ℝ≥0∞) (T : ℝ≥0)
    (ω : Ω) : fieldEnergy ν (fieldEnergyCutoff ν c g) T ω ≤ c := by
  let L : Set ℝ≥0 := {s | fieldEnergy ν g s ω ≤ c}
  have hL : IsLowerSet L := fun s t hts hs ↦ (monotone_fieldEnergy ν g ω hts).trans hs
  calc fieldEnergy ν (fieldEnergyCutoff ν c g) T ω
      = ∫⁻ s in Ioc 0 T, L.indicator (fun s ↦ ∫⁻ y, ‖g s y ω‖ₑ ^ 2 ∂ν) s ∂nnvolume := by
        rw [(hg.fieldEnergyCutoff c).fieldEnergy_eq_setLIntegral]
        refine lintegral_congr fun s ↦ ?_
        by_cases hs : fieldEnergy ν g s ω ≤ c <;> simp [fieldEnergyCutoff_def, L, hs]
    _ = ∫⁻ s in L ∩ Iic T ∩ Ioi 0, ∫⁻ y, ‖g s y ω‖ₑ ^ 2 ∂ν ∂nnvolume := by
        rw [setLIntegral_indicator hL.ordConnected.measurableSet, inter_assoc, Iic_inter_Ioi]
    _ ≤ c := by
        rw [(hL.inter (IsLowerSet.Iic T)).setLIntegral_inter_Ioi_eq_iSup]
        exact iSup₂_le fun t ht ↦ (hg.fieldEnergy_eq_setLIntegral t ω).symm.trans_le ht.1

/-! ### Convergence in energy, in probability -/

section TendstoInFieldEnergy

variable {ν : Measure E} {ι : Type*} {P : Measure Ω} {T : ℝ≥0} {l : Filter ι}
  {f f' : ι → ℝ≥0 → E → Ω → ℝ}

/-- The fields `f i` **converge in energy, in probability** to `g` on `(0, T] × E`: for every
`ε > 0`, the probability that the energy of `f i - g` is at least `ε` tends to zero. -/
def TendstoInFieldEnergy (P : Measure Ω) (ν : Measure E) (T : ℝ≥0) (f : ι → ℝ≥0 → E → Ω → ℝ)
    (l : Filter ι) (g : ℝ≥0 → E → Ω → ℝ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun i ↦ P {ω | ε ≤ fieldEnergy ν (f i - g) T ω}) l (𝓝 0)

/-- The defining property of convergence in energy, in probability. -/
theorem tendstoInFieldEnergy_iff : TendstoInFieldEnergy P ν T f l g ↔
    ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun i ↦ P {ω | ε ≤ fieldEnergy ν (f i - g) T ω}) l (𝓝 0) :=
  Iff.rfl

/-- A constant sequence of fields converges in energy. -/
theorem tendstoInFieldEnergy_const (g : ℝ≥0 → E → Ω → ℝ) :
    TendstoInFieldEnergy P ν T (fun _ ↦ g) l g := fun ε hε ↦ by
  simp [hε.ne', tendsto_const_nhds]

/-- Convergence of the mean energies of the differences to zero implies convergence in energy, in
probability. -/
theorem tendstoInFieldEnergy_of_tendsto_lintegral
    (hfg : ∀ i, AEMeasurable (fieldEnergy ν (f i - g) T) P)
    (h : Tendsto (fun i ↦ ∫⁻ ω, fieldEnergy ν (f i - g) T ω ∂P) l (𝓝 0)) :
    TendstoInFieldEnergy P ν T f l g := fun ε hε ↦ by
  have hδ : min ε 1 ≠ 0 := (lt_min hε one_pos).ne'
  have hδ' : min ε 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.div_const h (.inr hδ)) (fun _ ↦ zero_le) fun i ↦ ?_
  exact (measure_mono fun ω hω ↦ (min_le_left ε 1).trans hω).trans
    (meas_ge_le_lintegral_div (hfg i) hδ hδ')

/-- If the energies of the differences tend to zero almost surely, the fields converge in energy, in
probability. -/
theorem tendstoInFieldEnergy_of_ae_tendsto [IsFiniteMeasure P] [l.IsCountablyGenerated]
    (hfg : ∀ i, Measurable (fieldEnergy ν (f i - g) T))
    (h : ∀ᵐ ω ∂P, Tendsto (fun i ↦ fieldEnergy ν (f i - g) T ω) l (𝓝 0)) :
    TendstoInFieldEnergy P ν T f l g := fun ε hε ↦ by
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  exact tendsto_measure_ge_of_ae_eventually_le (F := fun _ _ ↦ δ) hfg (fun _ ↦ measurable_const)
    (by simp [hδε.not_ge, tendsto_const_nhds]) (h.mono fun ω hω ↦ hω.eventually_le_const hδ)

namespace TendstoInFieldEnergy

/-- Reindexing preserves convergence in energy. -/
theorem comp (h : TendstoInFieldEnergy P ν T f l g) {κ : Type*} {l' : Filter κ} {k : κ → ι}
    (hk : Tendsto k l' l) : TendstoInFieldEnergy P ν T (fun i ↦ f (k i)) l' g := fun ε hε ↦
  (h ε hε).comp hk

/-- Convergence in energy up to a horizon gives convergence up to all smaller horizons. -/
theorem mono_horizon [SFinite ν] (h : TendstoInFieldEnergy P ν T f l g) {S : ℝ≥0} (hS : S ≤ T) :
    TendstoInFieldEnergy P ν S f l g := fun _ hε ↦
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h _ hε) (fun _ ↦ zero_le)
    fun i ↦ measure_mono fun ω hω ↦ hω.trans (monotone_fieldEnergy ν (f i - g) ω hS)

/-- For fields that vanish after `S`, convergence in energy up to `S` gives convergence up to all
larger horizons. -/
theorem of_forall_eq_zero [SFinite ν] {S : ℝ≥0} (h : TendstoInFieldEnergy P ν S f l g)
    (hS : S ≤ T) (hf : ∀ i s y ω, S < s → f i s y ω = 0) (hg : ∀ s y ω, S < s → g s y ω = 0) :
    TendstoInFieldEnergy P ν T f l g := fun ε hε ↦ (h ε hε).congr fun i ↦ by
  have h' (ω : Ω) : fieldEnergy ν (f i - g) T ω = fieldEnergy ν (f i - g) S ω :=
    fieldEnergy_eq_of_forall_eq_zero hS fun s y hs ↦ by
      simp only [Pi.sub_apply, hf i s y ω hs, hg s y ω hs, sub_zero]
  simp only [h']

/-- Fields that converge in energy may be added. -/
protected theorem add (hfg : ∀ᶠ i in l, ∀ ω, AEMeasurable (fun z : ℝ≥0 × E ↦ (f i - g) z.1 z.2 ω)
      ((Probability.timeMeasure T).prod ν))
    (h₁ : TendstoInFieldEnergy P ν T f l g) (h₂ : TendstoInFieldEnergy P ν T f' l h) :
    TendstoInFieldEnergy P ν T (fun i ↦ f i + f' i) l (g + h) := fun ε hε ↦ by
  simp only [TendstoInFieldEnergy, fieldEnergy_def] at h₁ h₂
  simp only [add_sub_add_comm, fieldEnergy_def]
  exact tendsto_measure_lintegral_enorm_add_sq
    (hfg.mono fun i hi ω ↦ (hi ω).eNorm.pow_const 2) h₁ h₂ hε

/-- Multiplying by a bounded process that does not depend on the index preserves convergence in
energy. -/
theorem bdd_mul {H : ℝ≥0 → Ω → ℝ} {C : ℝ} (hC : ∀ s ω, |H s ω| ≤ C)
    (h : TendstoInFieldEnergy P ν T f l g) :
    TendstoInFieldEnergy P ν T (fun i s y ω ↦ H s ω * f i s y ω) l
      (fun s y ω ↦ H s ω * g s y ω) := fun ε hε ↦ by
  simp only [TendstoInFieldEnergy, fieldEnergy_def] at h ⊢
  exact tendsto_measure_lintegral_enorm_sq_bdd_mul (ξ := fun _ : Ω ↦ C) (fun _ ↦ le_rfl) h
    (fun i z ω ↦ by
      simp only [Pi.sub_apply, ← mul_sub, eNorm_mul]
      gcongr
      exact eNorm_le_iff_norm_le.2 ((hC z.1 ω).trans (le_abs_self C))) hε

/-- Constant multiples of fields that converge in energy converge in energy. -/
protected theorem const_smul (c : ℝ) (h : TendstoInFieldEnergy P ν T f l g) :
    TendstoInFieldEnergy P ν T (fun i ↦ c • f i) l (c • g) :=
  h.bdd_mul (H := fun _ _ ↦ c) fun _ _ ↦ le_rfl

end TendstoInFieldEnergy

end TendstoInFieldEnergy

end TauCeti
