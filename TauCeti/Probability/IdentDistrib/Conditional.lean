/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Equality of conditional laws

`CondIdentDistrib m f g μ` says that `f` and `g` have the same law on every event of the
sub-σ-algebra `m`. This formulation of tangency does not require regular conditional
distributions or a standard Borel target. On a σ-finite conditioning level it suffices to
test events of finite measure.

Adjoining a past-measurable parameter preserves this property. Consequently measurable
substitutions depending on the past preserve conditional laws, and nonnegative or Bochner
tests of the resulting pairs have equal integrals. These are the conditional-law identities
used to compare tangent martingale increments.

Equality of joint laws with a common parameter also permits revealing that parameter in the
conditioning σ-algebra. A conditionally symmetric vector has zero integral on every
conditioning event and zero conditional expectation.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.4, 4.4.4–4.4.6, pp. 321–323.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {Ω α β γ : Type*} {m mΩ : MeasurableSpace Ω}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {μ : Measure Ω} {f g k : Ω → α}

/-- Equality of conditional laws given `m`, expressed by equality of the laws restricted to
each `m`-measurable event. Measurability of the variables is included through `IdentDistrib`.
For martingale increments, `m` is the preceding level of the filtration. -/
def CondIdentDistrib (m : MeasurableSpace Ω) (f g : Ω → α) (μ : @Measure Ω mΩ) : Prop :=
  letI := mΩ
  ∀ s, MeasurableSet[m] s → IdentDistrib f g (μ.restrict s) (μ.restrict s)

/-- Conditional equality in distribution is precisely equality in distribution on every
conditioning event. -/
theorem condIdentDistrib_iff : CondIdentDistrib m f g μ ↔
    ∀ s, MeasurableSet[m] s → IdentDistrib f g (μ.restrict s) (μ.restrict s) := Iff.rfl

namespace CondIdentDistrib

/-- A measurable variable has its own conditional law. -/
protected theorem refl (hf : AEMeasurable f μ) : CondIdentDistrib m f f μ :=
  fun _ _ ↦ .refl hf.restrict

/-- Conditional equality in distribution is symmetric. -/
protected theorem symm (h : CondIdentDistrib m f g μ) : CondIdentDistrib m g f μ :=
  fun s hs ↦ (h s hs).symm

/-- Conditional equality in distribution is transitive. -/
protected theorem trans (h : CondIdentDistrib m f g μ) (h' : CondIdentDistrib m g k μ) :
    CondIdentDistrib m f k μ := fun s hs ↦ (h s hs).trans (h' s hs)

/-- Restricting to a conditioning event preserves equality of conditional laws. -/
theorem restrict (h : CondIdentDistrib m f g μ) (hm : m ≤ mΩ) {s : Set Ω}
    (hs : MeasurableSet[m] s) : CondIdentDistrib m f g (μ.restrict s) := by
  intro t ht
  simpa only [Measure.restrict_restrict (hm t ht)] using h (t ∩ s) (ht.inter hs)

/-- Equality of conditional laws implies equality of the unconditional laws. -/
theorem identDistrib (h : CondIdentDistrib m f g μ) : IdentDistrib f g μ μ := by
  simpa using h univ MeasurableSet.univ

/-- Forgetting conditioning information preserves equality of conditional laws. -/
theorem mono (h : CondIdentDistrib m f g μ) {m' : MeasurableSpace Ω} (hm : m' ≤ m) :
    CondIdentDistrib m' f g μ := fun s hs ↦ h s (hm s hs)

/-- Measurable substitutions preserve equality of conditional laws. -/
theorem comp (h : CondIdentDistrib m f g μ) {u : α → β} (hu : Measurable u) :
    CondIdentDistrib m (u ∘ f) (u ∘ g) μ := fun s hs ↦ (h s hs).comp hu

/-- Replacing either variable by an almost everywhere equal one preserves its conditional
law. -/
theorem congr (h : CondIdentDistrib m f g μ) {f' g' : Ω → α}
    (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') : CondIdentDistrib m f' g' μ := by
  intro s hs
  exact ((IdentDistrib.of_ae_eq (h s hs).aemeasurable_fst
    (ae_restrict_of_ae hf)).symm.trans (h s hs)).trans
      (IdentDistrib.of_ae_eq (h s hs).aemeasurable_snd (ae_restrict_of_ae hg))

/-- The two variables charge each measurable target event equally inside a past event. -/
theorem measure_inter_preimage_eq (h : CondIdentDistrib m f g μ) (hm : m ≤ mΩ)
    {s : Set Ω} (hs : MeasurableSet[m] s) {t : Set α} (ht : MeasurableSet t) :
    μ (s ∩ f ⁻¹' t) = μ (s ∩ g ⁻¹' t) := by
  simpa only [Measure.restrict_apply' (hm s hs), inter_comm] using
    (h s hs).measure_mem_eq ht

/-- Scaling the measure by a constant preserves equality of conditional laws. -/
theorem smul_measure (h : CondIdentDistrib m f g μ) (c : ℝ≥0∞) :
    CondIdentDistrib m f g (c • μ) := by
  intro s hs
  have hs' := h s hs
  rw [Measure.restrict_smul]
  exact ⟨hs'.aemeasurable_fst.smul_measure c, hs'.aemeasurable_snd.smul_measure c, by
    rw [Measure.map_smul, Measure.map_smul, hs'.map_eq] <;>
      first | exact hs'.aemeasurable_fst | exact hs'.aemeasurable_snd⟩

/-- Equality of conditional laws pulls back along a measure-preserving map, together with the
conditioning σ-algebra. The map need not be injective. -/
theorem comp_measurePreserving {Ω' : Type*} {m' mΩ' : MeasurableSpace Ω'} {μ' : Measure Ω'}
    {f' g' : Ω' → α} (h : CondIdentDistrib m' f' g' μ') (hm' : m' ≤ mΩ') {φ : Ω → Ω'}
    (hφ : MeasurePreserving φ μ μ') :
    CondIdentDistrib (m'.comap φ) (f' ∘ φ) (g' ∘ φ) μ := by
  rintro s ⟨t, ht, rfl⟩
  have hφt := hφ.restrict_preimage (hm' t ht)
  have hft := h t ht
  rw [← hφt.map_eq] at hft
  have hφm : AEMeasurable φ (μ.restrict (φ ⁻¹' t)) := hφt.measurable.aemeasurable
  exact ⟨hft.aemeasurable_fst.comp_aemeasurable hφm, hft.aemeasurable_snd.comp_aemeasurable hφm,
    by rw [← AEMeasurable.map_map_of_aemeasurable hft.aemeasurable_fst hφm,
      ← AEMeasurable.map_map_of_aemeasurable hft.aemeasurable_snd hφm, hft.map_eq]⟩

end CondIdentDistrib

/-- With no conditioning information, equality of conditional laws is ordinary equality in
distribution. In particular any pair of identically distributed variables gives a witness. -/
@[simp]
theorem condIdentDistrib_bot_iff : CondIdentDistrib ⊥ f g μ ↔ IdentDistrib f g μ μ := by
  refine ⟨CondIdentDistrib.identDistrib, fun h s hs ↦ ?_⟩
  rcases MeasurableSpace.measurableSet_bot_iff.1 hs with rfl | rfl
  · exact ⟨h.aemeasurable_fst.restrict, h.aemeasurable_snd.restrict, by simp⟩
  · simpa using h

/-- On a σ-finite conditioning level, finite-measure conditioning events determine all
conditional laws. The ambient measure itself need not be finite. -/
theorem condIdentDistrib_iff_finite (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)] :
    CondIdentDistrib m f g μ ↔ ∀ s, MeasurableSet[m] s → μ s < ∞ →
      IdentDistrib f g (μ.restrict s) (μ.restrict s) := by
  refine ⟨fun h s hs _ ↦ h s hs, fun h ↦ ?_⟩
  have hcover (n : ℕ) := h _ (measurableSet_spanningSets (μ.trim hm) n)
    (measure_spanningSets_trim_lt_top hm μ n)
  have hf : AEMeasurable f μ := by
    simpa only [iUnion_spanningSets, Measure.restrict_univ] using
      AEMeasurable.iUnion (fun n ↦ (hcover n).aemeasurable_fst)
  have hg : AEMeasurable g μ := by
    simpa only [iUnion_spanningSets, Measure.restrict_univ] using
      AEMeasurable.iUnion (fun n ↦ (hcover n).aemeasurable_snd)
  intro s hs
  refine ⟨hf.restrict, hg.restrict, ?_⟩
  ext t ht
  simp only [Measure.map_apply_of_aemeasurable hf.restrict ht,
    Measure.map_apply_of_aemeasurable hg.restrict ht, Measure.restrict_apply' (hm s hs)]
  let S := spanningSets (μ.trim hm)
  have hlim (u : Set Ω) : μ (u ∩ s) = ⨆ n, μ (u ∩ (s ∩ S n)) := by
    have hmono : Monotone (fun n ↦ u ∩ (s ∩ S n)) :=
      fun i j hij ↦ inter_subset_inter_right _ (inter_subset_inter_right _
        (monotone_spanningSets _ hij))
    rw [← hmono.measure_iUnion, ← inter_iUnion, ← inter_iUnion,
      iUnion_spanningSets, inter_univ]
  rw [hlim, hlim]
  congr 1
  funext n
  have hsn := hs.inter (measurableSet_spanningSets (μ.trim hm) n)
  have hfin : μ (s ∩ S n) < ∞ :=
    (measure_mono inter_subset_right).trans_lt (measure_spanningSets_trim_lt_top hm μ n)
  simpa only [Measure.restrict_apply' (hm _ hsn)] using (h _ hsn hfin).measure_mem_eq ht

/-- Nonnegative measurable tests characterize equality of conditional laws. The tests and
their integrals may be unbounded. -/
theorem condIdentDistrib_iff_lintegral (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    CondIdentDistrib m f g μ ↔ ∀ s, MeasurableSet[m] s →
      ∀ u : α → ℝ≥0∞, Measurable u →
        ∫⁻ ω in s, u (f ω) ∂μ = ∫⁻ ω in s, u (g ω) ∂μ := by
  refine ⟨fun h s hs u hu ↦ ((h s hs).comp hu).lintegral_eq, fun h s hs ↦ ?_⟩
  refine ⟨hf.restrict, hg.restrict, Measure.ext_of_lintegral _ fun u hu ↦ ?_⟩
  simpa only [lintegral_map' hu.aemeasurable hf.restrict,
    lintegral_map' hu.aemeasurable hg.restrict] using h s hs u hu

/-- On a σ-finite conditioning level, integrable real tests on finite past events already
characterize equality of conditional laws. Requiring both tests to be integrable loses no
information, since indicators of target events are integrable on each finite past event. -/
theorem condIdentDistrib_iff_integral (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    CondIdentDistrib m f g μ ↔ ∀ s, MeasurableSet[m] s → μ s < ∞ →
      ∀ u : α → ℝ, Measurable u → IntegrableOn (u ∘ f) s μ →
        IntegrableOn (u ∘ g) s μ →
          ∫ ω in s, u (f ω) ∂μ = ∫ ω in s, u (g ω) ∂μ := by
  refine ⟨fun h s hs _ u hu _ _ ↦ ((h s hs).comp hu).integral_eq, fun h ↦ ?_⟩
  apply (condIdentDistrib_iff_finite hm).2
  intro s hs hfin
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hfin⟩
  refine ⟨hf.restrict, hg.restrict, ?_⟩
  ext t ht
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
  let u : α → ℝ := t.indicator 1
  have hu : Measurable u := measurable_const.indicator ht
  have huf : IntegrableOn (u ∘ f) s μ :=
    (integrable_map_measure hu.aestronglyMeasurable hf.restrict).1
      ((integrable_const (1 : ℝ)).indicator ht)
  have hug : IntegrableOn (u ∘ g) s μ :=
    (integrable_map_measure hu.aestronglyMeasurable hg.restrict).1
      ((integrable_const (1 : ℝ)).indicator ht)
  have heq := h s hs hfin u hu huf hug
  rw [← integral_map hf.restrict hu.aestronglyMeasurable,
    ← integral_map hg.restrict hu.aestronglyMeasurable] at heq
  simpa only [u, integral_indicator_one ht, measureReal_def] using heq

namespace CondIdentDistrib

/-- On a finite past event, adjoining a past-measurable parameter preserves the joint law.
The target measurable spaces are arbitrary. -/
theorem identDistrib_prodMk_restrict (h : CondIdentDistrib m f g μ) (hm : m ≤ mΩ)
    {v : Ω → β} (hv : Measurable[m] v) {s : Set Ω} (hs : MeasurableSet[m] s)
    (hfin : μ s < ∞) :
    IdentDistrib (fun ω ↦ (f ω, v ω)) (fun ω ↦ (g ω, v ω))
      (μ.restrict s) (μ.restrict s) := by
  have hv' : Measurable v := hv.mono hm le_rfl
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hfin⟩
  refine ⟨h.identDistrib.aemeasurable_fst.restrict.prodMk hv'.aemeasurable,
    h.identDistrib.aemeasurable_snd.restrict.prodMk hv'.aemeasurable, ?_⟩
  apply Measure.ext_prod
  intro a b ha hb
  rw [Measure.map_apply_of_aemeasurable
    (h.identDistrib.aemeasurable_fst.restrict.prodMk hv'.aemeasurable) (ha.prod hb),
    Measure.map_apply_of_aemeasurable
    (h.identDistrib.aemeasurable_snd.restrict.prodMk hv'.aemeasurable) (ha.prod hb)]
  simpa only [mk_preimage_prod, Measure.restrict_apply' (hm s hs), inter_assoc,
    inter_left_comm, inter_comm] using
    h.measure_inter_preimage_eq hm (hs.inter (hv hb)) ha

/-- Adjoining any past-measurable parameter preserves equality of conditional laws on a
σ-finite conditioning level. Localization is necessary: equality on rectangles alone does
not determine arbitrary infinite measures on a product. -/
theorem prodMk (h : CondIdentDistrib m f g μ) (hm : m ≤ mΩ)
    [SigmaFinite (μ.trim hm)] {v : Ω → β} (hv : Measurable[m] v) :
    CondIdentDistrib m (fun ω ↦ (f ω, v ω)) (fun ω ↦ (g ω, v ω)) μ :=
  (condIdentDistrib_iff_finite hm).2
    fun _ hs hfin ↦ h.identDistrib_prodMk_restrict hm hv hs hfin

/-- Measurable substitutions depending on a past-measurable parameter preserve conditional
laws. This includes predictable transforms of tangent increments. -/
theorem comp_prodMk (h : CondIdentDistrib m f g μ) (hm : m ≤ mΩ)
    [SigmaFinite (μ.trim hm)] {v : Ω → β} (hv : Measurable[m] v)
    {u : α × β → γ} (hu : Measurable u) :
    CondIdentDistrib m (fun ω ↦ u (f ω, v ω)) (fun ω ↦ u (g ω, v ω)) μ :=
  (h.prodMk hm hv).comp hu

/-- Nonnegative measurable tests with a past-measurable parameter have equal integrals on
every past event. No finiteness of the integrals is assumed. -/
theorem lintegral_comp_prodMk_eq (h : CondIdentDistrib m f g μ) (hm : m ≤ mΩ)
    [SigmaFinite (μ.trim hm)] {v : Ω → β} (hv : Measurable[m] v)
    {u : α × β → ℝ≥0∞} (hu : Measurable u) {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫⁻ ω in s, u (f ω, v ω) ∂μ = ∫⁻ ω in s, u (g ω, v ω) ∂μ :=
  (h.comp_prodMk hm hv hu s hs).lintegral_eq

/-- A Bochner test with a past-measurable parameter is integrable on a past event for one
variable exactly when it is integrable there for the other. -/
theorem integrableOn_comp_prodMk_iff {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (h : CondIdentDistrib m f g μ) (hm : m ≤ mΩ)
    [SigmaFinite (μ.trim hm)] {v : Ω → β} (hv : Measurable[m] v)
    {u : α × β → E} (hu : Measurable u) {s : Set Ω} (hs : MeasurableSet[m] s) :
    IntegrableOn (fun ω ↦ u (f ω, v ω)) s μ ↔
      IntegrableOn (fun ω ↦ u (g ω, v ω)) s μ :=
  (h.comp_prodMk hm hv hu s hs).integrable_iff

/-- Bochner tests with a past-measurable parameter have equal integrals on past events.
The equality also respects the convention that a nonintegrable function has integral zero. -/
theorem integral_comp_prodMk_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (h : CondIdentDistrib m f g μ) (hm : m ≤ mΩ)
    [SigmaFinite (μ.trim hm)] {v : Ω → β} (hv : Measurable[m] v)
    {u : α × β → E} (hu : Measurable u) {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫ ω in s, u (f ω, v ω) ∂μ = ∫ ω in s, u (g ω, v ω) ∂μ :=
  (h.comp_prodMk hm hv hu s hs).integral_eq

end CondIdentDistrib

end TauCeti

namespace ProbabilityTheory.IdentDistrib

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure Ω} {f g : Ω → α} {v : Ω → β}

/-- Equality of the joint laws with the same parameter implies equality of conditional laws
given that parameter. No finiteness or regular conditional distribution is required. -/
theorem condIdentDistrib_comap
    (h : IdentDistrib (fun ω ↦ (f ω, v ω)) (fun ω ↦ (g ω, v ω)) μ μ) :
    TauCeti.CondIdentDistrib (MeasurableSpace.comap v inferInstance) f g μ := by
  rintro s ⟨t, ht, rfl⟩
  have hf := h.aemeasurable_fst.fst
  have hg := h.aemeasurable_snd.fst
  have hv := h.aemeasurable_fst.snd
  refine ⟨hf.restrict, hg.restrict, ?_⟩
  ext a ha
  simpa only [Measure.map_apply_of_aemeasurable hf.restrict ha,
    Measure.map_apply_of_aemeasurable hg.restrict ha,
    Measure.restrict_apply₀' (hv.nullMeasurable ht), mk_preimage_prod] using
    h.measure_mem_eq (ha.prod ht)

end ProbabilityTheory.IdentDistrib

namespace TauCeti.CondIdentDistrib

variable {Ω α β : Type*} {m mΩ : MeasurableSpace Ω}
  [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω}
  {f g : Ω → α} {v : Ω → β}

/-- If two variables have the same joint conditional law with a common parameter, revealing
that parameter preserves equality of their conditional laws. -/
theorem sup_comap
    (h : CondIdentDistrib m (fun ω ↦ (f ω, v ω)) (fun ω ↦ (g ω, v ω)) μ)
    (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)] :
    CondIdentDistrib (m ⊔ MeasurableSpace.comap v inferInstance) f g μ := by
  -- The identity parameter carries the past σ-algebra, while the source carries `mΩ`.
  let : MeasurableSpace ((α × β) × Ω) :=
    @Prod.instMeasurableSpace (α × β) Ω _ m
  let : MeasurableSpace (β × Ω) := @Prod.instMeasurableSpace β Ω _ m
  have hjoint := (@CondIdentDistrib.prodMk Ω (α × β) Ω m mΩ _ m μ _ _ h hm _
    id (@measurable_id Ω m)).identDistrib
  have h := @ProbabilityTheory.IdentDistrib.condIdentDistrib_comap Ω α (β × Ω) mΩ _
    (@Prod.instMeasurableSpace β Ω _ m) μ f g (fun ω ↦ (v ω, ω))
    (hjoint.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have hid : MeasurableSpace.comap (fun ω : Ω ↦ ω) m = m := MeasurableSpace.comap_id
  simpa only [Prod.instMeasurableSpace, MeasurableSpace.comap_prodMk,
    hid, sup_comm] using h

end TauCeti.CondIdentDistrib

namespace TauCeti.CondIdentDistrib

variable {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {f : Ω → E}

/-- A conditionally symmetric vector has zero integral on every conditioning event.
This also respects the convention that a nonintegrable function has integral zero. -/
theorem setIntegral_eq_zero_of_neg (h : CondIdentDistrib m f (-f) μ)
    {s : Set Ω} (hs : MeasurableSet[m] s) : ∫ ω in s, f ω ∂μ = 0 := by
  have heq := (h s hs).integral_eq
  simp only [Pi.neg_apply, integral_neg] at heq
  have hz : (2 : ℝ) • (∫ ω in s, f ω ∂μ) = 0 := by
    rw [two_smul, ← eq_neg_iff_add_eq_zero]
    exact heq
  exact (smul_eq_zero.mp hz).resolve_left two_ne_zero

/-- A conditionally symmetric vector has zero conditional expectation. No integrability
assumption is needed, since Mathlib assigns conditional expectation zero otherwise. -/
theorem condExp_eq_zero_of_neg [CompleteSpace E] (h : CondIdentDistrib m f (-f) μ) :
    μ[f | m] =ᵐ[μ] 0 := by
  by_cases hm : m ≤ mΩ
  · by_cases hsf : SigmaFinite (μ.trim hm)
    · let := hsf
      by_cases hf : Integrable f μ
      · refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf
          (fun _ _ _ ↦ integrable_zero _ _ _) (fun s hs _ ↦ ?_)
          aestronglyMeasurable_zero).symm
        simp only [Pi.zero_apply, integral_zero, h.setIntegral_eq_zero_of_neg hs]
      · simp only [condExp_of_not_integrable hf, Filter.EventuallyEq.rfl]
    · simp only [condExp_of_not_sigmaFinite hm hsf, Filter.EventuallyEq.rfl]
  · simp only [condExp_of_not_le hm, Filter.EventuallyEq.rfl]

end TauCeti.CondIdentDistrib
