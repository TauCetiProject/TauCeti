/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.PointProcess.Temporal.Compensator
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Kernel.Finite
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Process.Predictable.Field

/-!
# Compensated integrals of predictable integrands are martingales

Let `N` be a temporal point process on `ℝ≥0 × E`, adapted to a filtration `𝓕`, with compensator
`A`, and let `H(t, ω, z)` be a predictable integrand with values in a Banach space. If
`𝔼 ∫_{(0, t] × E} ‖H‖ dA < ∞` for every `t`, then

  `t ↦ ∫_{(0, t] × E} H dN - ∫_{(0, t] × E} H dA`

is a martingale. For `H = 1` and the unit-rate Poisson process this is `N_t - t`. Predictability
cannot be weakened to adaptedness: the indicator of the first event time has integral `1` against
`N` from that time on, and integral `0` against an atomless compensator.

## Main results

* `TauCeti.IsCompensator.martingale_setIntegral_sub_setIntegral`: the martingale property for
  integrands with values in a real normed space.
* `TauCeti.martingale_compensated_integral`: the case of a real integrand.

## Implementation notes

The defining property of the compensator says that `P(dω) N(ω, dp)` and `P(dω) A(ω, dp)` agree on
the σ-algebra of the predictable integrands. Bochner integrals against these two measures are
therefore equal, over the predictable set `(s, t] × F × E` for an event `F` of `𝓕 s`, which is the
martingale property. The integrals are pathwise, so that they are adapted to `𝓕` itself and not
only to its completion.

## References

* P. Brémaud, *Point Process Calculus in Time and Space: An Introduction with Applications*,
  Springer, 2020, Theorem 5.1.31, (5.11)–(5.12), pp. 177–178.
* D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes*, Vol. II,
  2nd ed., Springer, 2008, Definition 14.1.I, p. 358.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [mE : MeasurableSpace E] {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {G : Type*} [NormedAddCommGroup G] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {N : Ω → TemporalPointMeasure E} {A : Ω → MarkedLocallyFiniteMeasure ℝ≥0 E}

/-! ### Adaptedness -/

/-- The integral over `(0, t] × E` of a predictable integrand against a random measure which is
known at the time `t` and finite on this set is known at the time `t`. -/
private theorem stronglyMeasurable_setIntegral_Ioc_prod [NormedSpace ℝ G] {t : ℝ≥0}
    {M : Ω → Measure (ℝ≥0 × E)}
    (hM : Measurable[𝓕 t] fun ω ↦ (M ω).restrict (Ioc 0 t ×ˢ univ))
    (hfin : ∀ ω, M ω (Ioc 0 t ×ˢ univ) ≠ ∞) {f : (ℝ≥0 × Ω) × E → G}
    (hf : StronglyMeasurable[𝓕.predictable.prod mE] f) :
    StronglyMeasurable[𝓕 t] fun ω ↦ ∫ p in Ioc 0 t ×ˢ univ, f ((p.1, ω), p.2) ∂M ω := by
  -- on `(0, t] × E` the integrand is the one at the time `min s t`, known at the time `t`
  have h (ω : Ω) : ∫ p in Ioc 0 t ×ˢ univ, f ((p.1, ω), p.2) ∂M ω =
      ∫ p in Ioc 0 t ×ˢ univ, f ((min p.1 t, ω), p.2) ∂M ω :=
    setIntegral_congr_fun (measurableSet_Ioc.prod .univ) fun p hp ↦ by
      simp only [min_eq_left hp.1.2]
  simp only [h]
  have hi := measurable_inclusion_predictable (𝓕 := 𝓕) (i := t)
  let _ : MeasurableSpace Ω := 𝓕 t
  let κ : Kernel Ω (ℝ≥0 × E) := ⟨_, hM⟩
  have (ω : Ω) : IsFiniteMeasure (κ ω) := isFiniteMeasure_restrict.2 (hfin ω)
  have := κ.isSFiniteKernel_of_isFiniteMeasure
  have hm : StronglyMeasurable fun q : Ω × (ℝ≥0 × E) ↦ f ((min q.2.1 t, q.1), q.2.2) :=
    hf.comp_measurable ((hi.comp ((((measurable_fst.comp measurable_snd).min
      measurable_const).subtype_mk (h := fun _ ↦ min_le_right _ _)).prodMk measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd))
  exact hm.integral_kernel_prod_right' (κ := κ)

/-- The restriction of an adapted random measure to `(0, t] × E` is known at the time `t`. -/
private theorem measurable_restrict_Ioc_of_adapted {M : Ω → Measure (ℝ≥0 × E)}
    (hM : Adapted 𝓕 fun t ω ↦ (M ω).restrict (Iic t ×ˢ univ)) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω ↦ (M ω).restrict (Ioc 0 t ×ˢ univ) := by
  have hm := (Measure.measurable_restrict ((measurableSet_Ioc (a := 0) (b := t)).prod
    (.univ (α := E)))).comp (hM t)
  simpa only [Function.comp_def, Measure.restrict_restrict_of_subset
    (prod_mono (Ioc_subset_Iic_self (a := 0) (b := t)) subset_rfl)] using hm

/-- A kernel given by the restrictions of marked locally finite measures to `(0, t] × E` is
s-finite. -/
private theorem isSFiniteKernel_of_eq_restrict {t : ℝ≥0}
    {κ : Kernel Ω (ℝ≥0 × E)}
    (hκ : ∀ ω, κ ω = (A ω : Measure (ℝ≥0 × E)).restrict (Ioc 0 t ×ˢ univ)) :
    IsSFiniteKernel κ :=
  have (ω : Ω) : IsFiniteMeasure (κ ω) := hκ ω ▸ isFiniteMeasure_restrict.2
    (measure_ne_top_of_subset (prod_mono Ioc_subset_Icc_self subset_rfl)
      ((A ω).measure_prod_univ_lt_top isCompact_Icc).ne)
  κ.isSFiniteKernel_of_isFiniteMeasure

/-! ### The mean measures on the predictable σ-algebra -/

/-- The mean measures of `N` and of its compensator, restricted to `(0, t] × E`, agree on the
σ-algebra of the predictable integrands. -/
private theorem IsCompensator.map_compProd_eq (h : IsCompensator P 𝓕 N A) {t : ℝ≥0}
    {κ η : Kernel Ω (ℝ≥0 × E)}
    (hκ : ∀ ω, κ ω = (N ω : Measure (ℝ≥0 × E)).restrict (Ioc 0 t ×ˢ univ))
    (hη : ∀ ω, η ω = (A ω : Measure (ℝ≥0 × E)).restrict (Ioc 0 t ×ˢ univ)) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    (P ⊗ₘ κ).map (fun q : Ω × (ℝ≥0 × E) ↦ ((q.2.1, q.1), q.2.2)) =
      (P ⊗ₘ η).map (fun q : Ω × (ℝ≥0 × E) ↦ ((q.2.1, q.1), q.2.2)) := by
  by_cases hP : SFinite P
  swap
  · simp [Measure.compProd_of_not_sfinite _ _ hP]
  have := isSFiniteKernel_of_eq_restrict (t := t) (κ := κ)
    (A := fun ω ↦ (N ω).toMarkedPointMeasure.toMarkedLocallyFinite) (by simpa using hκ)
  have := isSFiniteKernel_of_eq_restrict hη
  have he := 𝓕.measurable_prodMk_predictable_prod (E := E)
  have hT : MeasurableSet[𝓕.predictable.prod mE] {q : (ℝ≥0 × Ω) × E | q.1.1 ∈ Ioc 0 t} :=
    (𝓕.measurable_fst_predictable.comp measurable_fst) measurableSet_Ioc
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  ext S hS
  have hH : IsPredictableIntegrand 𝓕 fun q : ℝ≥0 × Ω × E ↦
      (S ∩ {q | q.1.1 ∈ Ioc 0 t}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((q.1, q.2.1), q.2.2) :=
    isPredictableIntegrand_iff.2 (measurable_const.indicator (hS.inter hT))
  -- both sides are the mean integrals of the indicator of `S ∩ (0, t] × Ω × E`
  have key {M : Measure (ℝ≥0 × E)} (ω : Ω) :
      M.restrict (Ioc 0 t ×ˢ univ) (Prod.mk ω ⁻¹'
        ((fun q : Ω × (ℝ≥0 × E) ↦ ((q.2.1, q.1), q.2.2)) ⁻¹' S)) =
      ∫⁻ p, (S ∩ {q | q.1.1 ∈ Ioc 0 t}).indicator (fun _ ↦ 1) ((p.1, ω), p.2) ∂M := by
    have hm : MeasurableSet (Prod.mk ω ⁻¹'
        ((fun q : Ω × (ℝ≥0 × E) ↦ ((q.2.1, q.1), q.2.2)) ⁻¹' S)) := measurable_prodMk_left (he hS)
    rw [Measure.restrict_apply hm, ← lintegral_indicator_one
      (hm.inter (measurableSet_Ioc.prod .univ))]
    refine lintegral_congr fun p ↦ ?_
    classical simp [indicator_apply]
  rw [Measure.map_apply he hS, Measure.map_apply he hS, Measure.compProd_apply (he hS),
    Measure.compProd_apply (he hS)]
  simp only [hκ, hη, key]
  exact h.lintegral_eq hH

/-- For a predictable `f` with `𝔼 ∫_{(0, t] × E} ‖f‖ dA < ∞`, the mean measures of `N` and of its
compensator on `(0, t] × E` both integrate `f`, with the same integral over predictable sets. -/
private theorem IsCompensator.integrable_compProd_and_setIntegral_eq [NormedSpace ℝ G]
    (h : IsCompensator P 𝓕 N A) {t : ℝ≥0}
    {κ η : Kernel Ω (ℝ≥0 × E)}
    (hκ : ∀ ω, κ ω = (N ω : Measure (ℝ≥0 × E)).restrict (Ioc 0 t ×ˢ univ))
    (hη : ∀ ω, η ω = (A ω : Measure (ℝ≥0 × E)).restrict (Ioc 0 t ×ˢ univ))
    {f : (ℝ≥0 × Ω) × E → G} (hf : StronglyMeasurable[𝓕.predictable.prod mE] f)
    (hfin : ∫⁻ ω, ∫⁻ p in Ioc 0 t ×ˢ univ, ‖f ((p.1, ω), p.2)‖ₑ
      ∂(A ω : Measure (ℝ≥0 × E)) ∂P < ∞) :
    Integrable (fun q : Ω × (ℝ≥0 × E) ↦ f ((q.2.1, q.1), q.2.2)) (P ⊗ₘ κ) ∧
      Integrable (fun q : Ω × (ℝ≥0 × E) ↦ f ((q.2.1, q.1), q.2.2)) (P ⊗ₘ η) ∧
      ∀ S, MeasurableSet[𝓕.predictable.prod mE] S →
        ∫ q in (fun q : Ω × (ℝ≥0 × E) ↦ ((q.2.1, q.1), q.2.2)) ⁻¹' S,
            f ((q.2.1, q.1), q.2.2) ∂(P ⊗ₘ κ) =
          ∫ q in (fun q : Ω × (ℝ≥0 × E) ↦ ((q.2.1, q.1), q.2.2)) ⁻¹' S,
            f ((q.2.1, q.1), q.2.2) ∂(P ⊗ₘ η) := by
  have heq := h.map_compProd_eq hκ hη
  have he := 𝓕.measurable_prodMk_predictable_prod (E := E)
  have hm : StronglyMeasurable fun q : Ω × (ℝ≥0 × E) ↦ f ((q.2.1, q.1), q.2.2) :=
    hf.comp_measurable he
  have hη' : Integrable (fun q : Ω × (ℝ≥0 × E) ↦ f ((q.2.1, q.1), q.2.2)) (P ⊗ₘ η) := by
    by_cases hP : SFinite P
    swap
    · simp [Measure.compProd_of_not_sfinite _ _ hP]
    have := isSFiniteKernel_of_eq_restrict hη
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, Measure.lintegral_compProd hm.eNorm]
    simpa only [hη] using hfin
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  refine ⟨?_, hη', fun S hS ↦ ?_⟩
  · exact (integrable_map_measure hf.aestronglyMeasurable he.aemeasurable).1
      (heq ▸ (integrable_map_measure hf.aestronglyMeasurable he.aemeasurable).2 hη')
  · rw [← setIntegral_map hS hf.aestronglyMeasurable he.aemeasurable, heq,
      setIntegral_map hS hf.aestronglyMeasurable he.aemeasurable]

/-! ### The martingale property -/

/-- The increment from `s` to `t` of the integral over `(0, ·] × E` is the integral over
`(s, ∞) × E` against the restriction of the measure to `(0, t] × E`. -/
private theorem setIntegral_Ioc_prod_sub [NormedSpace ℝ G] {μ : Measure (ℝ≥0 × E)} {s t : ℝ≥0}
    (hst : s ≤ t) {g : ℝ≥0 × E → G} (hg : IntegrableOn g (Ioc 0 t ×ˢ univ) μ) :
    ∫ p in Ioc 0 t ×ˢ univ, g p ∂μ - ∫ p in Ioc 0 s ×ˢ univ, g p ∂μ =
      ∫ p in Ioi s ×ˢ univ, g p ∂μ.restrict (Ioc 0 t ×ˢ univ) := by
  rw [← setIntegral_sdiff (measurableSet_Ioc.prod .univ) hg
      (prod_mono (Ioc_subset_Ioc_right hst) subset_rfl),
    Measure.restrict_restrict (measurableSet_Ioi.prod .univ)]
  congr 2
  ext p
  simp only [mem_sdiff, mem_inter_iff, mem_prod, mem_Ioc, mem_Ioi, mem_univ, and_true, not_and,
    not_le]
  exact ⟨fun hp ↦ ⟨hp.2 hp.1.1, hp.1⟩, fun hp ↦ ⟨hp.2, fun _ ↦ hp.1⟩⟩

/-- **Compensated integrals of predictable integrands are martingales.** Let `A` be a compensator
of `N` in `𝓕`, and let `H` be a predictable integrand with values in a real normed space such that
`𝔼 ∫_{(0, t] × E} ‖H‖ dA < ∞` for every `t`. Then the pathwise integrals
`∫_{(0, t] × E} H dN - ∫_{(0, t] × E} H dA` form a martingale. -/
theorem IsCompensator.martingale_setIntegral_sub_setIntegral [NormedSpace ℝ G]
    [SigmaFiniteFiltration P 𝓕] (h : IsCompensator P 𝓕 N A) {H : ℝ≥0 × Ω × E → G}
    (hH : StronglyMeasurable[𝓕.predictable.prod mE]
      fun q : (ℝ≥0 × Ω) × E ↦ H (q.1.1, q.1.2, q.2))
    (hint : ∀ t, ∫⁻ ω, ∫⁻ p in Ioc 0 t ×ˢ univ, ‖H (p.1, ω, p.2)‖ₑ
      ∂(A ω : Measure (ℝ≥0 × E)) ∂P < ∞) :
    Martingale (fun t ω ↦
      (∫ p in Ioc 0 t ×ˢ univ, H (p.1, ω, p.2) ∂(N ω : Measure (ℝ≥0 × E))) -
        ∫ p in Ioc 0 t ×ˢ univ, H (p.1, ω, p.2) ∂(A ω : Measure (ℝ≥0 × E))) 𝓕 P := by
  by_cases hG : CompleteSpace G
  swap
  · simp only [integral_of_not_completeSpace hG, sub_zero]
    exact martingale_zero G 𝓕 P
  have : SigmaFinite P := .of_trim (𝓕.le 0)
  -- both random measures are known at the time `t` and finite on `(0, t] × E`
  have hsub (t : ℝ≥0) : (Ioc 0 t ×ˢ univ : Set (ℝ≥0 × E)) ⊆ Icc 0 t ×ˢ univ :=
    prod_mono Ioc_subset_Icc_self subset_rfl
  have hNfin (t : ℝ≥0) (ω : Ω) := measure_ne_top_of_subset (hsub t)
    ((N ω).measure_prod_univ_lt_top (isCompact_Icc (a := 0) (b := t))).ne
  have hAfin (t : ℝ≥0) (ω : Ω) := measure_ne_top_of_subset (hsub t)
    ((A ω).measure_prod_univ_lt_top (isCompact_Icc (a := 0) (b := t))).ne
  have hNm := measurable_restrict_Ioc_of_adapted h.adapted
  let κ (t : ℝ≥0) : Kernel Ω (ℝ≥0 × E) := ⟨_, (hNm t).mono (𝓕.le t) le_rfl⟩
  let η (t : ℝ≥0) : Kernel Ω (ℝ≥0 × E) :=
    ⟨_, (h.measurable_restrict_Ioc t).mono (𝓕.le t) le_rfl⟩
  have (t : ℝ≥0) := isSFiniteKernel_of_eq_restrict (t := t) (κ := κ t)
    (A := fun ω ↦ (N ω).toMarkedPointMeasure.toMarkedLocallyFinite) (by simp [κ])
  have (t : ℝ≥0) := isSFiniteKernel_of_eq_restrict (κ := η t) fun _ ↦ rfl
  have key (t : ℝ≥0) := h.integrable_compProd_and_setIntegral_eq (κ := κ t) (η := η t)
    (fun _ ↦ rfl) (fun _ ↦ rfl) hH (hint t)
  have hiN (t : ℝ≥0) := (key t).1.integral_measure_compProd
  have hiA (t : ℝ≥0) := (key t).2.1.integral_measure_compProd
  refine (StronglyAdapted.martingale_iff_setIntegral_eq (fun t ↦
    (stronglyMeasurable_setIntegral_Ioc_prod (hNm t) (hNfin t) hH).sub
      (stronglyMeasurable_setIntegral_Ioc_prod (h.measurable_restrict_Ioc t)
        (hAfin t) hH)) fun t ↦ (hiN t).sub (hiA t)).2 fun s t hst F hF ↦ ?_
  -- the two increments from `s` to `t` have the same mean on `F`
  have h₃ := (key t).2.2 _ ((measurableSet_predictable_Ioi_prod hF).prod .univ)
  have hpre : (fun q : Ω × (ℝ≥0 × E) ↦ ((q.2.1, q.1), q.2.2)) ⁻¹' ((Ioi s ×ˢ F) ×ˢ univ) =
      F ×ˢ (Ioi s ×ˢ univ) := by
    ext
    simp [and_comm]
  rw [hpre, Measure.setIntegral_compProd (𝓕.le s F hF) (measurableSet_Ioi.prod .univ)
    (key t).1.integrableOn, Measure.setIntegral_compProd (𝓕.le s F hF)
    (measurableSet_Ioi.prod .univ) (key t).2.1.integrableOn] at h₃
  have hd₁ := ((Measure.integrable_compProd_iff (key t).1.aestronglyMeasurable).1 (key t).1).1
  have hd₂ := ((Measure.integrable_compProd_iff (key t).2.1.aestronglyMeasurable).1 (key t).2.1).1
  have h₁ := (integral_sub (μ := P.restrict F) (hiN t).integrableOn
    (hiN s).integrableOn).symm.trans
    ((integral_congr_ae (ae_restrict_of_ae
      (hd₁.mono fun ω hω ↦ setIntegral_Ioc_prod_sub hst hω))).trans h₃)
  have h₂ := (integral_sub (μ := P.restrict F) (hiA t).integrableOn
    (hiA s).integrableOn).symm.trans
    (integral_congr_ae (ae_restrict_of_ae
      (hd₂.mono fun ω hω ↦ setIntegral_Ioc_prod_sub hst hω)))
  exact (integral_sub (hiN s).integrableOn (hiA s).integrableOn).trans
    ((sub_eq_sub_iff_sub_eq_sub.1 (h₁.trans h₂.symm)).symm.trans
      (integral_sub (hiN t).integrableOn (hiA t).integrableOn).symm)

/-- **The compensated pathwise integral of a real predictable integrand is a martingale**: if
`A` is a compensator of `N` in `𝓕` and `𝔼 ∫_{(0, t] × E} |H| dA < ∞` for every `t`, then
`t ↦ ∫_{(0, t] × E} H dN - ∫_{(0, t] × E} H dA` is a martingale. -/
theorem martingale_compensated_integral [SigmaFiniteFiltration P 𝓕] (h : IsCompensator P 𝓕 N A)
    {H : ℝ≥0 × Ω × E → ℝ} (hH : IsPredictableIntegrand 𝓕 H)
    (hint : ∀ t, ∫⁻ ω, ∫⁻ p in Ioc 0 t ×ˢ univ, ‖H (p.1, ω, p.2)‖ₑ
      ∂(A ω : Measure (ℝ≥0 × E)) ∂P < ∞) :
    Martingale (fun t ω ↦
      (∫ p in Ioc 0 t ×ˢ univ, H (p.1, ω, p.2) ∂(N ω : Measure (ℝ≥0 × E))) -
        ∫ p in Ioc 0 t ×ˢ univ, H (p.1, ω, p.2) ∂(A ω : Measure (ℝ≥0 × E))) 𝓕 P :=
  h.martingale_setIntegral_sub_setIntegral
    (isPredictableIntegrand_iff.1 hH).stronglyMeasurable hint

end TauCeti
