/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Probability.Process.Predictable
public import TauCeti.Probability.Process.Stieltjes.VectorMeasure
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import TauCeti.MeasureTheory.VectorMeasure.Random
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.Local.Dominated
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.StopIndicator
import TauCeti.Topology.Order.Cadlag

/-!
# Predictable integrals against martingales of integrable variation

Let `A` be a martingale with values in a Banach space `F`, whose paths are right-continuous and of
bounded variation, with `E[Var_{[⊥, t]}(A)] < ∞` for every `t`. Each path has a Stieltjes vector
measure `dA(ω)`. This file shows that for a bounded predictable process `K` with values in a normed
space `E` and a continuous bilinear map `B : E × F → G`, the pathwise integral
`∫_{(⊥, t]} B(K_s, dA_s)` has expectation zero, and is a martingale in `t`. No limit of elementary
integrals in probability or in `L²` is involved, and `A` need not have finite second moments.

The proof is a monotone class argument. For fixed `t`, the set function
`S ↦ E[dA {s ∈ (⊥, t] | (s, ω) ∈ S}]` is countably additive on the product σ-algebra, since the
variation of `A` on `[⊥, t]` is integrable. The martingale property of `A` says that it vanishes on
the predictable rectangles `(s, ∞) × D`, `D ∈ 𝓕_s`; hence it vanishes on every predictable set, and
the integral of a bounded predictable process for it vanishes too. The martingale property of the
integral follows by applying this to the process `1_{(s, ∞) × D} K`.

Predictability cannot be weakened to adaptedness: for a bounded real martingale `A` with jumps,
`∫ A dA` is not a martingale, since it differs from the martingale `∫ A_- dA` by the sum of the
squares of the jumps.

## Main statements

* `MeasureTheory.StronglyAdapted.martingale_iff_forall_integral_stieltjesMeasure_eq_zero`: an
  adapted process `A` as above is a martingale if and only if
  `E[dA {s ∈ (⊥, t] | (s, ω) ∈ S}] = 0` for every `t` and every predictable set `S`.
* `MeasureTheory.Martingale.integral_setIntegral_stieltjesMeasure_eq_zero`: if `A` is a martingale,
  then `E[∫_{(⊥, t]} B(H, dA)] = 0` for every bounded predictable `H`.
* `MeasureTheory.Martingale.martingale_setIntegral_stieltjesMeasure`: if `A` is a martingale, then
  `t ↦ ∫_{(⊥, t]} B(K, dA)` is a martingale for every bounded predictable `K`.
* `ProbabilityTheory.Locally.locally_martingale_setIntegral_stieltjesMeasure`: if `A` is a local
  martingale of locally integrable variation, then the integral is a local martingale.
* `MeasureTheory.StronglyAdapted.martingale_setIntegral_stieltjesMeasure_of_locally_martingale`: if
  `A` is a local martingale and its variation on every `[⊥, t]` is integrable, then the integral is
  a martingale.

The time index is a linear order with a bottom element, a second-countable order topology and
compact closed intervals. It may have gaps, as `ℕ` has. The filtration is σ-finite for the measure,
and is neither assumed complete nor right-continuous.

## References

* M. Émery, *Compensation de processus à variation finie non localement intégrables*, Séminaire de
  Probabilités XIV, Lecture Notes in Mathematics 784, 1980, pp. 152–160.
* S. He, J. Wang, J. Yan, *Semimartingale theory and stochastic calculus*, Science Press and CRC
  Press, 1992, Chapter VII.
-/

public section

open Filter Function ProbabilityTheory Set TauCeti
open scoped Topology

namespace MeasureTheory

section StopIndicator

variable {ι Ω F : Type*} [LinearOrder ι] [OrderBot ι] [NormedAddCommGroup F] {A : ι → Ω → F}
  {τ : Ω → WithTop ι} {ω : Ω}

/-- Stopping a path preserves bounded variation. -/
private theorem boundedVariationOn_stopIndicator (hv : BoundedVariationOn (A · ω) univ) :
    BoundedVariationOn (stopIndicator τ A · ω) univ :=
  prop_stopIndicator_of_prop (p := fun f ↦ BoundedVariationOn f univ)
    (by
      rw [BoundedVariationOn, eVariationOn.constant_on (subsingleton_of_forall_eq 0 (by simp))]
      exact ENNReal.zero_ne_top)
    (fun f u _ hf ↦ ((eVariationOn.comp_le_of_monotoneOn f (min · u)
      ((monotone_id.min monotone_const).monotoneOn _) (mapsTo_univ _ _)).trans_lt hf.lt_top).ne) hv

/-- Stopping a path preserves right continuity. -/
private theorem isRightContinuous_stopIndicator [TopologicalSpace ι] [OrderTopology ι]
    (hc : IsRightContinuous (A · ω)) : IsRightContinuous (stopIndicator τ A · ω) :=
  prop_stopIndicator_of_prop (p := IsRightContinuous) .const
    (fun _ _ _ hf ↦ hf.comp_monotone (monotone_id.min monotone_const)
      (continuous_id.min continuous_const).isRightContinuous) hc

end StopIndicator

variable {ι Ω E F G : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
  [TopologicalSpace ι] [OrderTopology ι] [CompactIccSpace ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G]
  {P : Measure Ω} {𝓕 : Filtration ι mΩ} {A : ι → Ω → F} {H K : ι → Ω → E} {C : ℝ}

omit [NormedSpace ℝ F] in
/-- The Stieltjes vector measures of the paths of `A`, restricted to `(⊥, t]`, form a random vector
measure. -/
private theorem stronglyMeasurable_restrict_apply (hA : StronglyAdapted 𝓕 A)
    (hv : ∀ ω, BoundedVariationOn (A · ω) univ) (hc : ∀ ω, IsRightContinuous (A · ω)) (t : ι)
    (s : Set ι) (_ : MeasurableSet s) :
    StronglyMeasurable fun ω ↦ (hv ω).stieltjesMeasure.restrict (Ioc ⊥ t) s :=
  (hA.stronglyMeasurable_restrict_Ioc_stieltjesMeasure_apply hv hc ⊥ t s).mono (𝓕.le t)

omit [NormedSpace ℝ F] in
/-- The total variation of the restriction to `(⊥, t]` of the Stieltjes vector measure of a path is
the value at `t` of the variation process. -/
private theorem variation_real_restrict_univ (hv : ∀ ω, BoundedVariationOn (A · ω) univ)
    (hc : ∀ ω, IsRightContinuous (A · ω)) (t : ι) (ω : Ω) :
    ((hv ω).stieltjesMeasure.restrict (Ioc ⊥ t)).variation.real univ =
      TauCeti.variationProcess A ⊥ t ω := by
  rw [VectorMeasure.variation_restrict measurableSet_Ioc, measureReal_restrict_apply .univ,
    univ_inter, (hv ω).variation_real_stieltjesMeasure_Ioc (hc ω) bot_le]

omit [NormedSpace ℝ F] in
private instance isFiniteMeasure_variation_restrict (hv : ∀ ω, BoundedVariationOn (A · ω) univ)
    (t : ι) (ω : Ω) :
    IsFiniteMeasure ((hv ω).stieltjesMeasure.restrict (Ioc ⊥ t)).variation := by
  rw [VectorMeasure.variation_restrict measurableSet_Ioc]
  infer_instance

omit [NormedSpace ℝ F] in
/-- The mass which `dA(ω)` gives to the section of `(i, ∞) × D`, up to time `t`. -/
private theorem restrict_preimage_Ioi_prod (hv : ∀ ω, BoundedVariationOn (A · ω) univ)
    (hc : ∀ ω, IsRightContinuous (A · ω)) (i t : ι) (D : Set Ω) (ω : Ω) :
    (hv ω).stieltjesMeasure.restrict (Ioc ⊥ t) ((fun s ↦ (s, ω)) ⁻¹' (Ioi i ×ˢ D)) =
      D.indicator (A t - A (min i t)) ω := by
  by_cases hω : ω ∈ D
  · have h : Ioi i ∩ Ioc ⊥ t = Ioc i t := by
      ext x
      simpa using fun h _ ↦ bot_le.trans_lt h
    rw [mk_preimage_prod_left hω, indicator_of_mem hω,
      VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Ioi, h, Pi.sub_apply]
    rcases le_total i t with hit | hti
    · rw [(hv ω).stieltjesMeasure_Ioc_of_isRightContinuous (hc ω) hit, min_eq_left hit]
    · rw [Ioc_eq_empty_of_le hti, VectorMeasure.empty, min_eq_right hti, sub_self]
  · rw [mk_preimage_prod_left_eq_empty hω, indicator_of_notMem hω, VectorMeasure.empty]

omit [NormedSpace ℝ F] in
/-- The total mass which `dA(ω)` gives to `(⊥, t]`. -/
private theorem restrict_univ_eq_sub (hv : ∀ ω, BoundedVariationOn (A · ω) univ)
    (hc : ∀ ω, IsRightContinuous (A · ω)) (t : ι) (ω : Ω) :
    (hv ω).stieltjesMeasure.restrict (Ioc ⊥ t) univ = (A t - A ⊥) ω := by
  rw [VectorMeasure.restrict_apply _ measurableSet_Ioc .univ, univ_inter,
    (hv ω).stieltjesMeasure_Ioc_of_isRightContinuous (hc ω) bot_le, Pi.sub_apply]

/-- If `A` is a martingale with right-continuous paths of bounded variation, such that the variation
of `A` on `[⊥, t]` is integrable, then `E[dA {s ∈ (⊥, t] | (s, ω) ∈ S}] = 0` for every predictable
set `S`. -/
theorem Martingale.integral_stieltjesMeasure_preimage_eq_zero [SigmaFiniteFiltration P 𝓕]
    (hA : Martingale A 𝓕 P) (hv : ∀ ω, BoundedVariationOn (A · ω) univ)
    (hc : ∀ ω, IsRightContinuous (A · ω)) {t : ι}
    (hint : Integrable (TauCeti.variationProcess A ⊥ t) P)
    {S : Set (ι × Ω)} (hS : MeasurableSet[𝓕.predictable] S) :
    ∫ ω, (hv ω).stieltjesMeasure.restrict (Ioc ⊥ t) ((fun s ↦ (s, ω)) ⁻¹' S) ∂P = 0 := by
  have hinc (i : ι) {D : Set Ω} (hD : MeasurableSet[𝓕 i] D) :
      ∫ ω in D, (A t - A (min i t)) ω ∂P = 0 := by
    rcases le_total i t with hit | hti
    · simp only [min_eq_left hit, Pi.sub_apply]
      rw [integral_sub (hA.integrable t).integrableOn (hA.integrable i).integrableOn,
        hA.setIntegral_eq hit hD, sub_self]
    · simp [min_eq_right hti]
  refine VectorMeasure.integral_preimage_prodMk_right_eq_zero_of_isPiSystem
    (stronglyMeasurable_restrict_apply hA.stronglyAdapted hv hc t) hint
    (ae_of_all _ fun ω ↦ (variation_real_restrict_univ hv hc t ω).le)
    𝓕.isPiSystem_predictable_generators (fun S hS ↦
      𝓕.predictable_le_prod _ (MeasurableSpace.measurableSet_generateFrom hS)) ?_ ?_ hS
  · rintro _ (⟨D, hD, rfl⟩ | ⟨i, D, hD, rfl⟩)
    · refine integral_eq_zero_of_ae (ae_of_all _ fun ω ↦ ?_)
      beta_reduce
      -- the measure `dA(ω)` is restricted to `(⊥, t]`, which does not contain `⊥`
      have hdisj : (fun s ↦ (s, ω)) ⁻¹' ({⊥} ×ˢ D) ∩ Ioc ⊥ t = ∅ :=
        disjoint_iff_inter_eq_empty.1 (disjoint_left.2 fun x hx hxt ↦ hxt.1.ne' hx.1)
      rw [VectorMeasure.restrict_apply _ measurableSet_Ioc (measurable_prodMk_right
        ((measurableSet_singleton _).prod (𝓕.le ⊥ _ hD))), hdisj, VectorMeasure.empty,
        Pi.zero_apply]
    · simp_rw [restrict_preimage_Ioi_prod hv hc i t]
      rw [integral_indicator (𝓕.le i _ hD), hinc i hD]
  · simp_rw [restrict_univ_eq_sub hv hc]
    simpa only [min_eq_left bot_le, setIntegral_univ] using hinc ⊥ MeasurableSet.univ

/-- **Characterization of martingales by predictable sets.** Let `A` be an adapted process with
right-continuous paths of bounded variation and integrable initial value, such that the variation
of `A` on `[⊥, t]` is integrable for every `t`. Then `A` is a martingale if and only if
`E[dA {s ∈ (⊥, t] | (s, ω) ∈ S}] = 0` for every `t` and every predictable set `S`. -/
theorem StronglyAdapted.martingale_iff_forall_integral_stieltjesMeasure_eq_zero
    [SigmaFiniteFiltration P 𝓕] (hA : StronglyAdapted 𝓕 A)
    (hv : ∀ ω, BoundedVariationOn (A · ω) univ) (hc : ∀ ω, IsRightContinuous (A · ω))
    (hint : ∀ t, Integrable (TauCeti.variationProcess A ⊥ t) P) (h_bot : Integrable (A ⊥) P) :
    Martingale A 𝓕 P ↔ ∀ t S, MeasurableSet[𝓕.predictable] S →
      ∫ ω, (hv ω).stieltjesMeasure.restrict (Ioc ⊥ t) ((fun s ↦ (s, ω)) ⁻¹' S) ∂P = 0 := by
  refine ⟨fun h t S hS ↦ h.integral_stieltjesMeasure_preimage_eq_zero hv hc (hint t) hS,
    fun h ↦ ?_⟩
  have hAi (t : ι) : Integrable (A t) P := by
    have h_sub : Integrable (A t - A ⊥) P := by
      refine (hint t).mono' (((hA t).mono (𝓕.le t)).sub
        ((hA ⊥).mono (𝓕.le ⊥))).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      rw [← restrict_univ_eq_sub hv hc, ← variation_real_restrict_univ hv hc]
      exact VectorMeasure.norm_measure_le_variation
    simpa using h_sub.add h_bot
  refine (hA.martingale_iff_setIntegral_eq hAi).2 fun s t hst D hD ↦ ?_
  have hD_zero := h t _ (measurableSet_predictable_Ioi_prod hD)
  simp_rw [restrict_preimage_Ioi_prod hv hc, min_eq_left hst] at hD_zero
  rw [integral_indicator (𝓕.le s D hD), integral_sub' (hAi t).integrableOn (hAi s).integrableOn,
    sub_eq_zero] at hD_zero
  exact hD_zero.symm

section Integral

variable [NormedSpace ℝ E] [NormedSpace ℝ G]

/-- The pathwise integrals `∫_{(⊥, t]} B(K, dA)` of a bounded progressive process are integrable, if
the variation of `A` on `[⊥, t]` is integrable. -/
theorem StronglyAdapted.integrable_setIntegral_stieltjesMeasure
    (hA : StronglyAdapted 𝓕 A) (hv : ∀ ω, BoundedVariationOn (A · ω) univ)
    (hc : ∀ ω, IsRightContinuous (A · ω)) {t : ι}
    (hint : Integrable (TauCeti.variationProcess A ⊥ t) P)
    (hK : StronglyMeasurable (uncurry K)) (hKC : ∀ s ω, ‖K s ω‖ ≤ C) (B : E →L[ℝ] F →L[ℝ] G) :
    Integrable (fun ω ↦ ∫ᵛ s in Ioc ⊥ t, K s ω ∂[B; (hv ω).stieltjesMeasure]) P :=
  hK.integrable_integral_randomVectorMeasure_prod_left
    (stronglyMeasurable_restrict_apply hA hv hc t) hint
    (ae_of_all _ fun ω ↦ (variation_real_restrict_univ hv hc t ω).le) (fun p ↦ hKC p.1 p.2) B

/-- Let `A` be an adapted process with right-continuous paths of bounded variation, such that the
variation of `A` on `[⊥, t]` is integrable and `E[dA {s ∈ (⊥, t] | (s, ω) ∈ S}] = 0` for every
predictable set `S`. Then `E[∫_{(⊥, t]} B(H, dA)] = 0` for every bounded predictable process `H`. -/
theorem StronglyAdapted.integral_setIntegral_stieltjesMeasure_eq_zero
    (hA : StronglyAdapted 𝓕 A) (hv : ∀ ω, BoundedVariationOn (A · ω) univ)
    (hc : ∀ ω, IsRightContinuous (A · ω)) {t : ι}
    (hint : Integrable (TauCeti.variationProcess A ⊥ t) P)
    (hzero : ∀ S, MeasurableSet[𝓕.predictable] S →
      ∫ ω, (hv ω).stieltjesMeasure.restrict (Ioc ⊥ t) ((fun s ↦ (s, ω)) ⁻¹' S) ∂P = 0)
    (hH : IsStronglyPredictable 𝓕 H) (hHC : ∀ s ω, ‖H s ω‖ ≤ C) (B : E →L[ℝ] F →L[ℝ] G) :
    ∫ ω, ∫ᵛ s in Ioc ⊥ t, H s ω ∂[B; (hv ω).stieltjesMeasure] ∂P = 0 :=
  VectorMeasure.integral_integral_prodMk_right_eq_zero
    (stronglyMeasurable_restrict_apply hA hv hc t) hint
    (ae_of_all _ fun ω ↦ (variation_real_restrict_univ hv hc t ω).le) 𝓕.predictable_le_prod
    hzero hH.stronglyMeasurable_uncurry (fun p ↦ hHC p.1 p.2) B

/-- If `A` is a martingale with right-continuous paths of bounded variation, such that the variation
of `A` on `[⊥, t]` is integrable, then `E[∫_{(⊥, t]} B(H, dA)] = 0` for every bounded predictable
process `H`. -/
theorem Martingale.integral_setIntegral_stieltjesMeasure_eq_zero [SigmaFiniteFiltration P 𝓕]
    (hA : Martingale A 𝓕 P) (hv : ∀ ω, BoundedVariationOn (A · ω) univ)
    (hc : ∀ ω, IsRightContinuous (A · ω)) {t : ι}
    (hint : Integrable (TauCeti.variationProcess A ⊥ t) P)
    (hH : IsStronglyPredictable 𝓕 H) (hHC : ∀ s ω, ‖H s ω‖ ≤ C) (B : E →L[ℝ] F →L[ℝ] G) :
    ∫ ω, ∫ᵛ s in Ioc ⊥ t, H s ω ∂[B; (hv ω).stieltjesMeasure] ∂P = 0 :=
  hA.stronglyAdapted.integral_setIntegral_stieltjesMeasure_eq_zero hv hc hint
    (fun _ ↦ hA.integral_stieltjesMeasure_preimage_eq_zero hv hc hint) hH hHC B

/-- For `s ≤ t`, the increment from `s` to `t` of the integral process of `K` on the event `D` is
the integral over `(⊥, t]` of the process `1_{(s, ∞) × D} K`. -/
private theorem setIntegral_indicator_Ioi_prod (hv : ∀ ω, BoundedVariationOn (A · ω) univ)
    (hKi : ∀ ω, (hv ω).stieltjesMeasure.Integrable (K · ω)) (B : E →L[ℝ] F →L[ℝ] G) {s t : ι}
    (hst : s ≤ t) (D : Set Ω) (ω : Ω) :
    ∫ᵛ r in Ioc ⊥ t, (Ioi s ×ˢ D).indicator (uncurry K) (r, ω) ∂[B; (hv ω).stieltjesMeasure] =
      D.indicator (fun ω ↦ ∫ᵛ r in Ioc ⊥ t, K r ω ∂[B; (hv ω).stieltjesMeasure]) ω -
        D.indicator (fun ω ↦ ∫ᵛ r in Ioc ⊥ s, K r ω ∂[B; (hv ω).stieltjesMeasure]) ω := by
  by_cases hω : ω ∈ D
  · have h (r : ι) :
        (Ioi s ×ˢ D).indicator (uncurry K) (r, ω) = (Ioi s).indicator (K · ω) r := by
      by_cases hr : r ∈ Ioi s <;> simp_all
    have hdisj : Disjoint (Ioc ⊥ s) (Ioc s t) := Ioc_disjoint_Ioc_of_le le_rfl
    have hinter : Ioc ⊥ t ∩ Ioi s = Ioc s t := by
      ext x
      simp
    simp_rw [h]
    rw [VectorMeasure.setIntegral_indicator measurableSet_Ioc measurableSet_Ioi, hinter,
      indicator_of_mem hω, indicator_of_mem hω, ← Ioc_union_Ioc_eq_Ioc bot_le hst,
      VectorMeasure.setIntegral_union hdisj measurableSet_Ioc measurableSet_Ioc
        (hKi ω).integrableOn (hKi ω).integrableOn, add_sub_cancel_left]
  · simp [hω]

/-- **Martingale property of Stieltjes integrals.** Let `A` be an adapted process with
right-continuous paths of bounded variation, such that for every `t` the variation of `A` on
`[⊥, t]` is integrable and `E[dA {s ∈ (⊥, t] | (s, ω) ∈ S}] = 0` for every predictable set `S`. Then
`t ↦ ∫_{(⊥, t]} B(K, dA)` is a martingale for every bounded predictable process `K`. -/
theorem StronglyAdapted.martingale_setIntegral_stieltjesMeasure [SigmaFiniteFiltration P 𝓕]
    (hA : StronglyAdapted 𝓕 A) (hv : ∀ ω, BoundedVariationOn (A · ω) univ)
    (hc : ∀ ω, IsRightContinuous (A · ω))
    (hint : ∀ t, Integrable (TauCeti.variationProcess A ⊥ t) P)
    (hzero : ∀ t S, MeasurableSet[𝓕.predictable] S →
      ∫ ω, (hv ω).stieltjesMeasure.restrict (Ioc ⊥ t) ((fun s ↦ (s, ω)) ⁻¹' S) ∂P = 0)
    (hK : IsStronglyPredictable 𝓕 K) (hKC : ∀ s ω, ‖K s ω‖ ≤ C) (B : E →L[ℝ] F →L[ℝ] G) :
    Martingale (fun t ω ↦ ∫ᵛ s in Ioc ⊥ t, K s ω ∂[B; (hv ω).stieltjesMeasure]) 𝓕 P := by
  by_cases hG : CompleteSpace G; swap
  · simp_rw [VectorMeasure.integral_of_not_completeSpace hG]
    exact martingale_zero G 𝓕 P
  have hKi (ω : Ω) : (hv ω).stieltjesMeasure.Integrable (K · ω) :=
    .of_bound hK.stronglyMeasurable_path.aestronglyMeasurable C (ae_of_all _ fun s ↦ hKC s ω)
  have hXi (t : ι) := hA.integrable_setIntegral_stieltjesMeasure hv hc (hint t)
    (hK.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod) hKC B
  refine ((hK.isStronglyProgressive.stronglyAdapted_setIntegral_stieltjesMeasure hA hv hc ⊥
    (fun ω t ↦ (hKi ω).integrableOn) B).martingale_iff_setIntegral_eq hXi).2 fun s t hst D hD ↦ ?_
  -- the difference of the two sides is the expectation of the integral of `1_{(s, ∞) × D} K`
  have hD' := 𝓕.le s D hD
  have h := hA.integral_setIntegral_stieltjesMeasure_eq_zero hv hc (hint t) (hzero t)
    (hK.indicator (measurableSet_predictable_Ioi_prod hD)) (C := C)
    (fun r ω ↦ (norm_indicator_le_norm_self _ _).trans (hKC r ω)) B
  simp only [curry_apply, setIntegral_indicator_Ioi_prod hv hKi B hst D] at h
  rw [integral_sub ((hXi t).indicator hD') ((hXi s).indicator hD'), integral_indicator hD',
    integral_indicator hD', sub_eq_zero] at h
  exact h.symm

/-- **Predictable integrals against a martingale of integrable variation are martingales.** Let `A`
be a martingale with right-continuous paths of bounded variation, such that the variation of `A` on
`[⊥, t]` is integrable for every `t`. Then `t ↦ ∫_{(⊥, t]} B(K, dA)` is a martingale for every
bounded predictable process `K`. -/
theorem Martingale.martingale_setIntegral_stieltjesMeasure [SigmaFiniteFiltration P 𝓕]
    (hA : Martingale A 𝓕 P) (hv : ∀ ω, BoundedVariationOn (A · ω) univ)
    (hc : ∀ ω, IsRightContinuous (A · ω))
    (hint : ∀ t, Integrable (TauCeti.variationProcess A ⊥ t) P)
    (hK : IsStronglyPredictable 𝓕 K) (hKC : ∀ s ω, ‖K s ω‖ ≤ C) (B : E →L[ℝ] F →L[ℝ] G) :
    Martingale (fun t ω ↦ ∫ᵛ s in Ioc ⊥ t, K s ω ∂[B; (hv ω).stieltjesMeasure]) 𝓕 P :=
  hA.stronglyAdapted.martingale_setIntegral_stieltjesMeasure hv hc hint
    (fun t _ ↦ hA.integral_stieltjesMeasure_preimage_eq_zero hv hc (hint t)) hK hKC B

/-! ### Local martingales -/

/-- **Stopping a Stieltjes integral.** Stopping the integral process `t ↦ ∫_{(⊥, t]} B(K, dA)` at
`τ`, and restricting it to the event `{τ > ⊥}`, amounts to doing so with the integrator `A`. -/
theorem stopIndicator_setIntegral_stieltjesMeasure (hv : ∀ ω, BoundedVariationOn (A · ω) univ)
    (hc : ∀ ω, IsRightContinuous (A · ω)) (τ : Ω → WithTop ι)
    (hvτ : ∀ ω, BoundedVariationOn (stopIndicator τ A · ω) univ) (K : ι → Ω → E)
    (B : E →L[ℝ] F →L[ℝ] G) :
    stopIndicator τ (fun t ω ↦ ∫ᵛ s in Ioc ⊥ t, K s ω ∂[B; (hv ω).stieltjesMeasure]) =
      fun t ω ↦ ∫ᵛ s in Ioc ⊥ t, K s ω ∂[B; (hvτ ω).stieltjesMeasure] := by
  ext t ω
  rcases eq_bot_or_bot_lt (τ ω) with hbot | hbot
  · -- the stopped path is `0`
    rw [stopIndicator_apply_of_eq_bot hbot,
      (hvτ ω).restrict_Ioc_stieltjesMeasure_of_eq_comp_min (hvτ ω)
        (isRightContinuous_stopIndicator (hc ω)) (c := ⊥)
        fun x ↦ by simp only [stopIndicator_apply_of_eq_bot hbot]]
    simp
  rw [stopIndicator_apply, ite_eq_left hbot]
  induction hτ : τ ω with
  | top =>
    have h : (stopIndicator τ A · ω) = (A · ω) :=
      funext fun x ↦ stopIndicator_apply_of_le hbot (by simp [hτ])
    simp [h]
  | coe c =>
    have hmin (x : ι) : (min (x : WithTop ι) c).untopA = min x c := by
      rcases le_total x c with h | h <;> simp [h]
    rw [hmin, (hv ω).restrict_Ioc_stieltjesMeasure_of_eq_comp_min (hvτ ω) (hc ω) (c := c)
      fun x ↦ by rw [stopIndicator_apply, ite_eq_left hbot, hτ, hmin]]

/-- **Predictable integrals against a local martingale of locally integrable variation are local
martingales.** Let `A` have right-continuous paths of bounded variation, and suppose that along a
localizing sequence `τ n` the processes `1_{τ n > ⊥} A^{τ n}` are martingales whose variations on
the intervals `[⊥, t]` are integrable. Then `t ↦ ∫_{(⊥, t]} B(K, dA)` is a local martingale for
every bounded predictable process `K`. -/
theorem _root_.ProbabilityTheory.Locally.locally_martingale_setIntegral_stieltjesMeasure
    [SigmaFiniteFiltration P 𝓕]
    (hA : Locally (fun Y ↦ Martingale Y 𝓕 P ∧
      ∀ t, Integrable (TauCeti.variationProcess Y ⊥ t) P) 𝓕 A P)
    (hv : ∀ ω, BoundedVariationOn (A · ω) univ) (hc : ∀ ω, IsRightContinuous (A · ω))
    (hK : IsStronglyPredictable 𝓕 K) (hKC : ∀ s ω, ‖K s ω‖ ≤ C) (B : E →L[ℝ] F →L[ℝ] G) :
    Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕
      (fun t ω ↦ ∫ᵛ s in Ioc ⊥ t, K s ω ∂[B; (hv ω).stieltjesMeasure]) P := by
  obtain ⟨τ, hτ, hAτ⟩ := locally_iff_stopIndicator.1 hA
  refine locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ ?_⟩
  have hvτ (ω : Ω) := boundedVariationOn_stopIndicator (τ := τ n) (hv ω)
  rw [stopIndicator_setIntegral_stieltjesMeasure hv hc (τ n) hvτ]
  exact (hAτ n).1.martingale_setIntegral_stieltjesMeasure hvτ
    (fun ω ↦ isRightContinuous_stopIndicator (hc ω)) (hAτ n).2 hK hKC B

/-- **Predictable integrals against a local martingale of integrable variation are martingales.**
Let `A` be an adapted local martingale with right-continuous paths of bounded variation, such that
the variation of `A` on `[⊥, t]` is integrable for every `t`. Then `t ↦ ∫_{(⊥, t]} B(K, dA)` is a
martingale, and not only a local martingale, for every bounded predictable process `K`. The initial
value of `A` need not be integrable. -/
theorem StronglyAdapted.martingale_setIntegral_stieltjesMeasure_of_locally_martingale
    [SigmaFiniteFiltration P 𝓕] (hA : StronglyAdapted 𝓕 A)
    (hA_loc : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 A P)
    (hv : ∀ ω, BoundedVariationOn (A · ω) univ) (hc : ∀ ω, IsRightContinuous (A · ω))
    (hint : ∀ t, Integrable (TauCeti.variationProcess A ⊥ t) P)
    (hK : IsStronglyPredictable 𝓕 K) (hKC : ∀ s ω, ‖K s ω‖ ≤ C) (B : E →L[ℝ] F →L[ℝ] G) :
    Martingale (fun t ω ↦ ∫ᵛ s in Ioc ⊥ t, K s ω ∂[B; (hv ω).stieltjesMeasure]) 𝓕 P := by
  by_cases hG : CompleteSpace G; swap
  · simp_rw [VectorMeasure.integral_of_not_completeSpace hG]
    exact martingale_zero G 𝓕 P
  -- the stopped processes also have integrable variation
  have hA_loc' : Locally (fun Y ↦ Martingale Y 𝓕 P ∧
      ∀ t, Integrable (TauCeti.variationProcess Y ⊥ t) P) 𝓕 A P := by
    obtain ⟨τ, hτ, hAτ⟩ := locally_iff_stopIndicator.1 hA_loc
    refine locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ ⟨hAτ n, fun t ↦ (hint t).mono'
      (((hAτ n).stronglyAdapted.variationProcess fun ω ↦ isRightContinuous_stopIndicator (hc ω)) t
        |>.mono (𝓕.le t)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)⟩⟩
    rw [variationProcess_stopIndicator, stopIndicator_apply,
      Real.norm_of_nonneg (by split_ifs <;> simp [variationProcess_nonneg bot_le])]
    split_ifs
    · exact (hv ω).locallyBoundedVariationOn.monotone_variationProcess ⊥
        ((WithTop.untopA_le_iff (min_lt_of_left_lt (WithTop.coe_lt_top t)).ne).2 (min_le_left _ _))
    · exact variationProcess_nonneg bot_le
  have hX := hA_loc'.locally_martingale_setIntegral_stieltjesMeasure hv hc hK hKC B
  refine StronglyAdapted.martingale_of_locally_martingale_of_dominated
    (hK.isStronglyProgressive.stronglyAdapted_setIntegral_stieltjesMeasure hA hv hc ⊥ (fun ω t ↦
      VectorMeasure.Integrable.integrableOn (.of_bound
        hK.stronglyMeasurable_path.aestronglyMeasurable C (ae_of_all _ fun s ↦ hKC s ω))) B) hX
    fun t ↦ ⟨_, (hint t).const_mul (|C| * ‖B‖), ae_of_all _ fun ω s hst ↦ ?_⟩
  refine (VectorMeasure.norm_integral_le_of_norm_le_const
    (ae_of_all _ fun r ↦ (hKC r ω).trans (le_abs_self C))).trans ?_
  rw [variation_real_restrict_univ hv hc]
  gcongr
  exact (hv ω).locallyBoundedVariationOn.monotone_variationProcess ⊥ hst

/-- Let `A` be an adapted local martingale with right-continuous paths of bounded variation, such
that the variation of `A` on `[⊥, t]` is integrable for every `t`. Then `E[∫_{(⊥, t]} B(H, dA)] = 0`
for every bounded predictable process `H`. -/
theorem StronglyAdapted.integral_setIntegral_stieltjesMeasure_eq_zero_of_locally_martingale
    [SigmaFiniteFiltration P 𝓕] (hA : StronglyAdapted 𝓕 A)
    (hA_loc : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 A P)
    (hv : ∀ ω, BoundedVariationOn (A · ω) univ) (hc : ∀ ω, IsRightContinuous (A · ω))
    (hint : ∀ t, Integrable (TauCeti.variationProcess A ⊥ t) P)
    (hH : IsStronglyPredictable 𝓕 H) (hHC : ∀ s ω, ‖H s ω‖ ≤ C) (B : E →L[ℝ] F →L[ℝ] G) (t : ι) :
    ∫ ω, ∫ᵛ s in Ioc ⊥ t, H s ω ∂[B; (hv ω).stieltjesMeasure] ∂P = 0 := by
  by_cases hG : CompleteSpace G; swap
  · simp [VectorMeasure.integral_of_not_completeSpace hG]
  have h := (hA.martingale_setIntegral_stieltjesMeasure_of_locally_martingale hA_loc hv hc hint hH
    hHC B).setIntegral_eq (bot_le : ⊥ ≤ t) MeasurableSet.univ
  simpa [setIntegral_univ] using h.symm

end Integral

end MeasureTheory
