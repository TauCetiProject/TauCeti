/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation.Gaps
public import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon
public import TauCeti.Probability.Process.StopIndicator
public import TauCeti.Probability.Process.Variation
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Probability.Process.Adapted
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import TauCeti.MeasureTheory.Function.BoundedVariation
import TauCeti.MeasureTheory.VectorMeasure.Random
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.Order.Cadlag

/-!
# Stieltjes vector measures of the paths of processes

For strongly adapted processes valued in a complete normed group with BV paths on a finite
horizon, fixed-set evaluations of the finite-horizon Stieltjes vector measure
`BoundedVariationOn.vectorMeasureIcc` are strongly measurable at the horizon. The time order may
have gaps, as in `ℕ`. This supplies finite-variation integrators without assuming that the original
path is increasing or globally BV. The open initial endpoint excludes an initial atom.

For continuous real paths, the predictable variation parts from
`MeasureTheory.StronglyAdapted.exists_stieltjesFunction_sub_stieltjesFunction` identify it with
the difference of the parts' restricted Stieltjes measures via
`BoundedVariationOn.vectorMeasureIcc_eq_toSignedMeasure_sub`.

For a process with right-continuous paths on a time index with a bottom element, possibly with gaps,
the Stieltjes vector measures of the paths of finite total variation form a random vector measure,
dominated by the Stieltjes measures of the variation process
(`MeasureTheory.exists_randomVectorMeasure_eq_stieltjesMeasure`).

On a time index which may have gaps, as `ℕ`, let the paths be right-continuous. The integrals over
`(a, t]` are taken against the Stieltjes vector measure of the path stopped at `t`, that is of
`s ↦ X (min s t) ω`. This only requires the stopped path to have bounded variation, which holds on
an index with a bottom element as soon as the path has locally bounded variation
(`LocallyBoundedVariationOn.boundedVariationOn_comp_min`). If the whole path has bounded variation,
its own Stieltjes measure has the same restriction to `(a, t]`
(`BoundedVariationOn.restrict_Ioc_stieltjesMeasure_of_eq_comp_min`). The restriction to `(a, t]` is
measurable at time `t`, and so are the integrals over `(a, t]` of strongly progressive processes:
the integral process is strongly adapted
(`MeasureTheory.IsStronglyProgressive.stronglyAdapted_setIntegral_stieltjesMeasure`). The integrals
of a bounded process are integrable if the variation of the path on `[a, t]` is
(`MeasureTheory.StronglyAdapted.integrable_setIntegral_stieltjesMeasure`). Stopping the integral
process at a random time amounts to stopping the integrator
(`MeasureTheory.stopIndicator_setIntegral_stieltjesMeasure`).
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal

namespace MeasureTheory.StronglyAdapted

variable {Ω : Type*} {m : MeasurableSpace Ω}
  {R : Type*} [LinearOrder R] [TopologicalSpace R] [OrderTopology R]
  [CompactIccSpace R] [MeasurableSpace R] [BorelSpace R]
  [SecondCountableTopology R]
  {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
  {ℱ : Filtration R m} {X : R → Ω → E} {a b : R}

/-- Every fixed-set evaluation of the finite-horizon Stieltjes vector measure of a strongly
adapted process with BV paths on that horizon is strongly measurable at the horizon.
No moments or path regularity outside the horizon are required. -/
theorem stronglyMeasurable_vectorMeasureIcc_apply (hX : StronglyAdapted ℱ X)
    (hab : a ≤ b)
    (hv : ∀ ω, BoundedVariationOn (fun t => X t ω) (Icc a b)) (s : Set R) :
    StronglyMeasurable[ℱ b] (fun ω => (hv ω).vectorMeasureIcc hab s) := by
  let : MeasurableSpace Ω := ℱ b
  exact BoundedVariationOn.stronglyMeasurable_vectorMeasureIcc_apply hab
    (fun _ ht => hX.stronglyMeasurable_le ht.2) hv s

/-- Every fixed-set evaluation of the finite-horizon Stieltjes vector measure of an
adapted process in a second-countable Borel space with BV paths on that horizon is measurable
at the horizon. No moments or path regularity outside the horizon are required. -/
theorem _root_.MeasureTheory.Adapted.measurable_vectorMeasureIcc_apply
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hX : Adapted ℱ X) (hab : a ≤ b)
    (hv : ∀ ω, BoundedVariationOn (fun t => X t ω) (Icc a b)) (s : Set R) :
    Measurable[ℱ b] (fun ω => (hv ω).vectorMeasureIcc hab s) := by
  let : MeasurableSpace Ω := ℱ b
  exact BoundedVariationOn.measurable_vectorMeasureIcc_apply hab
    (fun _ ht => hX.measurable_le ht.2) hv s

end MeasureTheory.StronglyAdapted

/-! ### Paths of finite total variation -/

namespace MeasureTheory

variable {ι Ω F : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
  [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι]
  [MeasurableSpace ι] [BorelSpace ι] [NormedAddCommGroup F] [CompleteSpace F] {A : ι → Ω → F}

/-- **The Stieltjes vector measures of the paths of a process.** Let `A` be a process with strongly
measurable values and right-continuous paths, on a time index which may have gaps. There is a random
vector measure `μ` such that, for every `ω` for which the path of `A` has finite total variation,
`μ ω` is the Stieltjes vector measure of that path. For these `ω`, the mass of `(a, b]` is
`A b ω - A a ω`, and `μ ω` is dominated by the Stieltjes measure of the path of the variation
process of `A`. -/
theorem exists_randomVectorMeasure_eq_stieltjesMeasure
    (hA : ∀ t, StronglyMeasurable (A t)) (hA_rc : ∀ ω, IsRightContinuous (A · ω)) :
    ∃ μ : Ω → VectorMeasure ι F, (∀ s, StronglyMeasurable fun ω ↦ μ ω s) ∧
      ∀ ω (h : BoundedVariationOn (A · ω) univ),
        μ ω = h.stieltjesMeasure ∧
        (∀ a b, a ≤ b → μ ω (Ioc a b) = A b ω - A a ω) ∧
        ∀ s, ‖μ ω s‖ₑ ≤ stieltjesMeasureOfMono (variationProcess A ⊥ · ω) s := by
  classical
  let μ (ω : Ω) : VectorMeasure ι F :=
    if h : BoundedVariationOn (A · ω) univ then h.stieltjesMeasure else 0
  have hμ {ω : Ω} (h : BoundedVariationOn (A · ω) univ) : μ ω = h.stieltjesMeasure := dite_eq_left h
  have hμ_Ioc {ω : Ω} (h : BoundedVariationOn (A · ω) univ) {a b : ι} (hab : a ≤ b) :
      μ ω (Ioc a b) = A b ω - A a ω := by
    rw [hμ h, h.stieltjesMeasure_Ioc_of_isRightContinuous (hA_rc ω) hab]
  -- the total variation is measurable, so it suffices to evaluate the measures where it is finite
  have hN : MeasurableSet {ω | BoundedVariationOn (A · ω) univ} :=
    ((measurable_eVariationOn_of_isRightContinuousOn (s := univ) (fun t _ ↦ hA t)
      fun ω ↦ (hA_rc ω).isRightContinuousOn) (measurableSet_singleton ∞)).compl
  have hμ_Iic (b : ι) : StronglyMeasurable fun ω ↦ μ ω (Iic b) := by
    convert ((hA b).sub (hA ⊥)).indicator hN using 1
    ext ω
    by_cases h : BoundedVariationOn (A · ω) univ
    · rw [indicator_of_mem h, ← Icc_bot, ← insert_left_Ioc bot_le, insert_eq,
        VectorMeasure.of_union (by simp) (measurableSet_singleton ⊥) measurableSet_Ioc,
        hμ_Ioc h bot_le, hμ h, h.stieltjesMeasure_singleton_of_isBot isBot_bot,
        (hA_rc ω).rightLim_eq]
      simp
    · rw [indicator_of_notMem h]
      simp [μ, h]
  refine ⟨μ, VectorMeasure.stronglyMeasurable_apply_of_isPiSystem μ
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ι)) isPiSystem_Iic ?_ ?_,
    fun ω h ↦ ⟨hμ h, fun a b hab ↦ hμ_Ioc h hab, fun s ↦ ?_⟩⟩
  · obtain ⟨u, hu_mono, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
    have h_univ : ⋃ n, Iic (u n) = univ := iUnion_eq_univ_iff.2 fun x ↦
      (hu.eventually_ge_atTop x).exists
    refine stronglyMeasurable_of_tendsto atTop (fun n ↦ hμ_Iic (u n))
      (tendsto_pi_nhds.2 fun ω ↦ ?_)
    rw [← h_univ]
    exact (μ ω).tendsto_vectorMeasure_iUnion_atTop_nat (monotone_Iic.comp hu_mono)
      fun n ↦ measurableSet_Iic
  · rintro _ ⟨b, rfl⟩
    exact hμ_Iic b
  · rw [hμ h]
    refine (VectorMeasure.eNorm_measure_le_variation _ _).trans_eq ?_
    simp only [h.variation_stieltjesMeasure_of_isRightContinuous (hA_rc ω) ⊥,
      variationProcess_apply]

end MeasureTheory

/-! ### Time indices with gaps -/

section Gaps

variable {ι Ω E F G : Type*} {m : MeasurableSpace Ω} [LinearOrder ι] [TopologicalSpace ι]
  [OrderTopology ι] [CompactIccSpace ι] [SecondCountableTopology ι] [MeasurableSpace ι]
  [BorelSpace ι] [NormedAddCommGroup E] [NormedAddCommGroup F] [CompleteSpace F]
  [NormedAddCommGroup G] {ℱ : Filtration ι m} {X : ι → Ω → F} {K : ι → Ω → E} {a t : ι}

namespace BoundedVariationOn

variable {ω : Ω}

/-- The variation on `(a, t]` of the Stieltjes vector measure of a right-continuous path stopped at
`t` is the increment from `a` to `t` of the variation process. -/
theorem variation_real_stieltjesMeasure_Ioc
    (hv : BoundedVariationOn (fun s ↦ X (min s t) ω) univ) (hc : IsRightContinuous (X · ω))
    (hat : a ≤ t) :
    hv.stieltjesMeasure.variation.real (Ioc a t) = TauCeti.variationProcess X a t ω := by
  have h : EqOn (fun s ↦ X (min s t) ω) (X · ω) (Icc a t) := fun s hs ↦ by
    simp only [min_eq_left hs.2]
  rw [measureReal_def, hv.variation_stieltjesMeasure_Ioc_of_isRightContinuous (hc.comp_min_const t),
    TauCeti.variationProcess_of_le hat, eVariationOn.congr h]

/-- The total variation of the restriction to `(a, t]` of the Stieltjes vector measure of a
right-continuous path stopped at `t` is the value at `t` of the variation process from `a`. -/
theorem variation_real_restrict_Ioc_stieltjesMeasure_univ
    (hv : BoundedVariationOn (fun s ↦ X (min s t) ω) univ) (hc : IsRightContinuous (X · ω))
    (hat : a ≤ t) :
    (hv.stieltjesMeasure.restrict (Ioc a t)).variation.real univ =
      TauCeti.variationProcess X a t ω := by
  rw [VectorMeasure.variation_restrict measurableSet_Ioc, measureReal_restrict_apply .univ,
    univ_inter, hv.variation_real_stieltjesMeasure_Ioc hc hat]

/-- The masses which the Stieltjes vector measure of a right-continuous path stopped at `t` gives to
subsets of `(a, t]` are bounded in norm by the value at `t` of the variation process from `a`. -/
theorem norm_restrict_Ioc_stieltjesMeasure_apply_le
    (hv : BoundedVariationOn (fun s ↦ X (min s t) ω) univ) (hc : IsRightContinuous (X · ω))
    (hat : a ≤ t) (s : Set ι) :
    ‖hv.stieltjesMeasure.restrict (Ioc a t) s‖ ≤ TauCeti.variationProcess X a t ω := by
  rw [← hv.variation_real_restrict_Ioc_stieltjesMeasure_univ hc hat]
  exact (VectorMeasure.norm_measure_le_variation (measure_ne_top _ _)).trans
    (measureReal_mono (subset_univ s))

end BoundedVariationOn

namespace MeasureTheory

/-- The masses which the Stieltjes vector measures of the paths stopped at `t` of a strongly adapted
process, with right-continuous paths, give to subsets of `(a, t]` are strongly measurable at
time `t`. -/
theorem StronglyAdapted.stronglyMeasurable_restrict_Ioc_stieltjesMeasure_apply
    (hX : StronglyAdapted ℱ X) (hv : ∀ ω, BoundedVariationOn (fun s ↦ X (min s t) ω) univ)
    (hc : ∀ ω, IsRightContinuous (X · ω)) (a : ι) (s : Set ι) :
    StronglyMeasurable[ℱ t] fun ω ↦ (hv ω).stieltjesMeasure.restrict (Ioc a t) s := by
  let : MeasurableSpace Ω := ℱ t
  have hIoc (u v : ι) : StronglyMeasurable fun ω ↦ (hv ω).stieltjesMeasure (Ioc u v) := by
    rcases le_total u v with huv | huv
    · simp_rw [fun ω ↦ (hv ω).stieltjesMeasure_Ioc_of_isRightContinuous
        ((hc ω).comp_min_const t) huv]
      exact (hX.stronglyMeasurable_le (min_le_right v t)).sub
        (hX.stronglyMeasurable_le (min_le_right u t))
    · simp [Ioc_eq_empty_of_le huv, stronglyMeasurable_const]
  refine VectorMeasure.stronglyMeasurable_apply_of_isPiSystem _
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioc ι)) (isPiSystem_Ioc id id) ?_ ?_ s
  · simp_rw [VectorMeasure.restrict_apply _ measurableSet_Ioc MeasurableSet.univ, univ_inter]
    exact hIoc a t
  · rintro _ ⟨u, v, -, rfl⟩
    simp_rw [VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Ioc, Ioc_inter_Ioc]
    exact hIoc _ _

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

/-- **Adaptedness of the Stieltjes integral process.** Let `X` be strongly adapted with
right-continuous paths which have bounded variation once stopped at any time, and `K` strongly
progressive with paths integrable against those of `X`. Then the process
`t ↦ ∫ᵛ s in Ioc a t, K s ω ∂[B; dX(ω)]` is strongly adapted. -/
theorem IsStronglyProgressive.stronglyAdapted_setIntegral_stieltjesMeasure
    (hK : IsStronglyProgressive ℱ K) (hX : StronglyAdapted ℱ X)
    (hv : ∀ ω t, BoundedVariationOn (fun s ↦ X (min s t) ω) univ)
    (hc : ∀ ω, IsRightContinuous (X · ω)) (a : ι)
    (hKi : ∀ ω t, (hv ω t).stieltjesMeasure.IntegrableOn (K · ω) (Ioc a t))
    (B : E →L[ℝ] F →L[ℝ] G) :
    StronglyAdapted ℱ fun t ω ↦ ∫ᵛ s in Ioc a t, K s ω ∂[B; (hv ω t).stieltjesMeasure] := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  -- on `(a, t]`, the process `K` is equal to `s ↦ K (min s t)`, which is measurable at time `t`
  have hW : StronglyMeasurable fun p : ι × Ω ↦ K (min p.1 t) p.2 :=
    (hK t).comp_measurable (((measurable_fst.min measurable_const).subtype_mk
      (h := fun p ↦ min_le_right p.1 t)).prodMk measurable_snd)
  have hEq (ω : Ω) : EqOn (K · ω) (fun s ↦ K (min s t) ω) (Ioc a t) := fun s hs ↦ by
    simp only [min_eq_left hs.2]
  beta_reduce
  rw [funext fun ω ↦ VectorMeasure.setIntegral_congr_fun (B := B)
    (μ := (hv ω t).stieltjesMeasure) (hEq ω)]
  refine hW.integral_randomVectorMeasure_prod_left (fun s _ ↦
    hX.stronglyMeasurable_restrict_Ioc_stieltjesMeasure_apply (hv · t) hc a s) (fun ω ↦ ?_) B
  refine (hKi ω t).congr ?_
  rw [VectorMeasure.variation_restrict measurableSet_Ioc]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hEq ω hs

/-- The pathwise integrals `∫_{(a, t]} B(K, dX)` of a bounded jointly strongly measurable process
`K` are integrable, if `X` is adapted with right-continuous paths which have bounded variation once
stopped at `t`, and the variation of `X` on `[a, t]` is integrable. The process `K` need not be
adapted. -/
theorem StronglyAdapted.integrable_setIntegral_stieltjesMeasure {P : Measure Ω} {C : ℝ}
    (hX : StronglyAdapted ℱ X) (hv : ∀ ω, BoundedVariationOn (fun s ↦ X (min s t) ω) univ)
    (hc : ∀ ω, IsRightContinuous (X · ω))
    (hint : Integrable (TauCeti.variationProcess X a t) P)
    (hK : StronglyMeasurable (Function.uncurry K)) (hKC : ∀ s ω, ‖K s ω‖ ≤ C)
    (B : E →L[ℝ] F →L[ℝ] G) :
    Integrable (fun ω ↦ ∫ᵛ s in Ioc a t, K s ω ∂[B; (hv ω).stieltjesMeasure]) P := by
  rcases le_total a t with hat | hta
  · exact hK.integrable_integral_randomVectorMeasure_prod_left (fun s _ ↦
      (hX.stronglyMeasurable_restrict_Ioc_stieltjesMeasure_apply hv hc a s).mono (ℱ.le t)) hint
      (ae_of_all _ fun ω ↦
        ((hv ω).variation_real_restrict_Ioc_stieltjesMeasure_univ (hc ω) hat).le)
      (fun p ↦ hKC p.1 p.2) B
  · simp [Ioc_eq_empty_of_le hta]

/-- **Stopping a Stieltjes integral.** Stopping the integral process `t ↦ ∫_{(⊥, t]} B(K, dX)` at
`τ`, and restricting it to the event `{τ > ⊥}`, amounts to doing so with the integrator `X`. The
paths of the stopped integrator have bounded variation once stopped at any time by
`LocallyBoundedVariationOn.stopIndicator`. -/
theorem stopIndicator_setIntegral_stieltjesMeasure [OrderBot ι]
    (hv : ∀ ω, LocallyBoundedVariationOn (X · ω) univ) (hc : ∀ ω, IsRightContinuous (X · ω))
    (τ : Ω → WithTop ι) (K : ι → Ω → E) (B : E →L[ℝ] F →L[ℝ] G) :
    stopIndicator τ (fun t ω ↦
        ∫ᵛ s in Ioc ⊥ t, K s ω ∂[B; ((hv ω).boundedVariationOn_comp_min t).stieltjesMeasure]) =
      fun t ω ↦ ∫ᵛ s in Ioc ⊥ t, K s ω
        ∂[B; ((hv ω).stopIndicator (τ := τ).boundedVariationOn_comp_min t).stieltjesMeasure] := by
  ext t ω
  have hvτ := (hv ω).stopIndicator (τ := τ).boundedVariationOn_comp_min t
  rcases eq_bot_or_bot_lt (τ ω) with hbot | hbot
  · -- the stopped path is `0`
    rw [stopIndicator_apply_of_eq_bot hbot, hvτ.restrict_Ioc_stieltjesMeasure_of_eq_comp_min hvτ
      ((hc ω).stopIndicator.comp_min_const t) (c := ⊥)
      fun x ↦ by simp only [stopIndicator_apply_of_eq_bot hbot]]
    simp
  -- otherwise the integrator is the path of `X` stopped at `u = min t (τ ω)`
  rw [stopIndicator_apply, ite_eq_left hbot]
  obtain ⟨u, hu, hut⟩ : ∃ u : ι, min (t : WithTop ι) (τ ω) = u ∧ u ≤ t := by
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1
      (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left (t : WithTop ι) (τ ω)))
    exact ⟨u, hu.symm, WithTop.coe_le_coe.1 (hu ▸ min_le_left _ _)⟩
  have hcoe (y : ι) : (y : WithTop ι).untopA = y := by simp
  have h (x : ι) : stopIndicator τ X (min x t) ω = X (min (min x u) u) ω := by
    rw [stopIndicator_apply, ite_eq_left hbot, WithTop.coe_min, min_assoc, hu, ← WithTop.coe_min,
      hcoe, min_assoc, min_self]
  rw [hu, hcoe, ((hv ω).boundedVariationOn_comp_min u)
    |>.restrict_Ioc_stieltjesMeasure_of_eq_comp_min hvτ ((hc ω).comp_min_const u) h,
    min_eq_right hut]

end MeasureTheory

end Gaps
