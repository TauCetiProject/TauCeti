/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation.Gaps
public import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation.Iic
public import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon
public import TauCeti.Probability.Process.FiniteVariation
public import TauCeti.Probability.Process.StopIndicator
public import TauCeti.Probability.Process.Stieltjes.Doleans
public import TauCeti.Probability.Process.Variation
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Probability.Process.Adapted
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
import TauCeti.MeasureTheory.VectorMeasure.Integral
import TauCeti.MeasureTheory.VectorMeasure.Random
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.Order.Cadlag

/-!
# Finite-horizon vector measures of adapted processes

For strongly adapted processes valued in a complete normed group with BV paths on a finite
horizon, fixed-set evaluations of the finite-horizon Stieltjes vector measure
`BoundedVariationOn.vectorMeasureIcc` are strongly measurable at the horizon. The time order may
have gaps, as in `ℕ`. This supplies finite-variation integrators without assuming that the original
path is increasing or globally BV. The open initial endpoint excludes an initial atom.

The time index is a second-countable, densely ordered linear order with its order topology, in which
closed intervals are compact, such as `ℝ` or `ℝ≥0`. Discrete indices such as `ℕ` are excluded.

If such an index also has a least element, then for right-continuous real paths of locally bounded
variation the positive and negative variation parts
`LocallyBoundedVariationOn.posVariationStieltjesFunction` and
`LocallyBoundedVariationOn.negVariationStieltjesFunction` identify the derivative vector measure on
a finite horizon with the difference of the parts' restricted Stieltjes measures via
`BoundedVariationOn.vectorMeasureIcc_eq_toSignedMeasure_sub`.

On a time index which may have gaps, as `ℕ`, let the paths be right-continuous. The integrals over
`(a, t]` are taken against the Stieltjes vector measure of the path stopped at `t`, that is of
`s ↦ X (min s t) ω`. This only requires the stopped path to have bounded variation, which holds on
an index with a bottom element as soon as the path has locally bounded variation
(`LocallyBoundedVariationOn.boundedVariationOn_comp_min`). If the whole path has bounded variation,
its own Stieltjes measure has the same restriction to `(a, t]`
(`BoundedVariationOn.restrict_Ioc_stieltjesMeasure_of_eq_comp_min`). On `(a, t]` the variation of
this measure is the Stieltjes measure of the variation process
(`LocallyBoundedVariationOn.restrict_Ioc_variation_stieltjesMeasure`), which bounds the integrals
over `(a, t]` in terms of the variation process
(`LocallyBoundedVariationOn.eNorm_setIntegral_stieltjesMeasure_sq_le`). The restriction to `(a, t]`
is measurable at time `t`, and so are the integrals over `(a, t]` of strongly progressive processes:
the integral process is strongly adapted
(`MeasureTheory.IsStronglyProgressive.stronglyAdapted_setIntegral_stieltjesMeasure`). The integrals
of a bounded process are integrable if the variation of the path on `[a, t]` is
(`MeasureTheory.StronglyAdapted.integrable_setIntegral_stieltjesMeasure`). Stopping the integral
process at a random time amounts to stopping the integrator
(`MeasureTheory.stopIndicator_setIntegral_stieltjesMeasure`).

For a process of finite variation, the Stieltjes vector measures up to `t` of the paths,
`TauCeti.stieltjesMeasureIic (X · ω) t`, form a random vector measure
(`TauCeti.stronglyMeasurable_stieltjesMeasureIic_apply`), whose variation is the
Stieltjes measure of the variation process on `(⊥, t]`
(`LocallyBoundedVariationOn.variation_stieltjesMeasureIic_eq_restrict`).
Before a random time `τ`, the Doléans measure of the variation process is at most the expected
total variation of the process stopped at `τ`
(`TauCeti.HasFiniteVariation.doleansMeasureOfMono_variationProcess_le_lintegral_eVariationOn`).

## Provenance

`LocallyBoundedVariationOn.eNorm_setIntegral_stieltjesMeasure_sq_le` is adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne, by Rémy
Degenne: `HasFiniteVariation.eNorm_stieltjesIntegral_sq_le` in
`BrownianMotion/Integral/ControlFiniteVariation.lean`. Here the integral is over `(a, t]` and the
integrand is arbitrary.

The following are adapted from files by Rémy Degenne in the same project, at the same commit.
`LocallyBoundedVariationOn.variation_stieltjesMeasureIic_eq_restrict` follows
`HasFiniteVariation.variation_stieltjesMeasureIic_eq` of
`BrownianMotion/FiniteVariation/Process.lean`, and
`TauCeti.HasFiniteVariation.doleansMeasureOfMono_variationProcess_le_lintegral_eVariationOn` follows
`stieltjesMeasureOfMono_variationProcess_le` of `BrownianMotion/Compensator/Banach.lean`, stated
here for the Doléans measure.
-/

public section

open MeasureTheory Set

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

namespace LocallyBoundedVariationOn

variable {ω : Ω}

/-- For a right-continuous path of locally bounded variation, the variation of the Stieltjes vector
measure of the path stopped at `t` agrees on `(a, t]` with the Stieltjes measure of the variation
process, computed from any starting time `c`. -/
theorem restrict_Ioc_variation_stieltjesMeasure (hX : LocallyBoundedVariationOn (X · ω) univ)
    (hc : IsRightContinuous (X · ω)) (hv : BoundedVariationOn (fun s ↦ X (min s t) ω) univ)
    (a c : ι) :
    hv.stieltjesMeasure.variation.restrict (Ioc a t) =
      (TauCeti.stieltjesMeasureOfMono (TauCeti.variationProcess X c · ω)).restrict (Ioc a t) := by
  have h_Ioc (u v : ι) (hvt : v ≤ t) : hv.stieltjesMeasure.variation (Ioc u v) =
      TauCeti.stieltjesMeasureOfMono (TauCeti.variationProcess X c · ω) (Ioc u v) := by
    have h : EqOn (fun s ↦ X (min s t) ω) (X · ω) (Icc u v) := fun s hs ↦ by
      simp only [min_eq_left (hs.2.trans hvt)]
    rw [hv.variation_stieltjesMeasure_Ioc_of_isRightContinuous (hc.comp_min_const t),
      eVariationOn.congr h, hX.eVariationOn_Icc_eq_ofReal_variationProcess_sub c,
      (hX.monotone_variationProcess c).stieltjesMeasureOfMono_Ioc
        (hX.isRightContinuous_variationProcess hc c)]
  refine Measure.ext_of_Ioc_finite _ _ (by simp [h_Ioc a t le_rfl]) fun u v _ ↦ ?_
  rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
    Ioc_inter_Ioc]
  exact h_Ioc _ _ inf_le_right

/-- **Cauchy–Schwarz inequality for a Stieltjes integral.** For a right-continuous path of locally
bounded variation, with variation process `|X|` from `a`,
`‖∫_{(a, t]} B(v, dX)‖² ≤ ‖B‖² |X|_t ∫_{(a, t]} ‖v‖² d|X|`. The integral on the left is taken
against the Stieltjes measure of the path stopped at `t`. The function `v` is arbitrary. -/
theorem eNorm_setIntegral_stieltjesMeasure_sq_le [NormedSpace ℝ E] [NormedSpace ℝ F]
    [NormedSpace ℝ G] (hX : LocallyBoundedVariationOn (X · ω) univ)
    (hc : IsRightContinuous (X · ω)) (hv : BoundedVariationOn (fun s ↦ X (min s t) ω) univ)
    (v : ι → E) (B : E →L[ℝ] F →L[ℝ] G) :
    ‖∫ᵛ s in Ioc a t, v s ∂[B; hv.stieltjesMeasure]‖ₑ ^ 2 ≤
      ‖B‖ₑ ^ 2 * ENNReal.ofReal (TauCeti.variationProcess X a t ω) *
        ∫⁻ s in Ioc a t, ‖v s‖ₑ ^ 2
          ∂TauCeti.stieltjesMeasureOfMono (TauCeti.variationProcess X a · ω) := by
  have h_restrict := hX.restrict_Ioc_variation_stieltjesMeasure hc hv a a
  have h_mass : hv.stieltjesMeasure.variation (Ioc a t) =
      ENNReal.ofReal (TauCeti.variationProcess X a t ω) := by
    rw [← Measure.restrict_apply_self, h_restrict, Measure.restrict_apply_self]
    simp [(hX.monotone_variationProcess a).stieltjesMeasureOfMono_Ioc
      (hX.isRightContinuous_variationProcess hc a)]
  rw [← h_restrict, ← h_mass]
  exact VectorMeasure.eNorm_setIntegral_sq_le _ B v _

end LocallyBoundedVariationOn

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

/-! ### Random measures of the paths of a process of finite variation -/

section RandomMeasure

variable {ι Ω F : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [CompactIccSpace ι] [SecondCountableTopology ι] [MeasurableSpace ι]
  [BorelSpace ι] [NormedAddCommGroup F] {X : ι → Ω → F} {ω : Ω}

/-- The Stieltjes vector measures up to `t` of the paths of a process with strongly measurable
values and paths of locally bounded variation form a random vector measure: the mass of each set is
strongly measurable in `ω`. -/
theorem TauCeti.stronglyMeasurable_stieltjesMeasureIic_apply [CompleteSpace F]
    (hXm : ∀ t, StronglyMeasurable (X t)) (hX : ∀ ω, LocallyBoundedVariationOn (X · ω) univ)
    (t : ι) (s : Set ι) :
    StronglyMeasurable fun ω ↦ TauCeti.stieltjesMeasureIic (X · ω) t s := by
  simp_rw [fun ω ↦ (hX ω).stieltjesMeasureIic_eq t]
  exact BoundedVariationOn.stronglyMeasurable_stieltjesMeasure_apply (fun u ↦ hXm (min u t)) _ s

/-- The Stieltjes measures of the paths of the variation process of a process of finite variation
with strongly measurable values form a measurable family. -/
theorem TauCeti.HasFiniteVariation.measurable_stieltjesMeasureOfMono_variationProcess
    (hX : TauCeti.HasFiniteVariation X) (hXm : ∀ t, StronglyMeasurable (X t)) :
    Measurable fun ω ↦ TauCeti.stieltjesMeasureOfMono (TauCeti.variationProcess X ⊥ · ω) := by
  have hV : StronglyAdapted (Filtration.const ι mΩ le_rfl) (TauCeti.variationProcess X ⊥) :=
    StronglyAdapted.variationProcess (fun t ↦ hXm t) hX.isRightContinuous
  exact TauCeti.measurable_stieltjesMeasureOfMono (fun t ↦ (hV t).measurable)
    (fun ω ↦ (hX.locallyBoundedVariationOn ω).monotone_variationProcess ⊥)
    (hX.variationProcess ⊥).isRightContinuous

/-- For a right-continuous path of locally bounded variation, the variation of the Stieltjes vector
measure of the path up to `t` is the restriction to `(⊥, t]` of the Stieltjes measure of the
variation process, computed from any starting time `c`. -/
theorem LocallyBoundedVariationOn.variation_stieltjesMeasureIic_eq_restrict [CompleteSpace F]
    (hX : LocallyBoundedVariationOn (X · ω) univ) (hc : IsRightContinuous (X · ω)) (t c : ι) :
    (TauCeti.stieltjesMeasureIic (X · ω) t).variation =
      (TauCeti.stieltjesMeasureOfMono (TauCeti.variationProcess X c · ω)).restrict (Ioc ⊥ t) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (hX.ae_mem_Ioc_variation_stieltjesMeasureIic hc),
    hX.stieltjesMeasureIic_eq t]
  exact hX.restrict_Ioc_variation_stieltjesMeasure hc _ ⊥ c

/-- The Doléans measure of the variation process of a process `X` of finite variation gives to a set
of times before `τ` and before `t` at most the expected total variation of `X` stopped at `τ`. -/
theorem TauCeti.HasFiniteVariation.doleansMeasureOfMono_variationProcess_le_lintegral_eVariationOn
    {P : Measure Ω} [SFinite P] (hX : TauCeti.HasFiniteVariation X)
    (hXm : ∀ t, StronglyMeasurable (X t)) {τ : Ω → WithTop ι} {C : Set (ι × Ω)}
    (hC : MeasurableSet C) {t : ι} (hCt : ∀ p ∈ C, p.1 ≤ t)
    (hCτ : ∀ p ∈ C, (p.1 : WithTop ι) ≤ τ p.2) :
    P.doleansMeasureOfMono (TauCeti.variationProcess X ⊥) C
      ≤ ∫⁻ ω, eVariationOn (MeasureTheory.stopIndicator τ X · ω) univ ∂P := by
  rw [Measure.doleansMeasureOfMono_apply
    (hX.measurable_stieltjesMeasureOfMono_variationProcess hXm) hC]
  refine lintegral_mono fun ω ↦ ?_
  -- the section of `C` lies in `[⊥, b]`, where `b` is the smaller of `t` and `τ ω`
  obtain ⟨b, hb⟩ : ∃ b : ι, min (t : WithTop ι) (τ ω) = b := by
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.1
      (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left (t : WithTop ι) (τ ω)))
    exact ⟨b, hb.symm⟩
  have hsec : (fun u ↦ (u, ω)) ⁻¹' C ⊆ {⊥} ∪ Ioc ⊥ b := by
    rw [singleton_union, insert_left_Ioc bot_le, Icc_bot]
    intro u hu
    rw [mem_Iic, ← WithTop.coe_le_coe, ← hb]
    exact le_min (WithTop.coe_le_coe.2 (hCt _ hu)) (hCτ _ hu)
  have hv := hX.locallyBoundedVariationOn ω
  refine (measure_mono hsec).trans ((measure_union_le _ _).trans ?_)
  rw [TauCeti.stieltjesMeasureOfMono_singleton_bot, zero_add,
    (hv.monotone_variationProcess ⊥).stieltjesMeasureOfMono_Ioc
      (hv.isRightContinuous_variationProcess (hX.isRightContinuous ω) ⊥),
    ← hv.eVariationOn_Icc_eq_ofReal_variationProcess_sub ⊥ ⊥ b]
  rcases eq_bot_or_bot_lt (τ ω) with hbot | _
  · have hb_bot : b = ⊥ := by simpa [hbot, eq_comm] using hb
    rw [hb_bot, eVariationOn.subsingleton _ (by simp)]
    exact zero_le
  · rw [eVariationOn_stopIndicator τ X ω isLowerSet_univ, univ_inter]
    refine eVariationOn.mono _ fun u hu ↦ ?_
    exact (WithTop.coe_le_coe.2 hu.2).trans (hb ▸ min_le_right _ _)

end RandomMeasure
