/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.TendstoUcp
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Basic
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Integrable
import TauCeti.Data.ENNReal.Mul
import TauCeti.MeasureTheory.Constructions.BorelSpace.RightContinuous
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Integral.Lebesgue.Cumulative
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Probability.Process.HittingTime.Monotone
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.StochasticIntegral.SqNorm.Integral
import TauCeti.Topology.Order.Squeeze

/-!
# Dominated convergence uniformly on compacts in probability from a control process

Let `A` be an adapted process with nondecreasing right-continuous paths, and let `V` be a strongly
progressive process such that `∫_{(⊥, t]} ‖V‖² dA` is finite for every `t`, on every path. Let `Y`
be a process whose norm `‖Y‖` has almost everywhere measurable values and almost surely
right-continuous paths, and which `A` controls through `V`: for every stopping time `τ`,
`E[sup_{t < τ} ‖Y_t‖²] ≤ E[A_{τ-} ∫_{(⊥, τ)} ‖V‖² dA]`. The elementary integrals `Y = V ●[B] X`
satisfy these conditions if `A` is a control process of `X` and `X` has almost everywhere strongly
measurable values and almost surely right-continuous paths. Then the maximal function of `Y` is
bounded in probability by the terminal value of the control: for all `T`, `η` and `0 < ε < ∞`,

`P(sup_{t ≤ T} ‖Y_t‖ ≥ ε) ≤ η P(Ω) / ε² + P(A_T⁺ ∫_{(⊥, T]} ‖V‖² dA ≥ η)`,

where `A_T⁺ = max (A_T, 0)` is the positive part of `A_T`. This is an inequality of Lenglart type.
No moment of `A` or of the integral is assumed to be finite.

On a finite measure space it turns the convergence `A_T⁺ ∫_{(⊥, T]} ‖V_k‖² dA → 0` in probability,
for every `T`, into the convergence of the controlled processes to `0`, uniformly on compacts in
probability. The almost sure convergence of `∫_{(⊥, T]} ‖V_k‖² dA` to `0` is enough. Consider then a
sequence of simple processes which, on almost every path, converges `dA`-almost everywhere and is
dominated `dA`-almost everywhere by a process integrable with respect to `A`. By pathwise dominated
convergence, the elementary integrals against `X` converge uniformly on compacts in probability if
the limit is a simple process, or if they take values in a complete space. The limit of the
integrals depends only on the limit of the simple processes.

## Main statements

* `MeasureTheory.Measure.controlNormSq_hittingAfter_le`: the squared control seminorm at the infimum
  of the times at which `A_t⁺ ∫_{(⊥, t]} ‖V‖² dA` is at least `η` is at most `η P(Ω)`.
* `MeasureTheory.Adapted.measure_le_iSup_eNorm_le_of_lintegral_iSup_le`: the inequality of Lenglart
  type.
* `MeasureTheory.Adapted.tendsto_measure_le_iSup_eNorm_of_lintegral_iSup_le`: the convergence to `0`
  of controlled processes whose terminal controls tend to `0` in probability, along any filter.
* `MeasureTheory.Adapted.tendsto_measure_le_iSup_eNorm_of_lintegral_iSup_le_of_ae_tendsto`: the same
  if the integrals `∫_{(⊥, T]} ‖V_k‖² dA` tend to `0` almost surely, along any countably generated
  filter.
* `ContinuousLinearMap.IsControlProcess.measure_le_iSup_eNorm_integral_le`: the inequality of
  Lenglart type for the elementary integrals.
* `ContinuousLinearMap.IsControlProcess.tendstoUcp_integral`: dominated convergence for the
  elementary integrals, uniformly on compacts in probability.
* `ContinuousLinearMap.IsControlProcess.exists_tendstoUcp_integral`,
  `ContinuousLinearMap.IsControlProcess.tendstoUcp_integral_of_tendstoUcp`: the elementary integrals
  of a dominated almost everywhere convergent sequence of simple processes converge if they take
  values in a complete space, and the limit is the same for all such sequences with the same limit.

The statements about elementary integrals assume that the integrator `X` has almost everywhere
strongly measurable values and almost surely right-continuous paths. The convergence statements
assume that the measure is finite.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §24.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and CRC
  Press, 1992, Chapter IX, §4.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Integral/Lenglart.lean` by Rémy Degenne, declarations
`controlNormSq_hittingAfter_le`, `measure_le_iSup_stochIntegral_le` and `tendstoUcp_stochIntegral`.
There the last two are stated for the stochastic integral. Here they are stated for every process
satisfying the control inequality, and applied to elementary integrals.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal Topology TauCeti.SimpleProcess

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} {A : ι → Ω → ℝ}

/-- Let `ρ` be the infimum of the times `t` at which `C_t = A_t⁺ ∫_{(⊥, t]} ‖V‖² dA` is at least
`η`, or `⊤` if there is no such time. The infimum need not be attained, but `C` is less than `η`
strictly before `ρ`. Hence the squared control seminorm `E[A_{ρ-} ∫_{(⊥, ρ)} ‖V‖² dA]` at `ρ` is at
most `η P(Ω)`. No regularity of `A` is needed: `dA` is `0` on the paths which are not monotone and
right-continuous. -/
theorem MeasureTheory.Measure.controlNormSq_hittingAfter_le [ENorm E] (V : ι → Ω → E) (η : ℝ≥0∞) :
    P.controlNormSq A (fun ω ↦ Function.hittingAfter (fun t ↦ ENNReal.ofReal (A t ω) *
      ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))) (Ici η) ⊥) V ≤
      η * P univ := by
  rw [controlNormSq_def, ← lintegral_const]
  refine lintegral_mono fun ω ↦ ?_
  by_cases hω : Monotone (A · ω)
  swap
  · simp [stieltjesMeasureOfMono_of_not (hω ·.1)]
  rw [Measure.setLIntegral_setOf_lt_coe_lt_eq_iSup, leftValue_def, iSup_subtype', iSup_subtype']
  refine (ENNReal.iSup_mul_iSup_of_monotone ?_ ?_).trans_le (iSup_le fun t ↦ ?_)
  · exact fun _ _ hst ↦ ENNReal.ofReal_le_ofReal (hω hst)
  · exact fun _ _ hst ↦ monotone_setLIntegral_Ioc _ ⊥ hst
  · exact (not_le.1 (Function.notMem_of_lt_hittingAfter bot_le t.property)).le

namespace MeasureTheory.Adapted

variable [SeminormedAddCommGroup E] [ENorm G]
  (hA : Adapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))

include hA hA_mono hA_rc

/-- **An inequality of Lenglart type for controlled processes.** Let `A` be adapted, with
nondecreasing right-continuous paths, and let `V` be strongly progressive, with
`∫_{(⊥, t]} ‖V‖² dA` finite for every `t`, on every path. Let the norm `‖Y‖` have almost everywhere
measurable values and almost surely right-continuous paths. If
`E[sup_{t < τ} ‖Y_t‖²] ≤ E[A_{τ-} ∫_{(⊥, τ)} ‖V‖² dA]` for every stopping time `τ`, then, for
`0 < ε < ∞`, `P(sup_{t ≤ T} ‖Y_t‖ ≥ ε) ≤ η P(Ω) / ε² + P(A_T⁺ ∫_{(⊥, T]} ‖V‖² dA ≥ η)`, where
`A_T⁺` is the positive part of `A_T`. -/
theorem measure_le_iSup_eNorm_le_of_lintegral_iSup_le {V : ι → Ω → E} {Y : ι → Ω → G}
    (hV : IsStronglyProgressive 𝓕 V)
    (hV_fin : ∀ ω t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞)
    (hY : ∀ t, AEMeasurable (‖Y t ·‖ₑ) P) (hY_rc : ∀ᵐ ω ∂P, IsRightContinuous (‖Y · ω‖ₑ))
    (h : ∀ {τ : Ω → WithTop ι}, IsStoppingTime 𝓕 τ →
      ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖Y t ω‖ₑ ^ 2 ∂P ≤ P.controlNormSq A τ V)
    (T : ι) {ε : ℝ≥0∞} (hε : ε ≠ 0) (hε_top : ε ≠ ∞) (η : ℝ≥0∞) :
    P {ω | ε ≤ ⨆ t ≤ T, ‖Y t ω‖ₑ} ≤
      η * P univ / ε ^ 2 + P {ω | η ≤ ENNReal.ofReal (A T ω) *
        ∫⁻ s in Ioc ⊥ T, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))} := by
  set C : ι → Ω → ℝ≥0∞ := fun t ω ↦ ENNReal.ofReal (A t ω) *
    ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))
  have hC_mono (ω : Ω) : Monotone (C · ω) := fun s t hst ↦
    mul_le_mul' (ENNReal.ofReal_le_ofReal (hA_mono ω hst)) (monotone_setLIntegral_Ioc _ ⊥ hst)
  have hC_rc (ω : Ω) : IsRightContinuous (C · ω) := by
    have h_eq (t : ι) : C t ω = ENNReal.ofReal (A t ω * sqNormIntegral A V t ω) := by
      rw [ENNReal.ofReal_mul' (sqNormIntegral_nonneg A V t ω), ofReal_sqNormIntegral (hV_fin ω t)]
    simp_rw [h_eq]
    exact ((hA_rc ω).continuous_comp₂ (isRightContinuous_sqNormIntegral (hV_fin ω))
      continuous_mul).continuous_comp ENNReal.continuous_ofReal
  have hC_adapted : Adapted 𝓕 C := fun t ↦ (hA t).ennreal_ofReal.mul
    (adapted_setLIntegral_enorm_sq_stieltjesMeasureOfMono hA hA_mono hA_rc hV t)
  -- stop at the first time `ρ` at which `C` reaches `η`
  set ρ : Ω → WithTop ι := fun ω ↦ Function.hittingAfter (C · ω) (Ici η) ⊥
  have hρ : IsStoppingTime 𝓕 ρ := hC_adapted.isStoppingTime_hittingAfter_of_monotone hC_mono hC_rc
    isClosed_Ici (IsUpperSet.Ici _) ⊥
  have h_meas : AEMeasurable (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < ρ ω), ‖Y t ω‖ₑ ^ 2) P := by
    refine aemeasurable_iSup_lt (fun t ↦ (hY t).pow_const 2) ?_
      fun t ↦ (𝓕.le t _ (hρ.measurableSet_gt t)).nullMeasurableSet
    filter_upwards [hY_rc] with ω hω t _
    exact hω.continuous_comp (ENNReal.continuous_pow 2) t
  have h_sub : {ω | ε ≤ ⨆ t ≤ T, ‖Y t ω‖ₑ} ⊆
      {ω | ε ^ 2 ≤ ⨆ (t : ι) (_ : (t : WithTop ι) < ρ ω), ‖Y t ω‖ₑ ^ 2} ∪ {ω | η ≤ C T ω} := by
    intro ω (hω : ε ≤ _)
    by_cases hρT : ρ ω ≤ T
    · exact .inr (((hC_mono ω).hittingAfter_le_iff (hC_rc ω) isClosed_Ici (IsUpperSet.Ici _)).1
        hρT).2
    · refine .inl ?_
      simp_rw [mem_ofPred_eq, ← ENNReal.iSup_pow_of_ne_zero two_ne_zero]
      gcongr
      exact hω.trans (iSup₂_mono' fun t ht ↦
        ⟨t, (WithTop.coe_le_coe.2 ht).trans_lt (not_le.1 hρT), le_rfl⟩)
  refine (measure_mono h_sub).trans ((measure_union_le _ _).trans ?_)
  gcongr
  refine (meas_ge_le_lintegral_div h_meas (pow_ne_zero 2 hε) (ENNReal.pow_ne_top hε_top)).trans ?_
  gcongr
  exact (h hρ).trans (Measure.controlNormSq_hittingAfter_le V η)

/-- **Convergence of controlled processes to `0`.** On a finite measure space, let `A` be adapted,
with nondecreasing right-continuous paths. Let `V k` be strongly progressive, with
`∫_{(⊥, t]} ‖V k‖² dA` finite for every `t`, on every path, and let the norm `‖Y k‖` have almost
everywhere measurable values and almost surely right-continuous paths. Suppose that
`E[sup_{t < τ} ‖Y k t‖²] ≤ E[A_{τ-} ∫_{(⊥, τ)} ‖V k‖² dA]` for every stopping time `τ`. If
`A_T⁺ ∫_{(⊥, T]} ‖V k‖² dA → 0` in probability, where `A_T⁺` is the positive part of `A_T`, then
`sup_{t ≤ T} ‖Y k t‖ → 0` in probability. -/
theorem tendsto_measure_le_iSup_eNorm_of_lintegral_iSup_le [IsFiniteMeasure P] {κ : Type*}
    {l : Filter κ} {V : κ → ι → Ω → E} {Y : κ → ι → Ω → G}
    (hV : ∀ k, IsStronglyProgressive 𝓕 (V k))
    (hV_fin : ∀ k ω t, ∫⁻ s in Ioc ⊥ t, ‖V k s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞)
    (hY : ∀ k t, AEMeasurable (‖Y k t ·‖ₑ) P)
    (hY_rc : ∀ k, ∀ᵐ ω ∂P, IsRightContinuous (‖Y k · ω‖ₑ))
    (h : ∀ k {τ : Ω → WithTop ι}, IsStoppingTime 𝓕 τ →
      ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖Y k t ω‖ₑ ^ 2 ∂P ≤ P.controlNormSq A τ (V k))
    {T : ι} (h_lim : ∀ η : ℝ≥0∞, η ≠ 0 → Tendsto (fun k ↦ P {ω | η ≤ ENNReal.ofReal (A T ω) *
      ∫⁻ s in Ioc ⊥ T, ‖V k s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))}) l (𝓝 0))
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    Tendsto (fun k ↦ P {ω | ε ≤ ⨆ t ≤ T, ‖Y k t ω‖ₑ}) l (𝓝 0) := by
  -- it suffices to consider `ε < ∞`
  wlog hε_top : ε ≠ ∞ generalizing ε
  · rw [not_not] at hε_top
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (this one_ne_zero ENNReal.one_ne_top) (fun _ ↦ zero_le) fun k ↦ measure_mono fun ω hω ↦
        (hε_top ▸ le_top : 1 ≤ ε).trans hω
  -- the first term of the inequality of Lenglart type tends to `0` with `η`
  have h_div : Tendsto (fun η : ℝ≥0∞ ↦ η * P univ / ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h1 := ENNReal.Tendsto.div_const (ENNReal.Tendsto.mul_const (tendsto_id (x := 𝓝 0))
      (.inr (measure_ne_top P univ))) (.inr (pow_ne_zero 2 hε)) (b := ε ^ 2)
    simpa using h1.mono_left nhdsWithin_le_nhds
  have h_bound : Tendsto (fun η : ℝ≥0∞ ↦ η * P univ / ε ^ 2 + η) (𝓝[>] 0) (𝓝 0) := by
    simpa using h_div.add (tendsto_id.mono_left nhdsWithin_le_nhds)
  refine tendsto_const_nhds.squeeze_of_eventually_eventually_le h_bound ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  filter_upwards [(h_lim η hη.ne').eventually_lt_const hη] with k hk
  exact ⟨zero_le, (hA.measure_le_iSup_eNorm_le_of_lintegral_iSup_le hA_mono hA_rc (hV k) (hV_fin k)
    (hY k) (hY_rc k) (h k) T hε hε_top η).trans (by gcongr)⟩

/-- **Convergence of controlled processes to `0`, almost sure form.** On a finite measure space, let
`A`, `V k` and `Y k` be as in `tendsto_measure_le_iSup_eNorm_of_lintegral_iSup_le`. If
`∫_{(⊥, T]} ‖V k‖² dA → 0` almost surely along a countably generated filter, then
`sup_{t ≤ T} ‖Y k t‖ → 0` in probability. -/
theorem tendsto_measure_le_iSup_eNorm_of_lintegral_iSup_le_of_ae_tendsto [IsFiniteMeasure P]
    {κ : Type*} {l : Filter κ} [l.IsCountablyGenerated] {V : κ → ι → Ω → E} {Y : κ → ι → Ω → G}
    (hV : ∀ k, IsStronglyProgressive 𝓕 (V k))
    (hV_fin : ∀ k ω t, ∫⁻ s in Ioc ⊥ t, ‖V k s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞)
    (hY : ∀ k t, AEMeasurable (‖Y k t ·‖ₑ) P)
    (hY_rc : ∀ k, ∀ᵐ ω ∂P, IsRightContinuous (‖Y k · ω‖ₑ))
    (h : ∀ k {τ : Ω → WithTop ι}, IsStoppingTime 𝓕 τ →
      ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖Y k t ω‖ₑ ^ 2 ∂P ≤ P.controlNormSq A τ (V k))
    {T : ι} (h_lim : ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ ∫⁻ s in Ioc ⊥ T, ‖V k s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))) l (𝓝 0))
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    Tendsto (fun k ↦ P {ω | ε ≤ ⨆ t ≤ T, ‖Y k t ω‖ₑ}) l (𝓝 0) := by
  refine hA.tendsto_measure_le_iSup_eNorm_of_lintegral_iSup_le hA_mono hA_rc hV hV_fin hY hY_rc h
    (fun η hη ↦ tendsto_measure_ge_of_ae_tendsto_zero (.of_forall fun k ↦ ?_) ?_ hη) hε
  · exact (((hA T).ennreal_ofReal.mul (adapted_setLIntegral_enorm_sq_stieltjesMeasureOfMono hA
      hA_mono hA_rc (hV k) T)).mono (𝓕.le T) le_rfl).aemeasurable
  · filter_upwards [h_lim] with ω hω
    simpa using ENNReal.Tendsto.const_mul hω (.inr ENNReal.ofReal_ne_top)
      (a := ENNReal.ofReal (A T ω))

end MeasureTheory.Adapted

namespace ContinuousLinearMap.IsControlProcess

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F}

/-- **An inequality of Lenglart type for elementary integrals.** Let `X` have almost everywhere
strongly measurable values and almost surely right-continuous paths. If `A` is a control process of
`X`, then `P(sup_{t ≤ T} ‖(V ●[B] X)_t‖ ≥ ε) ≤ η P(Ω) / ε² + P(A_T ∫_{(⊥, T]} ‖V‖² dA ≥ η)` for
every simple process `V` and `0 < ε < ∞`. -/
theorem measure_le_iSup_eNorm_integral_le (hA : B.IsControlProcess X A 𝓕 P)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    (V : SimpleProcess E 𝓕) (T : ι) {ε : ℝ≥0∞} (hε : ε ≠ 0) (hε_top : ε ≠ ∞) (η : ℝ≥0∞) :
    P {ω | ε ≤ ⨆ t ≤ T, ‖(V ●[B] X) t ω‖ₑ} ≤
      η * P univ / ε ^ 2 + P {ω | η ≤ ENNReal.ofReal (A T ω) *
        ∫⁻ s in Ioc ⊥ T, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))} :=
  hA.adapted.measure_le_iSup_eNorm_le_of_lintegral_iSup_le hA.monotone hA.isRightContinuous
    V.isStronglyPredictable.isStronglyProgressive V.isControlIntegrable.lintegral_ne_top
    (fun t ↦ (V.aestronglyMeasurable_integral hX t).eNorm)
    (hX_rc.mono fun _ hω ↦ (V.isRightContinuous_integral hω).continuous_comp continuous_eNorm)
    (hA.lintegral_iSup_le V) T hε hε_top η

variable [IsFiniteMeasure P]

/-- On a finite measure space, let `X` have almost everywhere strongly measurable values and almost
surely right-continuous paths, and let `A` be a control process of `X`. Let `U k` be simple
processes, fix `T`, and let `Φ` be a real process with `∫_{(⊥, T]} ‖Φ‖² dA` almost surely finite.
Suppose that, for almost every `ω`, eventually in `k`, `‖U k t ω‖ ≤ Φ t ω` for almost every `t`, and
that `U k t ω → 0` for almost every `t`, both with respect to the restriction of `dA(ω)` to
`(⊥, T]`. Then `sup_{t ≤ T} ‖(U k ●[B] X)_t‖ → 0` in probability. -/
theorem tendsto_measure_le_iSup_eNorm_integral {κ : Type*} {l : Filter κ} [l.IsCountablyGenerated]
    (hA : B.IsControlProcess X A 𝓕 P) (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {U : κ → SimpleProcess E 𝓕} {Φ : ι → Ω → ℝ}
    {T : ι} (hΦ : ∀ᵐ ω ∂P, ∫⁻ s in Ioc ⊥ T, ‖Φ s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞)
    (h_le : ∀ᵐ ω ∂P, ∀ᶠ k in l,
      ∀ᵐ t ∂(stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ T), ‖U k t ω‖ ≤ Φ t ω)
    (h_lim : ∀ᵐ ω ∂P, ∀ᵐ t ∂(stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ T),
      Tendsto (U · t ω) l (𝓝 0))
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    Tendsto (fun k ↦ P {ω | ε ≤ ⨆ t ≤ T, ‖(U k ●[B] X) t ω‖ₑ}) l (𝓝 0) := by
  refine hA.adapted.tendsto_measure_le_iSup_eNorm_of_lintegral_iSup_le_of_ae_tendsto hA.monotone
    hA.isRightContinuous (fun k ↦ (U k).isStronglyPredictable.isStronglyProgressive)
    (fun k ↦ (U k).isControlIntegrable.lintegral_ne_top)
    (fun k t ↦ ((U k).aestronglyMeasurable_integral hX t).eNorm)
    (fun k ↦ hX_rc.mono fun _ hω ↦
      ((U k).isRightContinuous_integral hω).continuous_comp continuous_eNorm)
    (fun k ↦ hA.lintegral_iSup_le (U k)) ?_ hε
  filter_upwards [hΦ, h_le, h_lim] with ω hω hω_le hω_lim
  exact tendsto_lintegral_eNorm_sq_of_dominated_convergence hω
    (.of_forall fun k ↦ (U k).isStronglyPredictable.measurable_enorm_sq_path.aemeasurable)
    hω_le hω_lim

/-- **Dominated convergence for elementary integrals, uniformly on compacts in probability.** On a
finite measure space, let `X` have almost everywhere strongly measurable values and almost surely
right-continuous paths, and let `A` be a control process of `X`. Let `V` and `W n` be simple
processes, and let `Φ` be integrable with respect to `A`. Suppose that, for almost every `ω`, for
`dA(ω)`-almost every `t`, `W n t ω → V t ω`, and `‖W n t ω‖ ≤ Φ t ω` for every `n`. Then
`W n ●[B] X → V ●[B] X` uniformly on compacts in probability. The measure `dA(ω)` gives no mass to
`⊥`, so nothing is assumed at the time `⊥`. -/
theorem tendstoUcp_integral (hA : B.IsControlProcess X A 𝓕 P)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    {W : ℕ → SimpleProcess E 𝓕} {V : SimpleProcess E 𝓕} {Φ : ι → Ω → ℝ}
    (hΦ : IsControlIntegrable 𝓕 A Φ)
    (h_le : ∀ᵐ ω ∂P, ∀ n, ∀ᵐ t ∂(stieltjesMeasureOfMono (A · ω)), ‖W n t ω‖ ≤ Φ t ω)
    (h_lim : ∀ᵐ ω ∂P, ∀ᵐ t ∂(stieltjesMeasureOfMono (A · ω)),
      Tendsto (W · t ω) atTop (𝓝 (V t ω))) :
    TendstoUcp P (fun n ↦ W n ●[B] X) (V ●[B] X) := by
  refine tendstoUcp_iff.2 fun T ε hε ↦ ?_
  have h := hA.tendsto_measure_le_iSup_eNorm_integral hX hX_rc (l := atTop) (T := T)
    (U := fun n ↦ W n - V)
    (.of_forall fun ω ↦ (hΦ.add V.isControlIntegrable.norm).lintegral_ne_top ω T) ?_ ?_ hε.ne'
  · simpa only [SimpleProcess.integral_sub_left, Pi.sub_apply] using h
  · filter_upwards [h_le] with ω hω
    refine .of_forall fun n ↦ ae_restrict_of_ae ((hω n).mono fun t ht ↦ ?_)
    simpa using (norm_sub_le _ _).trans (add_le_add_left ht _)
  · filter_upwards [h_lim] with ω hω
    refine ae_restrict_of_ae (hω.mono fun t ht ↦ ?_)
    simpa using ht.sub_const (V t ω)

/-- On a finite measure space, let `X` have almost everywhere strongly measurable values and almost
surely right-continuous paths, and let `A` be a control process of `X`. Let `W n` be simple
processes which, for almost every `ω`, converge `dA(ω)`-almost everywhere and are dominated
`dA(ω)`-almost everywhere by a process integrable with respect to `A`. If `G` is complete, then the
elementary integrals `W n ●[B] X` converge uniformly on compacts in probability. The limit `V` of
the processes `W n` need not be a simple process. -/
theorem exists_tendstoUcp_integral [CompleteSpace G] (hA : B.IsControlProcess X A 𝓕 P)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    {W : ℕ → SimpleProcess E 𝓕} {V : ι → Ω → E} {Φ : ι → Ω → ℝ}
    (hΦ : IsControlIntegrable 𝓕 A Φ)
    (h_le : ∀ᵐ ω ∂P, ∀ n, ∀ᵐ t ∂(stieltjesMeasureOfMono (A · ω)), ‖W n t ω‖ ≤ Φ t ω)
    (h_lim : ∀ᵐ ω ∂P, ∀ᵐ t ∂(stieltjesMeasureOfMono (A · ω)),
      Tendsto (W · t ω) atTop (𝓝 (V t ω))) :
    ∃ Z, TendstoUcp P (fun n ↦ W n ●[B] X) Z := by
  refine exists_tendstoUcp_iff.2 fun T ε hε ↦ ?_
  have h := hA.tendsto_measure_le_iSup_eNorm_integral hX hX_rc (l := (atTop : Filter (ℕ × ℕ)))
    (T := T) (U := fun p ↦ W p.1 - W p.2)
    (.of_forall fun ω ↦ (hΦ.add hΦ).lintegral_ne_top ω T) ?_ ?_ hε.ne'
  · simpa only [SimpleProcess.integral_sub_left, Pi.sub_apply] using h
  · filter_upwards [h_le] with ω hω
    refine .of_forall fun p ↦ ae_restrict_of_ae ?_
    filter_upwards [hω p.1, hω p.2] with t ht₁ ht₂
    simpa using (norm_sub_le _ _).trans (add_le_add ht₁ ht₂)
  · filter_upwards [h_lim] with ω hω
    refine ae_restrict_of_ae (hω.mono fun t ht ↦ ?_)
    rw [← prod_atTop_atTop_eq]
    simpa using (ht.comp tendsto_fst).sub (ht.comp tendsto_snd)

/-- On a finite measure space, let `X` have almost everywhere strongly measurable values and almost
surely right-continuous paths, and let `A` be a control process of `X`. Let `W n` and `W' n` be
simple processes with the same limit `V`, each sequence being dominated by a process integrable with
respect to `A`, where the convergence and the domination hold `dA(ω)`-almost everywhere for almost
every `ω`. If `W n ●[B] X → Z` uniformly on compacts in probability, then `W' n ●[B] X → Z` as
well. Together with `exists_tendstoUcp_integral`, this shows that, if `G` is complete, the limit of
the elementary integrals exists and depends only on `V`. -/
theorem tendstoUcp_integral_of_tendstoUcp (hA : B.IsControlProcess X A 𝓕 P)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    {W W' : ℕ → SimpleProcess E 𝓕} {V : ι → Ω → E} {Φ Φ' : ι → Ω → ℝ} {Z : ι → Ω → G}
    (hΦ : IsControlIntegrable 𝓕 A Φ)
    (h_le : ∀ᵐ ω ∂P, ∀ n, ∀ᵐ t ∂(stieltjesMeasureOfMono (A · ω)), ‖W n t ω‖ ≤ Φ t ω)
    (h_lim : ∀ᵐ ω ∂P, ∀ᵐ t ∂(stieltjesMeasureOfMono (A · ω)),
      Tendsto (W · t ω) atTop (𝓝 (V t ω)))
    (hΦ' : IsControlIntegrable 𝓕 A Φ')
    (h_le' : ∀ᵐ ω ∂P, ∀ n, ∀ᵐ t ∂(stieltjesMeasureOfMono (A · ω)), ‖W' n t ω‖ ≤ Φ' t ω)
    (h_lim' : ∀ᵐ ω ∂P, ∀ᵐ t ∂(stieltjesMeasureOfMono (A · ω)),
      Tendsto (W' · t ω) atTop (𝓝 (V t ω)))
    (hZ : TendstoUcp P (fun n ↦ W n ●[B] X) Z) :
    TendstoUcp P (fun n ↦ W' n ●[B] X) Z := by
  have h : TendstoUcp P (fun n ↦ (W' n - W n) ●[B] X) ((0 : SimpleProcess E 𝓕) ●[B] X) := by
    refine hA.tendstoUcp_integral hX hX_rc (hΦ'.add hΦ) ?_ ?_
    · filter_upwards [h_le, h_le'] with ω hω hω' n
      filter_upwards [hω n, hω' n] with t ht ht'
      simpa using (norm_sub_le _ _).trans (add_le_add ht' ht)
    · filter_upwards [h_lim, h_lim'] with ω hω hω'
      filter_upwards [hω, hω'] with t ht ht'
      simpa using ht'.sub ht
  simpa [SimpleProcess.integral_sub_left] using h.add hZ

end ContinuousLinearMap.IsControlProcess
