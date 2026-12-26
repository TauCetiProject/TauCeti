/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.TendstoUcp
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Basic
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Integrable
import TauCeti.MeasureTheory.Constructions.BorelSpace.RightContinuous
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Integral.Lebesgue.Cumulative
import TauCeti.Probability.Process.HittingTime.Monotone
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.StochasticIntegral.SqNormIntegral

/-!
# Dominated convergence uniformly on compacts in probability from a control process

Let `A` be an adapted process with nondecreasing right-continuous paths, and let `Y` be a
right-continuous process which `A` controls through a process `V`: for every stopping time `τ`,
`E[sup_{t < τ} ‖Y_t‖²] ≤ E[A_{τ-} ∫_{(⊥, τ)} ‖V‖² dA]`. The elementary integrals `Y = V ●[B] X`
against a process `X` with control process `A` satisfy this. Then the maximal function of `Y` is
bounded in probability by the terminal value of the control: for all `T`, `η` and `0 < ε < ∞`,

`P(sup_{t ≤ T} ‖Y_t‖ ≥ ε) ≤ η P(Ω) / ε² + P(A_T ∫_{(⊥, T]} ‖V‖² dA ≥ η)`.

This is an inequality of Lenglart type. No moment of `A` or of the integral is assumed to be finite.
On a finite measure space it turns the almost sure convergence `∫_{(⊥, T]} ‖V_k‖² dA → 0` into the
convergence of the controlled processes to `0`, uniformly on compacts in probability. With the
pathwise dominated convergence theorem, the elementary integrals of a dominated pointwise convergent
sequence of simple processes converge uniformly on compacts in probability, and their limit depends
only on the limit of the simple processes.

## Main statements

* `MeasureTheory.Measure.controlNormSq_hittingAfter_le`: the squared control seminorm at the first
  time at which `A_t ∫_{(⊥, t]} ‖V‖² dA` reaches `η` is at most `η P(Ω)`.
* `MeasureTheory.Adapted.measure_le_iSup_eNorm_le_of_lintegral_iSup_le`: the inequality of Lenglart
  type.
* `MeasureTheory.Adapted.tendsto_measure_le_iSup_eNorm_of_lintegral_iSup_le`: the convergence to `0`
  of controlled processes, along any countably generated filter.
* `TauCeti.IsControlIntegrable.tendsto_setLIntegral_eNorm_sq`: pathwise dominated convergence.
* `ContinuousLinearMap.IsControlProcess.measure_le_iSup_eNorm_integral_le`: the inequality of
  Lenglart type for the elementary integrals.
* `ContinuousLinearMap.IsControlProcess.tendstoUcp_integral`: dominated convergence for the
  elementary integrals, uniformly on compacts in probability.
* `ContinuousLinearMap.IsControlProcess.exists_tendstoUcp_integral`,
  `ContinuousLinearMap.IsControlProcess.tendstoUcp_integral_of_tendstoUcp`: the elementary integrals
  of a dominated pointwise convergent sequence of simple processes converge, to a limit which is the
  same for all such sequences with the same pointwise limit.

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

/-- Strictly before the first time `ρ` at which `C_t = A_t ∫_{(⊥, t]} ‖V‖² dA` reaches `η`, the
process `C` is less than `η`. Hence the squared control seminorm `E[A_{ρ-} ∫_{(⊥, ρ)} ‖V‖² dA]` at
the time `ρ` is at most `η P(Ω)`. -/
theorem MeasureTheory.Measure.controlNormSq_hittingAfter_le [ENorm E] (V : ι → Ω → E)
    (hA_mono : ∀ᵐ ω ∂P, Monotone (A · ω)) (η : ℝ≥0∞) :
    P.controlNormSq A (fun ω ↦ Function.hittingAfter (fun t ↦ ENNReal.ofReal (A t ω) *
      ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))) (Ici η) ⊥) V ≤
      η * P univ := by
  rw [controlNormSq_def, ← lintegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [hA_mono] with ω hω
  set C : ι → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (A t ω) *
    ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))
  have h_lt (t : ι) (ht : (t : WithTop ι) < Function.hittingAfter C (Ici η) ⊥) : C t < η :=
    not_le.1 (Function.notMem_of_lt_hittingAfter bot_le ht)
  have hS : IsLowerSet {s : ι | (s : WithTop ι) < Function.hittingAfter C (Ici η) ⊥} :=
    fun _ _ hba ha ↦ (WithTop.coe_le_coe.2 hba).trans_lt ha
  have h_eq : {s : ι | ⊥ < s ∧ (s : WithTop ι) < Function.hittingAfter C (Ici η) ⊥} =
      {s : ι | (s : WithTop ι) < Function.hittingAfter C (Ici η) ⊥} ∩ Ioi ⊥ := by
    ext s
    simp [and_comm]
  rw [h_eq, hS.setLIntegral_inter_Ioi_eq_iSup, leftValue_def]
  simp_rw [ENNReal.iSup_mul, ENNReal.mul_iSup]
  refine iSup₂_le fun t ht ↦ iSup₂_le fun u hu ↦ le_trans ?_ (h_lt (max t u) (max_lt ht hu)).le
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hω (le_max_left t u)))
    (monotone_setLIntegral_Ioc _ ⊥ (le_max_right t u))

namespace MeasureTheory.Adapted

variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup G]
  (hA : Adapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))

include hA hA_mono hA_rc

/-- **An inequality of Lenglart type for controlled processes.** Let `A` be adapted, with
nondecreasing right-continuous paths, and let `Y` have almost surely right-continuous paths. If
`E[sup_{t < τ} ‖Y_t‖²] ≤ E[A_{τ-} ∫_{(⊥, τ)} ‖V‖² dA]` for every stopping time `τ`, then
`P(sup_{t ≤ T} ‖Y_t‖ ≥ ε) ≤ η P(Ω) / ε² + P(A_T ∫_{(⊥, T]} ‖V‖² dA ≥ η)`. -/
theorem measure_le_iSup_eNorm_le_of_lintegral_iSup_le {V : ι → Ω → E} {Y : ι → Ω → G}
    (hV : IsStronglyProgressive 𝓕 V)
    (hV_fin : ∀ ω t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞)
    (hY : ∀ t, AEStronglyMeasurable (Y t) P) (hY_rc : ∀ᵐ ω ∂P, IsRightContinuous (Y · ω))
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
    refine aemeasurable_iSup_lt (fun t ↦ (hY t).eNorm.pow_const 2) ?_
      fun t ↦ (𝓕.le t _ (hρ.measurableSet_gt t)).nullMeasurableSet
    filter_upwards [hY_rc] with ω hω t _
    exact hω.continuous_comp ((ENNReal.continuous_pow 2).comp continuous_eNorm) t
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
  exact (h hρ).trans (Measure.controlNormSq_hittingAfter_le V (ae_of_all _ hA_mono) η)

/-- **Convergence of controlled processes to `0`.** On a finite measure space, let `A` be adapted,
with nondecreasing right-continuous paths, and let `Y k` be processes such that
`E[sup_{t < τ} ‖Y k t‖²] ≤ E[A_{τ-} ∫_{(⊥, τ)} ‖V k‖² dA]` for every stopping time `τ`. If
`∫_{(⊥, T]} ‖V k‖² dA → 0` almost surely, then `sup_{t ≤ T} ‖Y k t‖ → 0` in probability. -/
theorem tendsto_measure_le_iSup_eNorm_of_lintegral_iSup_le [IsFiniteMeasure P] {κ : Type*}
    {l : Filter κ} [l.IsCountablyGenerated] {V : κ → ι → Ω → E} {Y : κ → ι → Ω → G}
    (hV : ∀ k, IsStronglyProgressive 𝓕 (V k))
    (hV_fin : ∀ k ω t, ∫⁻ s in Ioc ⊥ t, ‖V k s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞)
    (hY : ∀ k t, AEStronglyMeasurable (Y k t) P)
    (hY_rc : ∀ k, ∀ᵐ ω ∂P, IsRightContinuous (Y k · ω))
    (h : ∀ k {τ : Ω → WithTop ι}, IsStoppingTime 𝓕 τ →
      ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖Y k t ω‖ₑ ^ 2 ∂P ≤ P.controlNormSq A τ (V k))
    {T : ι} (h_lim : ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ ∫⁻ s in Ioc ⊥ T, ‖V k s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))) l (𝓝 0))
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    Tendsto (fun k ↦ P {ω | ε ≤ ⨆ t ≤ T, ‖Y k t ω‖ₑ}) l (𝓝 0) := by
  -- it suffices to consider `ε < ∞`
  wlog hε_top : ε ≠ ∞ generalizing ε
  · rw [not_not] at hε_top
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (this one_ne_zero ENNReal.one_ne_top) (fun _ ↦ zero_le) fun k ↦ measure_mono fun ω hω ↦
        (hε_top ▸ le_top : 1 ≤ ε).trans hω
  -- the second term of the inequality of Lenglart type tends to `0`, for every level `η > 0`
  have hP {η : ℝ≥0∞} (hη : η ≠ 0) : Tendsto (fun k ↦ P {ω | η ≤ ENNReal.ofReal (A T ω) *
      ∫⁻ s in Ioc ⊥ T, ‖V k s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))}) l (𝓝 0) := by
    refine tendsto_measure_ge_of_ae_tendsto_zero (.of_forall fun k ↦ ?_) ?_ hη
    · exact (((hA T).ennreal_ofReal.mul (adapted_setLIntegral_enorm_sq_stieltjesMeasureOfMono hA
        hA_mono hA_rc (hV k) T)).mono (𝓕.le T) le_rfl).aemeasurable
    · filter_upwards [h_lim] with ω hω
      simpa using ENNReal.Tendsto.const_mul hω (.inr ENNReal.ofReal_ne_top)
        (a := ENNReal.ofReal (A T ω))
  -- the first term is small for a small level `η`
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
  have h_div : Tendsto (fun η : ℝ≥0∞ ↦ η * P univ / ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h1 := ENNReal.Tendsto.div_const (ENNReal.Tendsto.mul_const (tendsto_id (x := 𝓝 0))
      (.inr (measure_ne_top P univ))) (.inr (pow_ne_zero 2 hε)) (b := ε ^ 2)
    simpa using h1.mono_left nhdsWithin_le_nhds
  obtain ⟨η, hη, hη_pos⟩ := ((h_div.eventually_lt_const (ENNReal.half_pos hδ.ne')).and
    self_mem_nhdsWithin).exists
  filter_upwards [(hP (ne_of_gt hη_pos)).eventually_lt_const (ENNReal.half_pos hδ.ne')] with k hk
  calc P {ω | ε ≤ ⨆ t ≤ T, ‖Y k t ω‖ₑ}
      ≤ η * P univ / ε ^ 2 + P {ω | η ≤ ENNReal.ofReal (A T ω) *
          ∫⁻ s in Ioc ⊥ T, ‖V k s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))} :=
        hA.measure_le_iSup_eNorm_le_of_lintegral_iSup_le hA_mono hA_rc (hV k) (hV_fin k) (hY k)
          (hY_rc k) (h k) T hε hε_top η
    _ ≤ δ / 2 + δ / 2 := add_le_add hη.le hk.le
    _ = δ := ENNReal.add_halves δ

end MeasureTheory.Adapted

/-- **Pathwise dominated convergence.** Let `Φ` be integrable with respect to `A`. If predictable
processes `U k` have norm at most `Φ` and tend to `0` along the path of `ω`, except possibly at the
time `⊥`, then `∫_{(⊥, T]} ‖U k‖² dA → 0` at `ω`. -/
theorem TauCeti.IsControlIntegrable.tendsto_setLIntegral_eNorm_sq [NormedAddCommGroup E]
    {κ : Type*} {l : Filter κ} [l.IsCountablyGenerated] {U : κ → ι → Ω → E} {Φ : ι → Ω → ℝ}
    (hΦ : IsControlIntegrable 𝓕 A Φ) (hU : ∀ k, IsStronglyPredictable 𝓕 (U k)) {ω : Ω}
    (h_le : ∀ k t, ⊥ < t → ‖U k t ω‖ ≤ Φ t ω)
    (h_lim : ∀ t, ⊥ < t → Tendsto (U · t ω) l (𝓝 0)) (T : ι) :
    Tendsto (fun k ↦ ∫⁻ s in Ioc ⊥ T, ‖U k s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)))
      l (𝓝 0) := by
  have h_dct := tendsto_lintegral_filter_of_dominated_convergence'
    (μ := (stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ T))
    (F := fun k s ↦ ‖U k s ω‖ₑ ^ 2) (f := fun _ ↦ 0) (l := l) (fun s ↦ ‖Φ s ω‖ₑ ^ 2)
    (.of_forall fun k ↦ ((hU k).stronglyMeasurable_path.eNorm.pow_const 2).aemeasurable)
    (.of_forall fun k ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_)
    (hΦ.lintegral_ne_top ω T)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_)
  · simpa using h_dct
  · gcongr
    exact eNorm_le_iff_norm_le.2 ((h_le k s hs.1).trans (Real.le_norm_self _))
  · simpa [Function.comp_def] using
      ((ENNReal.continuous_pow 2).tendsto _).comp (h_lim s hs.1).eNorm

namespace ContinuousLinearMap.IsControlProcess

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F}

/-- **An inequality of Lenglart type for elementary integrals.** If `A` is a control process of `X`,
then `P(sup_{t ≤ T} ‖(V ●[B] X)_t‖ ≥ ε) ≤ η P(Ω) / ε² + P(A_T ∫_{(⊥, T]} ‖V‖² dA ≥ η)` for every
simple process `V`. -/
theorem measure_le_iSup_eNorm_integral_le (hA : B.IsControlProcess X A 𝓕 P)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    (V : SimpleProcess E 𝓕) (T : ι) {ε : ℝ≥0∞} (hε : ε ≠ 0) (hε_top : ε ≠ ∞) (η : ℝ≥0∞) :
    P {ω | ε ≤ ⨆ t ≤ T, ‖(V ●[B] X) t ω‖ₑ} ≤
      η * P univ / ε ^ 2 + P {ω | η ≤ ENNReal.ofReal (A T ω) *
        ∫⁻ s in Ioc ⊥ T, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))} :=
  hA.adapted.measure_le_iSup_eNorm_le_of_lintegral_iSup_le hA.monotone hA.isRightContinuous
    V.isStronglyPredictable.isStronglyProgressive V.isControlIntegrable.lintegral_ne_top
    (V.aestronglyMeasurable_integral hX) (hX_rc.mono fun _ ↦ V.isRightContinuous_integral)
    (hA.lintegral_iSup_le V) T hε hε_top η

variable [IsFiniteMeasure P]

/-- Let `A` be a control process of `X`. If the simple processes `U k` tend to `0` pointwise, except
possibly at the time `⊥`, and are dominated by a process integrable with respect to `A`, then
`sup_{t ≤ T} ‖(U k ●[B] X)_t‖ → 0` in probability. -/
theorem tendsto_measure_le_iSup_eNorm_integral {κ : Type*} {l : Filter κ} [l.IsCountablyGenerated]
    (hA : B.IsControlProcess X A 𝓕 P) (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {U : κ → SimpleProcess E 𝓕} {Φ : ι → Ω → ℝ}
    (hΦ : IsControlIntegrable 𝓕 A Φ) (h_le : ∀ᵐ ω ∂P, ∀ k t, ⊥ < t → ‖U k t ω‖ ≤ Φ t ω)
    (h_lim : ∀ᵐ ω ∂P, ∀ t, ⊥ < t → Tendsto (U · t ω) l (𝓝 0)) (T : ι) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    Tendsto (fun k ↦ P {ω | ε ≤ ⨆ t ≤ T, ‖(U k ●[B] X) t ω‖ₑ}) l (𝓝 0) := by
  refine hA.adapted.tendsto_measure_le_iSup_eNorm_of_lintegral_iSup_le hA.monotone
    hA.isRightContinuous (fun k ↦ (U k).isStronglyPredictable.isStronglyProgressive)
    (fun k ↦ (U k).isControlIntegrable.lintegral_ne_top)
    (fun k ↦ (U k).aestronglyMeasurable_integral hX)
    (fun k ↦ hX_rc.mono fun _ ↦ (U k).isRightContinuous_integral)
    (fun k ↦ hA.lintegral_iSup_le (U k)) ?_ hε
  filter_upwards [h_le, h_lim] with ω hω_le hω_lim
  exact hΦ.tendsto_setLIntegral_eNorm_sq (fun k ↦ (U k).isStronglyPredictable) hω_le hω_lim T

/-- **Dominated convergence for elementary integrals, uniformly on compacts in probability.** Let
`A` be a control process of `X`. If the simple processes `W n` tend to a simple process `V`
pointwise, except possibly at the time `⊥`, and are dominated by a process integrable with respect
to `A`, then `W n ●[B] X → V ●[B] X` uniformly on compacts in probability. -/
theorem tendstoUcp_integral (hA : B.IsControlProcess X A 𝓕 P)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    {W : ℕ → SimpleProcess E 𝓕} {V : SimpleProcess E 𝓕} {Φ : ι → Ω → ℝ}
    (hΦ : IsControlIntegrable 𝓕 A Φ) (h_le : ∀ᵐ ω ∂P, ∀ n t, ⊥ < t → ‖W n t ω‖ ≤ Φ t ω)
    (h_lim : ∀ᵐ ω ∂P, ∀ t, ⊥ < t → Tendsto (W · t ω) atTop (𝓝 (V t ω))) :
    TendstoUcp P (fun n ↦ W n ●[B] X) (V ●[B] X) := by
  refine tendstoUcp_iff.2 fun T ε hε ↦ ?_
  have h := hA.tendsto_measure_le_iSup_eNorm_integral hX hX_rc (l := atTop)
    (U := fun n ↦ W n - V) (hΦ.add V.isControlIntegrable.norm) ?_ ?_ T hε.ne'
  · simpa only [SimpleProcess.integral_sub_left, Pi.sub_apply] using h
  · filter_upwards [h_le] with ω hω n t ht
    simpa using (norm_sub_le _ _).trans (add_le_add_left (hω n t ht) _)
  · filter_upwards [h_lim] with ω hω t ht
    simpa using (hω t ht).sub_const (V t ω)

/-- Let `A` be a control process of `X`, and let `W n` be simple processes which converge pointwise,
except possibly at the time `⊥`, and are dominated by a process integrable with respect to `A`. If
`G` is complete, then the elementary integrals `W n ●[B] X` converge uniformly on compacts in
probability. The pointwise limit `V` need not be a simple process. -/
theorem exists_tendstoUcp_integral [CompleteSpace G] (hA : B.IsControlProcess X A 𝓕 P)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    {W : ℕ → SimpleProcess E 𝓕} {V : ι → Ω → E} {Φ : ι → Ω → ℝ}
    (hΦ : IsControlIntegrable 𝓕 A Φ) (h_le : ∀ᵐ ω ∂P, ∀ n t, ⊥ < t → ‖W n t ω‖ ≤ Φ t ω)
    (h_lim : ∀ᵐ ω ∂P, ∀ t, ⊥ < t → Tendsto (W · t ω) atTop (𝓝 (V t ω))) :
    ∃ Z, TendstoUcp P (fun n ↦ W n ●[B] X) Z := by
  refine exists_tendstoUcp_iff.2 fun T ε hε ↦ ?_
  have h := hA.tendsto_measure_le_iSup_eNorm_integral hX hX_rc (l := (atTop : Filter (ℕ × ℕ)))
    (U := fun p ↦ W p.1 - W p.2) (hΦ.add hΦ) ?_ ?_ T hε.ne'
  · simpa only [SimpleProcess.integral_sub_left, Pi.sub_apply] using h
  · filter_upwards [h_le] with ω hω p t ht
    simpa using (norm_sub_le _ _).trans (add_le_add (hω p.1 t ht) (hω p.2 t ht))
  · filter_upwards [h_lim] with ω hω t ht
    rw [← prod_atTop_atTop_eq]
    simpa using ((hω t ht).comp tendsto_fst).sub ((hω t ht).comp tendsto_snd)

/-- Let `A` be a control process of `X`, and let `W n` and `W' n` be simple processes with the same
pointwise limit `V`, except possibly at the time `⊥`, each sequence being dominated by a process
integrable with respect to `A`. If `W n ●[B] X → Z` uniformly on compacts in probability, then
`W' n ●[B] X → Z` as well. Together with `exists_tendstoUcp_integral`, this shows that the limit of
the elementary integrals depends only on `V`. -/
theorem tendstoUcp_integral_of_tendstoUcp (hA : B.IsControlProcess X A 𝓕 P)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    {W W' : ℕ → SimpleProcess E 𝓕} {V : ι → Ω → E} {Φ Φ' : ι → Ω → ℝ} {Z : ι → Ω → G}
    (hΦ : IsControlIntegrable 𝓕 A Φ) (h_le : ∀ᵐ ω ∂P, ∀ n t, ⊥ < t → ‖W n t ω‖ ≤ Φ t ω)
    (h_lim : ∀ᵐ ω ∂P, ∀ t, ⊥ < t → Tendsto (W · t ω) atTop (𝓝 (V t ω)))
    (hΦ' : IsControlIntegrable 𝓕 A Φ') (h_le' : ∀ᵐ ω ∂P, ∀ n t, ⊥ < t → ‖W' n t ω‖ ≤ Φ' t ω)
    (h_lim' : ∀ᵐ ω ∂P, ∀ t, ⊥ < t → Tendsto (W' · t ω) atTop (𝓝 (V t ω)))
    (hZ : TendstoUcp P (fun n ↦ W n ●[B] X) Z) :
    TendstoUcp P (fun n ↦ W' n ●[B] X) Z := by
  have h : TendstoUcp P (fun n ↦ (W' n - W n) ●[B] X) ((0 : SimpleProcess E 𝓕) ●[B] X) := by
    refine hA.tendstoUcp_integral hX hX_rc (hΦ'.add hΦ) ?_ ?_
    · filter_upwards [h_le, h_le'] with ω hω hω' n t ht
      simpa using (norm_sub_le _ _).trans (add_le_add (hω' n t ht) (hω n t ht))
    · filter_upwards [h_lim, h_lim'] with ω hω hω' t ht
      simpa using (hω' t ht).sub (hω t ht)
  simpa [SimpleProcess.integral_sub_left] using h.add hZ

end ContinuousLinearMap.IsControlProcess
