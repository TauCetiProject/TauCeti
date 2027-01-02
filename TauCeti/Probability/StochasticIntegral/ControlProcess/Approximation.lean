/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticIntegral.ControlProcess.Integrable
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Measure
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Time
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.LpSeminorm.UniformConvergence
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Probability.Process.SimpleProcess.Approximation

/-!
# Approximation by simple processes for the control seminorms

Let `A` be a control process of `X` for a continuous bilinear map `B`, let `V` be a process
integrable with respect to `A`, and let `τ_k = controlTime A V k` be the localizing times. An
*approximating sequence* of `V` is a sequence of simple processes `W n` such that, for every `k`,
the squared control seminorm of `W n - V` at `τ_k` is at most `C_k 4⁻ⁿ`, with `C_k < ∞`. This file
proves the three facts on which the construction of the stochastic integral rests.

* Approximating sequences exist, for a finite measure.
* Along an approximating sequence, almost surely the elementary integrals `W n ●[B] X` converge
  uniformly on each `{t | t < τ_k}`, hence at every time.
* For a finite measure, the limit depends neither on the approximating sequence nor on the control
  process, up to indistinguishability.

The integrator has almost everywhere strongly measurable values and almost surely right-continuous
paths, and the values of the integrals are in a complete space for the convergence.

## Main definitions

* `ContinuousLinearMap.IsApproxSeq B X A V W P`: `W` is an approximating sequence of `V`, for the
  control process `A` of `X`.

## Main statements

* `ContinuousLinearMap.IsControlProcess.isFiniteMeasure_controlMeasure_controlTime`: the control
  measure at `τ_k` is finite if `P` is.
* `ContinuousLinearMap.IsControlProcess.exists_isApproxSeq`: existence of approximating sequences.
* `ContinuousLinearMap.IsControlProcess.exists_seq_tsum_controlNormSq_sub_ne_top`: for a finite
  measure, simple processes `W n` approximate given bounded predictable processes `U n`, with
  summable squared control seminorms of `W n - U n`.
* `ContinuousLinearMap.IsControlProcess.tendsto_controlNormSq_min_controlTime_sub`: for a finite
  measure, if the processes `U n` converge to `V` with `‖U n - V‖ ≤ ‖V‖`, for instance truncations
  of `V`, if the norms of `U n - V` and `W n - U n` are jointly measurable, and if the squared
  control seminorms of `W n - U n` at a measurable random time tend to `0`, then so do those of
  `W n - V` at its minimum with `τ_k`.
* `ContinuousLinearMap.IsControlProcess.ae_tendstoUniformlyOn_of_controlNormSq_le`: if the squared
  control seminorms at `τ` of the increments of `W` are at most `C 4⁻ⁿ`, then almost surely the
  elementary integrals converge uniformly on `{t | t < τ}`.
* `ContinuousLinearMap.IsApproxSeq.ae_tendstoUniformlyOn`,
  `IsApproxSeq.ae_tendstoLocallyUniformly`, `IsApproxSeq.ae_tendsto`: almost sure convergence along
  an approximating sequence.
* `ContinuousLinearMap.IsControlProcess.ae_eq_of_tendsto_controlNormSq`: if the squared control
  seminorms at `τ` of `W n - W' n` tend to `0`, and the elementary integrals of `W` and of `W'` both
  converge almost surely strictly before `τ`, then almost surely their limits agree there.
* `ContinuousLinearMap.IsControlProcess.indist_of_tendsto_controlNormSq_sub`: if `W` and `W'`
  approximate the same process at stopping times which exhaust the time axis, and their
  elementary integrals both converge almost surely at all times, then the limits are
  indistinguishable.
* `ContinuousLinearMap.IsApproxSeq.indist`: for a finite measure, the limits along two approximating
  sequences of the same process, for two control processes, are indistinguishable.

## Implementation notes

For the existence, the squared control seminorm at `τ_k` is the integral of the squared norm for the
control measure `MeasureTheory.Measure.controlMeasure P A τ_k`, which is finite because
`A_{τ_k-} ≤ k`. One sequence of simple processes approximates `V` in the `L²` spaces of all these
measures.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §24.1,
  Lemmas 1 to 3.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Integral/Construction.lean` by Rémy Degenne, declarations `IsApproxSeq`,
`exists_isApproxSeq`, `ae_tendstoUniformlyOn_of_controlNormSq_le`, `ae_eq_of_tendsto_controlNormSq`
and the lemmas in the namespace `IsApproxSeq`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology TauCeti.SimpleProcess

namespace ContinuousLinearMap

variable {ι Ω E F G : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {A A₁ A₂ : ι → Ω → ℝ} {V : ι → Ω → E}
  {Y Y' : ι → Ω → G} {τ : Ω → WithTop ι}

namespace IsControlProcess

/-! ### Convergence of the elementary integrals -/

section Convergence

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι]
  [BorelSpace ι] [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ} {W W' : ℕ → SimpleProcess E 𝓕}
  (hA : B.IsControlProcess X A 𝓕 P) (hX : ∀ t, AEStronglyMeasurable (X t) P)
  (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))

include hA hX hX_rc

/-- **Almost sure uniform convergence** (Métivier, 24.1). If the squared control seminorms at a
stopping time `τ` of the increments `W n - W (n + 1)` are at most `C 4⁻ⁿ` with `C < ∞`, then almost
surely the elementary integrals `W n ●[B] X` converge uniformly on `{t | t < τ}`. -/
theorem ae_tendstoUniformlyOn_of_controlNormSq_le [CompleteSpace G] (hτ : IsStoppingTime 𝓕 τ)
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hW : ∀ n, P.controlNormSq A τ (⇑(W n) - ⇑(W (n + 1))) ≤ C * 4⁻¹ ^ n) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n t ↦ (W n ●[B] X) t ω)
      (fun t ↦ limUnder atTop fun n ↦ (W n ●[B] X) t ω) atTop {t | (t : WithTop ι) < τ ω} := by
  refine ae_tendstoUniformlyOn_limUnder_of_tsum_eLpNorm_iSup_edist_succ_ne_top
    (Y := fun n ↦ W n ●[B] X) (S := fun ω ↦ {t | (t : WithTop ι) < τ ω}) one_le_two ?_
  have h_le (n : ℕ) : eLpNorm (fun ω ↦ ⨆ t ∈ {t : ι | (t : WithTop ι) < τ ω},
      edist ((W n ●[B] X) t ω) ((W (n + 1) ●[B] X) t ω)) 2 P ≤
        C ^ ((2 : ℕ)⁻¹ : ℝ) * 2⁻¹ ^ n := by
    have h_pow : ((2⁻¹ : ℝ≥0∞) ^ n) ^ 2 = 4⁻¹ ^ n := by
      rw [pow_right_comm (2⁻¹ : ℝ≥0∞) n 2, ← ENNReal.inv_pow]
      norm_num
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow,
      ENNReal.rpow_inv_natCast_pow two_ne_zero, h_pow]
    refine le_trans ?_ (hW n)
    simpa only [eDist_eq_eNorm_sub, SimpleProcess.integral_sub_left, SimpleProcess.coe_sub,
      Pi.sub_apply] using hA.eLpNorm_iSup_integral_sq_le hX hX_rc (W n - W (n + 1)) hτ
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h_le)
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (by finiteness) (by simp)

/-- **Uniqueness of the limit** (Métivier, 24.1). If the squared control seminorms at a stopping
time `τ` of `W n - W' n` tend to `0`, and the elementary integrals `W n ●[B] X` and `W' n ●[B] X`
converge almost surely to `Y` and `Y'` strictly before `τ`, then almost surely `Y = Y'` strictly
before `τ`. -/
theorem ae_eq_of_tendsto_controlNormSq (hτ : IsStoppingTime 𝓕 τ)
    (hW : Tendsto (fun n ↦ P.controlNormSq A τ (⇑(W n) - ⇑(W' n))) atTop (𝓝 0))
    (hY : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω →
      Tendsto (fun n ↦ (W n ●[B] X) t ω) atTop (𝓝 (Y t ω)))
    (hY' : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω →
      Tendsto (fun n ↦ (W' n ●[B] X) t ω) atTop (𝓝 (Y' t ω))) :
    ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω → Y t ω = Y' t ω := by
  let f (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
    ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖((W n - W' n) ●[B] X) t ω‖ₑ ^ 2
  have hf (n : ℕ) : AEMeasurable (f n) P :=
    (W n - W' n).aemeasurable_iSup_lt_eNorm_integral_sq hX hX_rc hτ
  -- by Fatou's lemma, the lower limit of the maximal functions vanishes
  have h_zero : ∫⁻ ω, liminf (fun n ↦ f n ω) atTop ∂P = 0 := by
    refine le_antisymm ((lintegral_liminf_le' hf).trans ?_) zero_le
    rw [← hW.liminf_eq]
    refine liminf_le_liminf (.of_forall fun n ↦ ?_)
    simpa only [SimpleProcess.coe_sub] using hA.lintegral_iSup_le (W n - W' n) hτ
  filter_upwards [(lintegral_eq_zero_iff' (.liminf hf)).1 h_zero, hY, hY'] with ω hω h h' t ht
  have h_lim : Tendsto (fun n ↦ ‖((W n - W' n) ●[B] X) t ω‖ₑ ^ 2) atTop
      (𝓝 (‖Y t ω - Y' t ω‖ₑ ^ 2)) := by
    simp only [SimpleProcess.integral_sub_left, Pi.sub_apply]
    exact ((ENNReal.continuous_pow 2).tendsto _).comp ((h t ht).sub (h' t ht)).eNorm
  have h_le : ‖Y t ω - Y' t ω‖ₑ ^ 2 ≤ 0 := by
    rw [← h_lim.liminf_eq, ← show liminf (fun n ↦ f n ω) atTop = 0 from hω]
    exact liminf_le_liminf (.of_forall fun n ↦
      le_iSup₂ (f := fun (t : ι) (_ : (t : WithTop ι) < τ ω) ↦
        ‖((W n - W' n) ●[B] X) t ω‖ₑ ^ 2) t ht)
  simpa [sub_eq_zero] using h_le

/-- **Uniqueness of the limit, at all times.** Let `ρ k` be countably many stopping times such that
almost surely every time `t` is strictly before some `ρ k`, and let `V` be a jointly strongly
measurable process. If the squared control seminorms at every `ρ k` of `W n - V` and `W' n - V` tend
to `0`, and the elementary integrals `W n ●[B] X` and `W' n ●[B] X` converge almost surely to `Y`
and `Y'`, then `Y` and `Y'` are indistinguishable. -/
theorem indist_of_tendsto_controlNormSq_sub [CompactIccSpace ι] {κ : Type*} [Countable κ]
    {ρ : κ → Ω → WithTop ι} (hρ : ∀ k, IsStoppingTime 𝓕 (ρ k))
    (hρ_lt : ∀ᵐ ω ∂P, ∀ t : ι, ∃ k, (t : WithTop ι) < ρ k ω)
    (hV : StronglyMeasurable (uncurry V))
    (hW : ∀ k, Tendsto (fun n ↦ P.controlNormSq A (ρ k) (⇑(W n) - V)) atTop (𝓝 0))
    (hW' : ∀ k, Tendsto (fun n ↦ P.controlNormSq A (ρ k) (⇑(W' n) - V)) atTop (𝓝 0))
    (hY : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (W n ●[B] X) t ω) atTop (𝓝 (Y t ω)))
    (hY' : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (W' n ●[B] X) t ω) atTop (𝓝 (Y' t ω))) :
    Y ≡ᵐ[P] Y' := by
  have h (k : κ) : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < ρ k ω → Y t ω = Y' t ω := by
    refine hA.ae_eq_of_tendsto_controlNormSq hX hX_rc (hρ k) (W := W) (W' := W') ?_
      (hY.mono fun ω hω t _ ↦ hω t) (hY'.mono fun ω hω t _ ↦ hω t)
    have h_simple (U : SimpleProcess E 𝓕) : StronglyMeasurable (uncurry U) :=
      U.isStronglyPredictable.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod
    have h_add := P.tendsto_controlNormSq_add hA.measurable_stieltjesMeasureOfMono
      (hρ k).measurable' (U := fun n ↦ ⇑(W n) - V) (V := fun n ↦ V - ⇑(W' n))
      (fun n ↦ ((h_simple (W n)).sub hV).eNorm) (fun n ↦ (hV.sub (h_simple (W' n))).eNorm)
      (hW k) <| (hW' k).congr fun n ↦
        Measure.controlNormSq_congr_eNorm (ae_of_all _ fun ω t _ _ ↦ eNorm_sub_rev _ _)
    simpa only [sub_add_sub_cancel] using h_add
  filter_upwards [ae_all_iff.2 h, hρ_lt] with ω hω hω_lt t
  obtain ⟨k, hk⟩ := hω_lt t
  exact hω k t hk

end Convergence

end IsControlProcess

/-! ### Definition of approximating sequences -/

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ}
  {W W₁ W₂ : ℕ → SimpleProcess E 𝓕}

/-- An **approximating sequence** of a process `V`, for a control process `A` of `X`: a sequence of
simple processes `W n` such that, for every level `k`, the squared control seminorm of `W n - V` at
the localizing time `controlTime A V k` is at most `C_k 4⁻ⁿ` for every `n`, with `C_k < ∞`. The
process `V` is integrable with respect to `A`. -/
structure IsApproxSeq (B : E →L[ℝ] F →L[ℝ] G) (X : ι → Ω → F) (A : ι → Ω → ℝ) (V : ι → Ω → E)
    (W : ℕ → SimpleProcess E 𝓕) (P : Measure Ω) : Prop
    extends IsControlIntegrable 𝓕 A V where
  /-- `A` is a control process of `X`. -/
  isControlProcess : B.IsControlProcess X A 𝓕 P
  /-- The simple processes approximate `V` at a geometric rate, at every localizing time. -/
  exists_controlNormSq_le (k : ℕ) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ n, P.controlNormSq A (controlTime A V k) (⇑(W n) - V) ≤ C * 4⁻¹ ^ n

namespace IsControlProcess

/-! ### Localizing times -/

/-- The localizing times of a process integrable with respect to a control process are stopping
times. -/
theorem isStoppingTime_controlTime (hA : B.IsControlProcess X A 𝓕 P)
    (hV : IsControlIntegrable 𝓕 A V) (k : ℕ) : IsStoppingTime 𝓕 (controlTime A V k) :=
  TauCeti.isStoppingTime_controlTime hA.adapted hA.monotone hA.isRightContinuous
    hV.isStronglyPredictable.isStronglyProgressive hV.lintegral_ne_top k

/-- For a finite measure, the control measures at the localizing times are finite. -/
theorem isFiniteMeasure_controlMeasure_controlTime [IsFiniteMeasure P]
    (hA : B.IsControlProcess X A 𝓕 P) (hV : IsControlIntegrable 𝓕 A V) (k : ℕ) :
    IsFiniteMeasure (P.controlMeasure A (controlTime A V k)) :=
  ⟨(Measure.controlMeasure_univ_le_of_leftValue_le (fun t ↦ (hA.adapted t).mono (𝓕.le t) le_rfl)
    hA.monotone hA.isRightContinuous (hA.isStoppingTime_controlTime hV k).measurable'
    (ae_of_all _ (hA.nonneg ⊥)) (ae_of_all _ (leftValue_controlTime_le A V k))).trans_lt
      (by finiteness)⟩

/-- For an s-finite measure `P`, the integral of `‖U‖²` for the control measure at a localizing time
is the squared control seminorm of `U` there. The process `U` need not be predictable: only its norm
has to be almost everywhere measurable for the control measure. -/
theorem lintegral_controlMeasure_controlTime_eq [SFinite P] (hA : B.IsControlProcess X A 𝓕 P)
    (hV : IsControlIntegrable 𝓕 A V) {H : Type*} [ENorm H] {U : ι → Ω → H} (k : ℕ)
    (hU : AEMeasurable (fun q : ι × Ω ↦ ‖U q.1 q.2‖ₑ)
      (P.controlMeasure A (controlTime A V k))) :
    ∫⁻ q, ‖U q.1 q.2‖ₑ ^ 2 ∂P.controlMeasure A (controlTime A V k) =
      P.controlNormSq A (controlTime A V k) U :=
  Measure.lintegral_controlMeasure_eq_controlNormSq (fun t ↦ (hA.adapted t).mono (𝓕.le t) le_rfl)
    hA.monotone hA.isRightContinuous (hA.isStoppingTime_controlTime hV k).measurable'
    hU

/-! ### Existence of approximating sequences -/

/-- **Existence of approximating sequences** (Métivier, 24.1). For a finite measure, every process
integrable with respect to a control process of `X` has an approximating sequence of simple
processes. -/
theorem exists_isApproxSeq [IsFiniteMeasure P] (hA : B.IsControlProcess X A 𝓕 P)
    (hV : IsControlIntegrable 𝓕 A V) : ∃ W : ℕ → SimpleProcess E 𝓕, B.IsApproxSeq X A V W P := by
  have h_fin (k : ℕ) := hA.isFiniteMeasure_controlMeasure_controlTime hV k
  have hV_lt (k : ℕ) :
      ∫⁻ q, ‖V q.1 q.2‖ₑ ^ 2 ∂P.controlMeasure A (controlTime A V k) < ∞ := by
    rw [hA.lintegral_controlMeasure_controlTime_eq hV k
      hV.isStronglyPredictable.measurable_eNorm.aemeasurable]
    exact (P.controlNormSq_controlTime_le A V k).trans_lt (by finiteness)
  obtain ⟨W, hW⟩ := SimpleProcess.exists_seq_forall_lintegral_sub_le (V := fun _ ↦ V)
    (fun _ ↦ hV.isStronglyPredictable) (fun _ ↦ hV_lt) (ε := fun n ↦ 4⁻¹ ^ n) fun n ↦ by simp
  refine ⟨W, hV, hA, fun k ↦ ?_⟩
  obtain ⟨C, hC, hCW⟩ := hW k
  exact ⟨C, hC, fun n ↦ (hA.lintegral_controlMeasure_controlTime_eq hV k
    ((W n).isStronglyPredictable.sub
      hV.isStronglyPredictable).measurable_eNorm.aemeasurable).symm.trans_le (hCW n)⟩

/-! ### Approximation of truncations -/

/-- For a finite measure, bounded predictable processes `U n` are approximated by simple processes
`W n`, with summable squared control seminorms of `W n - U n` at the times `controlTime A 0 k`, for
every `k`. -/
theorem exists_seq_tsum_controlNormSq_sub_ne_top [IsFiniteMeasure P]
    (hA : B.IsControlProcess X A 𝓕 P) {U : ℕ → ι → Ω → E}
    (hU : ∀ n, IsStronglyPredictable 𝓕 (U n)) (hU_le : ∀ n, ∃ C : ℝ, ∀ t ω, ‖U n t ω‖ ≤ C) :
    ∃ W : ℕ → SimpleProcess E 𝓕, ∀ k, ∑' n,
      P.controlNormSq A (controlTime A (0 : ι → Ω → E) k) (⇑(W n) - U n) ≠ ∞ := by
  have h_fin (k : ℕ) := hA.isFiniteMeasure_controlMeasure_controlTime (.zero (E := E)) k
  have hU_lt (n k : ℕ) :
      ∫⁻ q, ‖U n q.1 q.2‖ₑ ^ 2 ∂P.controlMeasure A (controlTime A (0 : ι → Ω → E) k) < ∞ := by
    obtain ⟨C, hC⟩ := hU_le n
    have hm : AEStronglyMeasurable (uncurry (U n))
        (P.controlMeasure A (controlTime A (0 : ι → Ω → E) k)) :=
      ((hU n).stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod).aestronglyMeasurable
    exact hm.memLp_two_iff_lintegral_enorm_sq_lt_top.1
      (.of_bound hm C (ae_of_all _ fun q ↦ hC q.1 q.2))
  obtain ⟨W, hW⟩ := SimpleProcess.exists_seq_forall_lintegral_sub_le
    (ν := fun k ↦ P.controlMeasure A (controlTime A (0 : ι → Ω → E) k)) hU hU_lt
    (ε := fun n ↦ 4⁻¹ ^ n) fun n ↦ by simp
  refine ⟨W, fun k ↦ ?_⟩
  obtain ⟨C, hC, hCW⟩ := hW k
  refine ne_top_of_le_ne_top (b := ∑' n : ℕ, C * 4⁻¹ ^ n) ?_ (tsum_le_tsum fun n ↦ ?_)
  · rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top hC (tsum_geometric_lt_top.2 (by norm_num)).ne
  · rw [← hA.lintegral_controlMeasure_controlTime_eq .zero k
      ((W n).isStronglyPredictable.sub (hU n)).measurable_eNorm.aemeasurable]
    exact hCW n

/-- For a finite measure, let `V` be integrable with respect to a control process `A` of `X`, and
let the processes `U n` tend to `V` along a countably generated filter, with eventually
`‖U n - V‖ ≤ ‖V‖`, both almost everywhere for the control measure at the `k`-th localizing time of
`V`; for instance, the `U n` are truncations of `V`. If the squared control seminorms of `W n - U n`
tend to `0` at a measurable random time `ρ`, then those of `W n - V` tend to `0` at the minimum of
`ρ` and of that localizing time. The processes `U n` and `W n` need not be predictable: only the
norms of `U n - V` and `W n - U n` have to be jointly measurable. -/
theorem tendsto_controlNormSq_min_controlTime_sub [IsFiniteMeasure P]
    (hA : B.IsControlProcess X A 𝓕 P) (hV : IsControlIntegrable 𝓕 A V) {κ : Type*} {l : Filter κ}
    [l.IsCountablyGenerated] {U W : κ → ι → Ω → E} (k : ℕ)
    (hUV_meas : ∀ n, Measurable fun p : ι × Ω ↦ ‖(U n - V) p.1 p.2‖ₑ)
    (hUV : ∀ᶠ n in l, ∀ᵐ q ∂P.controlMeasure A (controlTime A V k),
      ‖U n q.1 q.2 - V q.1 q.2‖ ≤ ‖V q.1 q.2‖)
    (h_lim : ∀ᵐ q ∂P.controlMeasure A (controlTime A V k),
      Tendsto (U · q.1 q.2) l (𝓝 (V q.1 q.2)))
    (hWU_meas : ∀ n, Measurable fun p : ι × Ω ↦ ‖(W n - U n) p.1 p.2‖ₑ)
    {ρ : Ω → WithTop ι} (hρ : Measurable ρ)
    (hWU : Tendsto (fun n ↦ P.controlNormSq A ρ (W n - U n)) l (𝓝 0)) :
    Tendsto (fun n ↦ P.controlNormSq A (fun ω ↦ min (ρ ω) (controlTime A V k ω)) (W n - V))
      l (𝓝 0) := by
  -- `U n - V` tends to `0` at the localizing time of `V`, by dominated convergence
  have h_UV : Tendsto (fun n ↦ P.controlNormSq A (controlTime A V k) (U n - V)) l (𝓝 0) := by
    refine Tendsto.congr (fun n ↦ hA.lintegral_controlMeasure_controlTime_eq hV k
      (hUV_meas n).aemeasurable) ?_
    refine tendsto_lintegral_eNorm_sq_of_dominated_convergence (φ := fun q ↦ ‖V q.1 q.2‖) ?_
      (.of_forall fun n ↦ ((hUV_meas n).pow_const 2).aemeasurable) hUV
      (h_lim.mono fun q hq ↦ by simpa using hq.sub_const (V q.1 q.2))
    simp only [eNorm_norm]
    rw [hA.lintegral_controlMeasure_controlTime_eq hV k
      hV.isStronglyPredictable.measurable_eNorm.aemeasurable]
    exact ne_top_of_le_ne_top (by finiteness) (P.controlNormSq_controlTime_le A V k)
  simpa only [sub_add_sub_cancel] using P.tendsto_controlNormSq_add
    hA.measurable_stieltjesMeasureOfMono (hρ.min (hA.isStoppingTime_controlTime hV k).measurable')
    hWU_meas hUV_meas
    (hWU.controlNormSq_of_le (ae_of_all _ fun ω ↦ min_le_left _ _))
    (h_UV.controlNormSq_of_le (ae_of_all _ fun ω ↦ min_le_right _ _))

end IsControlProcess

/-! ### Convergence along approximating sequences -/

namespace IsApproxSeq

/-- The squared control seminorms of `W n - V` at the localizing times tend to `0`. -/
theorem tendsto_controlNormSq (h : B.IsApproxSeq X A V W P) (k : ℕ) :
    Tendsto (fun n ↦ P.controlNormSq A (controlTime A V k) (⇑(W n) - V)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hW⟩ := h.exists_controlNormSq_le k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hW
  simpa using ENNReal.Tendsto.const_mul (a := C)
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4 : ℝ≥0∞)⁻¹) (by norm_num)) (.inr hC)

/-- The localizing times of an approximating sequence are stopping times. -/
theorem isStoppingTime_controlTime (h : B.IsApproxSeq X A V W P) (k : ℕ) :
    IsStoppingTime 𝓕 (controlTime A V k) :=
  h.isControlProcess.isStoppingTime_controlTime h.toIsControlIntegrable k

/-- Every time is strictly before the localizing time of level `k`, for `k` large enough. -/
theorem eventually_lt_controlTime (h : B.IsApproxSeq X A V W P) (ω : Ω) (t : ι) :
    ∀ᶠ k in atTop, t < controlTime A V k ω :=
  TauCeti.eventually_lt_controlTime (h.isControlProcess.monotone ω) (h.lintegral_ne_top ω) t

/-- The constant sequence equal to a simple process is an approximating sequence of it. -/
theorem _root_.TauCeti.SimpleProcess.isApproxSeq_const (hA : B.IsControlProcess X A 𝓕 P)
    (U : SimpleProcess E 𝓕) : B.IsApproxSeq X A U (fun _ ↦ U) P where
  toIsControlIntegrable := U.isControlIntegrable
  isControlProcess := hA
  exists_controlNormSq_le k := ⟨0, ENNReal.zero_ne_top, fun n ↦ by simp⟩

section Convergence

variable (hX : ∀ t, AEStronglyMeasurable (X t) P) (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))

include hX hX_rc

/-- **Almost sure uniform convergence along an approximating sequence.** Almost surely, for every
`k`, the elementary integrals `W n ●[B] X` converge uniformly on `{t | t < controlTime A V k}`. -/
theorem ae_tendstoUniformlyOn [CompleteSpace G] (h : B.IsApproxSeq X A V W P) :
    ∀ᵐ ω ∂P, ∀ k, TendstoUniformlyOn (fun n t ↦ (W n ●[B] X) t ω)
      (fun t ↦ limUnder atTop fun n ↦ (W n ●[B] X) t ω) atTop
      {t | (t : WithTop ι) < controlTime A V k ω} := by
  have hA := h.isControlProcess
  refine ae_all_iff.2 fun k ↦ ?_
  obtain ⟨C, hC, hW⟩ := h.exists_controlNormSq_le k
  refine hA.ae_tendstoUniformlyOn_of_controlNormSq_le hX hX_rc (h.isStoppingTime_controlTime k)
    (C := 4 * C) (by finiteness) fun n ↦ ?_
  calc P.controlNormSq A (controlTime A V k) (⇑(W n) - ⇑(W (n + 1)))
      ≤ 2 * P.controlNormSq A (controlTime A V k) (⇑(W n) - V) +
          2 * P.controlNormSq A (controlTime A V k) (⇑(W (n + 1)) - V) :=
        hA.controlNormSq_sub_le (h.isStoppingTime_controlTime k) (W n).isStronglyPredictable
          h.isStronglyPredictable (W (n + 1)).isStronglyPredictable
    _ ≤ 2 * (C * 4⁻¹ ^ n) + 2 * (C * 4⁻¹ ^ n) := by
        gcongr
        · exact hW n
        · exact (hW (n + 1)).trans (mul_le_mul_right
            (pow_le_pow_right_of_le_one (by simp) (Nat.le_succ n)) C)
    _ = 4 * C * 4⁻¹ ^ n := by ring

/-- Along an approximating sequence, almost surely the elementary integrals converge locally
uniformly in time. The measure need not be finite. -/
theorem ae_tendstoLocallyUniformly [CompleteSpace G] (h : B.IsApproxSeq X A V W P) :
    ∀ᵐ ω ∂P, TendstoLocallyUniformly (fun n t ↦ (W n ●[B] X) t ω)
      (fun t ↦ limUnder atTop fun n ↦ (W n ●[B] X) t ω) atTop := by
  filter_upwards [h.ae_tendstoUniformlyOn hX hX_rc] with ω hω u hu t
  obtain ⟨k, hk⟩ := (h.eventually_lt_controlTime ω t).exists
  exact ⟨_, (isOpen_Iio.preimage WithTop.continuous_coe).mem_nhds hk, hω k u hu⟩

/-- Along an approximating sequence, almost surely the elementary integrals converge at every
time. -/
theorem ae_tendsto [CompleteSpace G] (h : B.IsApproxSeq X A V W P) :
    ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (W n ●[B] X) t ω) atTop
      (𝓝 (limUnder atTop fun n ↦ (W n ●[B] X) t ω)) := by
  filter_upwards [h.ae_tendstoUniformlyOn hX hX_rc] with ω hω t
  obtain ⟨k, hk⟩ := (h.eventually_lt_controlTime ω t).exists
  exact (hω k).tendsto_at hk

/-- The limits along approximating sequences of the same process, for two control processes
such that almost surely `A₁ ≤ A₂` and `dA₁ ≤ dA₂`, are indistinguishable. -/
theorem indist_of_le (h₁ : B.IsApproxSeq X A₁ V W₁ P) (h₂ : B.IsApproxSeq X A₂ V W₂ P)
    (h_le : ∀ᵐ ω ∂P, ∀ t, A₁ t ω ≤ A₂ t ω)
    (h_meas : ∀ᵐ ω ∂P, stieltjesMeasureOfMono (A₁ · ω) ≤ stieltjesMeasureOfMono (A₂ · ω))
    (hY : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (W₁ n ●[B] X) t ω) atTop (𝓝 (Y t ω)))
    (hY' : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (W₂ n ●[B] X) t ω) atTop (𝓝 (Y' t ω))) :
    Y ≡ᵐ[P] Y' := by
  refine h₁.isControlProcess.indist_of_tendsto_controlNormSq_sub hX hX_rc
    (ρ := fun k ω ↦ min (controlTime A₁ V k ω) (controlTime A₂ V k ω))
    (fun k ↦ (h₁.isStoppingTime_controlTime k).min (h₂.isStoppingTime_controlTime k))
    (ae_of_all _ fun ω t ↦ ?_)
    (h₁.isStronglyPredictable.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod)
    (fun k ↦ ?_) (fun k ↦ ?_) hY hY'
  · obtain ⟨k, hk₁, hk₂⟩ :=
      ((h₁.eventually_lt_controlTime ω t).and (h₂.eventually_lt_controlTime ω t)).exists
    exact ⟨k, lt_min hk₁ hk₂⟩
  · exact (h₁.tendsto_controlNormSq k).controlNormSq_of_le (ae_of_all _ fun ω ↦ min_le_left _ _)
  · refine Tendsto.controlNormSq_of_le (σ := controlTime A₂ V k) ?_
      (ae_of_all _ fun ω ↦ min_le_right _ _)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h₂.tendsto_controlNormSq k)
      (fun _ ↦ zero_le) fun n ↦ Measure.controlNormSq_le_of_le h_le h_meas _

/-- **Independence of the choices** (Métivier, 24.1). For a finite measure, the limits of the
elementary integrals along two approximating sequences of the same process, for any two control
processes of the integrator, are indistinguishable. -/
theorem indist [CompleteSpace G] [IsFiniteMeasure P] (h₁ : B.IsApproxSeq X A₁ V W₁ P)
    (h₂ : B.IsApproxSeq X A₂ V W₂ P)
    (hY : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (W₁ n ●[B] X) t ω) atTop (𝓝 (Y t ω)))
    (hY' : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (W₂ n ●[B] X) t ω) atTop (𝓝 (Y' t ω))) :
    Y ≡ᵐ[P] Y' := by
  have hA₁ := h₁.isControlProcess
  have hA₂ := h₂.isControlProcess
  -- both are compared with an approximating sequence for the control process `A₁ + A₂`
  obtain ⟨W, h⟩ := (hA₁.add_right hA₂.adapted hA₂.nonneg hA₂.monotone
    hA₂.isRightContinuous).exists_isApproxSeq (h₁.toIsControlIntegrable.add_control
      h₂.toIsControlIntegrable hA₁.monotone hA₁.isRightContinuous hA₂.monotone
      hA₂.isRightContinuous)
  have h_add (ω : Ω) : stieltjesMeasureOfMono ((A₁ + A₂) · ω) =
      stieltjesMeasureOfMono (A₁ · ω) + stieltjesMeasureOfMono (A₂ · ω) :=
    (hA₁.monotone ω).stieltjesMeasureOfMono_add (hA₁.isRightContinuous ω) (hA₂.monotone ω)
      (hA₂.isRightContinuous ω)
  have h_lim := h.ae_tendsto hX hX_rc
  exact (h₁.indist_of_le hX hX_rc h
    (ae_of_all _ fun ω t ↦ le_add_of_nonneg_right (hA₂.nonneg t ω))
    (ae_of_all _ fun ω ↦ h_add ω ▸ Measure.le_add_right le_rfl) hY h_lim).trans
    (h₂.indist_of_le hX hX_rc h (ae_of_all _ fun ω t ↦ le_add_of_nonneg_left (hA₁.nonneg t ω))
      (ae_of_all _ fun ω ↦ h_add ω ▸ Measure.le_add_left le_rfl) hY' h_lim).symm

end Convergence

end IsApproxSeq

end ContinuousLinearMap
