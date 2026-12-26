/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticIntegral.ControlProcess.Basic
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Integrable
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Time
import TauCeti.MeasureTheory.Constructions.BorelSpace.RightContinuous
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.LpSeminorm.UniformConvergence
import TauCeti.Probability.Process.SimpleProcess.Approximation
import TauCeti.Probability.Process.Stieltjes.Doleans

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
* The limit depends neither on the approximating sequence nor on the control process, up to
  indistinguishability.

The integrator has almost everywhere strongly measurable values and almost surely right-continuous
paths, and the values of the integrals are in a complete space for the convergence.

## Main definitions

* `ContinuousLinearMap.IsApproxSeq B X A V W P`: `W` is an approximating sequence of `V`, for the
  control process `A` of `X`.

## Main statements

* `ContinuousLinearMap.IsControlProcess.controlNormSq_add_le`, `controlNormSq_sub_le`,
  `tendsto_controlNormSq_add`: triangle inequalities for the squared control seminorms of
  predictable processes at stopping times.
* `ContinuousLinearMap.IsControlProcess.exists_isApproxSeq`: existence of approximating sequences.
* `ContinuousLinearMap.IsControlProcess.ae_tendstoUniformlyOn_of_controlNormSq_le`: if the squared
  control seminorms at `τ` of the increments of `W` are at most `C 4⁻ⁿ`, then almost surely the
  elementary integrals converge uniformly on `{t | t < τ}`.
* `ContinuousLinearMap.IsApproxSeq.ae_tendstoUniformlyOn`, `IsApproxSeq.ae_tendsto`: almost sure
  convergence along an approximating sequence.
* `ContinuousLinearMap.IsControlProcess.ae_eq_of_tendsto_controlNormSq`: if the squared control
  seminorms at `τ` of `W n - W' n` tend to `0`, then the elementary integrals of `W` and `W'` have
  the same limits strictly before `τ`.
* `ContinuousLinearMap.IsControlProcess.indist_of_tendsto_controlNormSq_sub`: the limits agree at
  all times if `W` and `W'` approximate the same process at stopping times which exhaust the time
  axis.
* `ContinuousLinearMap.IsApproxSeq.indist`: the limits along two approximating sequences of the same
  process, for two control processes, are indistinguishable.

## Implementation notes

For the existence, the squared control seminorm at `τ_k` is dominated by the integral against a
finite measure `ν_k` on `ι × Ω`, namely `k` times the restriction to `(⊥, τ_k)` of the Doléans
measure of `A`. One sequence of simple processes approximates `V` in all the spaces `L²(ν_k)`. The
density `k` replaces the left value `A_{τ_k-} ≤ k`, so that its measurability is not needed.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §24.1,
  Lemmas 1 to 3.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Integral/Construction.lean` by Rémy Degenne, declarations `IsApproxSeq`,
`exists_isApproxSeq`, `ae_tendstoUniformlyOn_of_controlNormSq_le`, `ae_eq_of_tendsto_controlNormSq`
and the lemmas in the namespace `IsApproxSeq`. The dominating measures `ν_k` replace the control
measures used there.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology TauCeti.SimpleProcess

namespace ContinuousLinearMap

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {A A₁ A₂ : ι → Ω → ℝ} {V : ι → Ω → E}
  {W W' W₁ W₂ : ℕ → SimpleProcess E 𝓕} {Y Y' : ι → Ω → G} {τ : Ω → WithTop ι}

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

/-- A geometric bound `C 4⁻ⁿ` with `C < ∞` tends to `0`. -/
private theorem tendsto_mul_inv_four_pow {C : ℝ≥0∞} (hC : C ≠ ∞) :
    Tendsto (fun n : ℕ ↦ C * (4 : ℝ≥0∞)⁻¹ ^ n) atTop (𝓝 0) := by
  simpa using ENNReal.Tendsto.const_mul (a := C)
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4 : ℝ≥0∞)⁻¹) (by norm_num)) (.inr hC)

namespace IsControlProcess

/-! ### Predictable processes and localizing times -/

/-- The Stieltjes measures of the paths of a control process depend measurably on `ω`. -/
theorem measurable_stieltjesMeasureOfMono (hA : B.IsControlProcess X A 𝓕 P) :
    Measurable fun ω ↦ stieltjesMeasureOfMono (A · ω) :=
  TauCeti.measurable_stieltjesMeasureOfMono (fun t ↦ (hA.adapted t).mono (𝓕.le t) le_rfl)
    hA.monotone hA.isRightContinuous

/-- The localizing times of a process integrable with respect to a control process are stopping
times. -/
theorem isStoppingTime_controlTime (hA : B.IsControlProcess X A 𝓕 P)
    (hV : IsControlIntegrable 𝓕 A V) (k : ℕ) : IsStoppingTime 𝓕 (controlTime A V k) :=
  TauCeti.isStoppingTime_controlTime hA.adapted hA.monotone hA.isRightContinuous
    hV.isStronglyPredictable.isStronglyProgressive hV.lintegral_ne_top k

/-- The squared control seminorm at a stopping time of a sum of predictable processes is at most
twice the sum of their squared control seminorms. -/
theorem controlNormSq_add_le (hA : B.IsControlProcess X A 𝓕 P) (hτ : IsStoppingTime 𝓕 τ)
    {U V : ι → Ω → E} (hU : IsStronglyPredictable 𝓕 U) (hV : IsStronglyPredictable 𝓕 V) :
    P.controlNormSq A τ (U + V) ≤ 2 * P.controlNormSq A τ U + 2 * P.controlNormSq A τ V :=
  Measure.controlNormSq_add_le hA.measurable_stieltjesMeasureOfMono hτ.measurable'
    (hU.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod)
    (hV.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod)

/-- The triangle inequality, with a factor `2`, for the squared control seminorms at a stopping
time of differences of predictable processes. -/
theorem controlNormSq_sub_le (hA : B.IsControlProcess X A 𝓕 P) (hτ : IsStoppingTime 𝓕 τ)
    {U V W : ι → Ω → E} (hU : IsStronglyPredictable 𝓕 U) (hV : IsStronglyPredictable 𝓕 V)
    (hW : IsStronglyPredictable 𝓕 W) :
    P.controlNormSq A τ (U - W) ≤
      2 * P.controlNormSq A τ (U - V) + 2 * P.controlNormSq A τ (W - V) :=
  Measure.controlNormSq_sub_le hA.measurable_stieltjesMeasureOfMono hτ.measurable'
    (hU.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod)
    (hV.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod)
    (hW.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod)

/-- If the squared control seminorms at a stopping time of the predictable processes `U n` and `V n`
tend to `0`, then so do those of `U n + V n`. -/
theorem tendsto_controlNormSq_add (hA : B.IsControlProcess X A 𝓕 P) (hτ : IsStoppingTime 𝓕 τ)
    {κ : Type*} {l : Filter κ} {U V : κ → ι → Ω → E} (hU : ∀ n, IsStronglyPredictable 𝓕 (U n))
    (hV : ∀ n, IsStronglyPredictable 𝓕 (V n))
    (hU_lim : Tendsto (fun n ↦ P.controlNormSq A τ (U n)) l (𝓝 0))
    (hV_lim : Tendsto (fun n ↦ P.controlNormSq A τ (V n)) l (𝓝 0)) :
    Tendsto (fun n ↦ P.controlNormSq A τ (U n + V n)) l (𝓝 0) := by
  have h_upper := (ENNReal.Tendsto.const_mul (a := 2) hU_lim (.inr ENNReal.ofNat_ne_top)).add
    (ENNReal.Tendsto.const_mul (a := 2) hV_lim (.inr ENNReal.ofNat_ne_top))
  rw [mul_zero, add_zero] at h_upper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper (fun _ ↦ zero_le)
    fun n ↦ hA.controlNormSq_add_le hτ (hU n) (hV n)

/-! ### Existence of approximating sequences -/

/-- The squared control seminorm at the localizing time `controlTime A V k` is dominated by the
integral of the squared norm against a finite measure on `ι × Ω`, for which `V` is square
integrable. -/
private theorem exists_isFiniteMeasure_controlNormSq_le [IsFiniteMeasure P]
    (hA : B.IsControlProcess X A 𝓕 P) (hV : IsControlIntegrable 𝓕 A V) (k : ℕ) :
    ∃ ν : Measure (ι × Ω), IsFiniteMeasure ν ∧ ∫⁻ q, ‖V q.1 q.2‖ₑ ^ 2 ∂ν < ∞ ∧
      ∀ U : ι → Ω → E, StronglyMeasurable (uncurry U) →
        P.controlNormSq A (controlTime A V k) U ≤ ∫⁻ q, ‖U q.1 q.2‖ₑ ^ 2 ∂ν := by
  have hτ := (hA.isStoppingTime_controlTime hV k).measurable'
  let D : Set (ι × Ω) := {p | ⊥ < p.1 ∧ (p.1 : WithTop ι) < controlTime A V k p.2}
  have hD : MeasurableSet D := (measurable_fst measurableSet_Ioi).inter
    (measurableSet_lt (WithTop.measurable_coe.comp measurable_fst) (hτ.comp measurable_snd))
  let ν : Measure (ι × Ω) := (k : ℝ≥0∞) • (P.doleansMeasureOfMono A).restrict D
  -- integrals against `ν` are iterated integrals over `(⊥, τ_k)`
  have h_lint {f : ι × Ω → ℝ≥0∞} (hf : Measurable f) :
      ∫⁻ q, f q ∂ν = k * ∫⁻ ω, ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < controlTime A V k ω},
        f (s, ω) ∂(stieltjesMeasureOfMono (A · ω)) ∂P := by
    rw [lintegral_smul_measure, smul_eq_mul, ← lintegral_indicator hD,
      Measure.lintegral_doleansMeasureOfMono hA.measurable_stieltjesMeasureOfMono
        (hf.indicator hD).aemeasurable]
    congr 1
    exact lintegral_congr fun ω ↦ lintegral_indicator (measurable_prodMk_right (y := ω) hD) _
  have h_left (ω : Ω) : leftValue A (controlTime A V k) ω ≤ k :=
    leftValue_le_iff.2 fun _ ht ↦ (ofReal_lt_of_lt_controlTime ht).le
  have h_sq {U : ι → Ω → E} (hU : StronglyMeasurable (uncurry U)) :
      Measurable fun q : ι × Ω ↦ ‖U q.1 q.2‖ₑ ^ 2 := hU.eNorm.pow_const 2
  refine ⟨ν, ⟨?_⟩, ?_, fun U hU ↦ ?_⟩
  · rw [← lintegral_one, h_lint measurable_const]
    refine (mul_le_mul_right (lintegral_mono (g := fun _ ↦ (k : ℝ≥0∞)) fun ω ↦ ?_) _).trans_lt
      (by rw [lintegral_const]; finiteness)
    rw [setLIntegral_const, one_mul]
    exact (stieltjesMeasureOfMono_setOf_bot_lt_coe_lt_le_leftValue (hA.nonneg ⊥ ω) _).trans
      (h_left ω)
  · rw [h_lint (h_sq (hV.isStronglyPredictable.stronglyMeasurable_uncurry.mono
      𝓕.predictable_le_prod))]
    refine (mul_le_mul_right (lintegral_mono (setLIntegral_controlTime_le A V k)) _).trans_lt ?_
    rw [lintegral_const]
    finiteness
  · rw [h_lint (h_sq hU), Measure.controlNormSq_def, ← lintegral_const_mul' _ _ (by finiteness)]
    gcongr with ω
    exact h_left ω

/-- **Existence of approximating sequences** (Métivier, 24.1). For a finite measure, every process
integrable with respect to a control process of `X` has an approximating sequence of simple
processes. -/
theorem exists_isApproxSeq [IsFiniteMeasure P] (hA : B.IsControlProcess X A 𝓕 P)
    (hV : IsControlIntegrable 𝓕 A V) : ∃ W : ℕ → SimpleProcess E 𝓕, B.IsApproxSeq X A V W P := by
  choose ν hν hVν hle using hA.exists_isFiniteMeasure_controlNormSq_le hV
  obtain ⟨W, hW⟩ := hV.isStronglyPredictable.exists_seq_simpleProcess_forall_lintegral_sub_le hVν
    (ε := fun n ↦ 4⁻¹ ^ n) fun n ↦ by simp
  refine ⟨W, hV, hA, fun k ↦ ?_⟩
  obtain ⟨C, hC, hCW⟩ := hW k
  refine ⟨C, hC, fun n ↦ (hle k _ ?_).trans (hCW n)⟩
  exact ((W n).isStronglyPredictable.sub hV.isStronglyPredictable).stronglyMeasurable_uncurry.mono
    𝓕.predictable_le_prod

/-! ### Convergence of the elementary integrals -/

section Convergence

variable (hA : B.IsControlProcess X A 𝓕 P) (hX : ∀ t, AEStronglyMeasurable (X t) P)
  (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))

include hA hX hX_rc

/-- The defining inequality of a control process, for the `L²` seminorm of the maximal function of
an elementary integral. -/
theorem eLpNorm_iSup_integral_sq_le (U : SimpleProcess E 𝓕) (hτ : IsStoppingTime 𝓕 τ) :
    eLpNorm (fun ω ↦ ⨆ t ∈ {t : ι | (t : WithTop ι) < τ ω}, ‖(U ●[B] X) t ω‖ₑ) 2 P ^ 2 ≤
      P.controlNormSq A τ U := by
  have h_meas : AEMeasurable (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖(U ●[B] X) t ω‖ₑ)
      P := by
    refine aemeasurable_iSup_lt (fun t ↦ (U.aestronglyMeasurable_integral hX t).eNorm) ?_
      fun t ↦ (𝓕.le t _ (hτ.measurableSet_gt t)).nullMeasurableSet
    filter_upwards [hX_rc] with ω hω t _
    exact (U.isRightContinuous_integral hω).continuous_comp continuous_eNorm t
  refine (eLpNorm_two_sq_eq_lintegral_sq h_meas).trans_le ?_
  simpa only [ENNReal.iSup_pow_of_ne_zero two_ne_zero] using hA.lintegral_iSup_le U hτ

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
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow,
      ENNReal.rpow_inv_natCast_pow two_ne_zero, ← pow_mul, mul_comm n, pow_mul, ← ENNReal.inv_pow,
      show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num]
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
almost surely every time `t` is strictly before some `ρ k`. If the squared control seminorms at
every `ρ k` of `W n - V` and `W' n - V` tend to `0`, and the elementary integrals `W n ●[B] X` and
`W' n ●[B] X` converge almost surely to `Y` and `Y'`, then `Y` and `Y'` are indistinguishable. -/
theorem indist_of_tendsto_controlNormSq_sub {κ : Type*} [Countable κ] {ρ : κ → Ω → WithTop ι}
    (hρ : ∀ k, IsStoppingTime 𝓕 (ρ k)) (hρ_lt : ∀ᵐ ω ∂P, ∀ t : ι, ∃ k, (t : WithTop ι) < ρ k ω)
    (hV : IsStronglyPredictable 𝓕 V)
    (hW : ∀ k, Tendsto (fun n ↦ P.controlNormSq A (ρ k) (⇑(W n) - V)) atTop (𝓝 0))
    (hW' : ∀ k, Tendsto (fun n ↦ P.controlNormSq A (ρ k) (⇑(W' n) - V)) atTop (𝓝 0))
    (hY : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (W n ●[B] X) t ω) atTop (𝓝 (Y t ω)))
    (hY' : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (W' n ●[B] X) t ω) atTop (𝓝 (Y' t ω))) :
    Y ≡ᵐ[P] Y' := by
  have h (k : κ) : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < ρ k ω → Y t ω = Y' t ω := by
    refine hA.ae_eq_of_tendsto_controlNormSq hX hX_rc (hρ k) (W := W) (W' := W') ?_
      (hY.mono fun ω hω t _ ↦ hω t) (hY'.mono fun ω hω t _ ↦ hω t)
    have h_add := hA.tendsto_controlNormSq_add (hρ k) (U := fun n ↦ ⇑(W n) - V)
      (V := fun n ↦ V - ⇑(W' n)) (fun n ↦ (W n).isStronglyPredictable.sub hV)
      (fun n ↦ hV.sub (W' n).isStronglyPredictable) (hW k) <| (hW' k).congr fun n ↦
        Measure.controlNormSq_congr_eNorm (ae_of_all _ fun ω t _ _ ↦ eNorm_sub_rev _ _)
    simpa only [sub_add_sub_cancel] using h_add
  filter_upwards [ae_all_iff.2 h, hρ_lt] with ω hω hω_lt t
  obtain ⟨k, hk⟩ := hω_lt t
  exact hω k t hk

end Convergence

end IsControlProcess

/-! ### Approximating sequences -/

namespace IsApproxSeq

/-- The squared control seminorms of `W n - V` at the localizing times tend to `0`. -/
theorem tendsto_controlNormSq (h : B.IsApproxSeq X A V W P) (k : ℕ) :
    Tendsto (fun n ↦ P.controlNormSq A (controlTime A V k) (⇑(W n) - V)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hW⟩ := h.exists_controlNormSq_le k
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_mul_inv_four_pow hC)
    (fun _ ↦ zero_le) hW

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

/-- Along an approximating sequence, almost surely the elementary integrals converge at every
time. -/
theorem ae_tendsto [CompleteSpace G] (h : B.IsApproxSeq X A V W P) :
    ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (W n ●[B] X) t ω) atTop
      (𝓝 (limUnder atTop fun n ↦ (W n ●[B] X) t ω)) := by
  filter_upwards [h.ae_tendstoUniformlyOn hX hX_rc] with ω hω t
  obtain ⟨k, hk⟩ := (h.eventually_lt_controlTime ω t).exists
  exact (hω k).tendsto_at hk

/-- The limits along approximating sequences of the same process, for two control processes
`A₁ ≤ A₂` with `dA₁ ≤ dA₂`, are indistinguishable. -/
theorem indist_of_le (h₁ : B.IsApproxSeq X A₁ V W₁ P) (h₂ : B.IsApproxSeq X A₂ V W₂ P)
    (h_le : ∀ t ω, A₁ t ω ≤ A₂ t ω)
    (h_meas : ∀ ω, stieltjesMeasureOfMono (A₁ · ω) ≤ stieltjesMeasureOfMono (A₂ · ω))
    (hY : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (W₁ n ●[B] X) t ω) atTop (𝓝 (Y t ω)))
    (hY' : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (W₂ n ●[B] X) t ω) atTop (𝓝 (Y' t ω))) :
    Y ≡ᵐ[P] Y' := by
  refine h₁.isControlProcess.indist_of_tendsto_controlNormSq_sub hX hX_rc
    (ρ := fun k ω ↦ min (controlTime A₁ V k ω) (controlTime A₂ V k ω))
    (fun k ↦ (h₁.isStoppingTime_controlTime k).min (h₂.isStoppingTime_controlTime k))
    (ae_of_all _ fun ω t ↦ ?_) h₁.isStronglyPredictable (fun k ↦ ?_) (fun k ↦ ?_) hY hY'
  · obtain ⟨k, hk₁, hk₂⟩ :=
      ((h₁.eventually_lt_controlTime ω t).and (h₂.eventually_lt_controlTime ω t)).exists
    exact ⟨k, lt_min hk₁ hk₂⟩
  · exact Measure.tendsto_controlNormSq_of_le (h₁.tendsto_controlNormSq k)
      (ae_of_all _ fun ω ↦ min_le_left _ _)
  · refine Measure.tendsto_controlNormSq_of_le (σ := controlTime A₂ V k) ?_
      (ae_of_all _ fun ω ↦ min_le_right _ _)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h₂.tendsto_controlNormSq k)
      (fun _ ↦ zero_le) fun n ↦
        Measure.controlNormSq_le_of_le (ae_of_all _ fun ω t ↦ h_le t ω) (ae_of_all _ h_meas) _

/-- **Independence of the choices** (Métivier, 24.1). The limits of the elementary integrals along
two approximating sequences of the same process, for any two control processes of the integrator,
are indistinguishable. -/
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
  exact (h₁.indist_of_le hX hX_rc h (fun t ω ↦ le_add_of_nonneg_right (hA₂.nonneg t ω))
    (fun ω ↦ h_add ω ▸ Measure.le_add_right le_rfl) hY h_lim).trans
    (h₂.indist_of_le hX hX_rc h (fun t ω ↦ le_add_of_nonneg_left (hA₁.nonneg t ω))
      (fun ω ↦ h_add ω ▸ Measure.le_add_left le_rfl) hY' h_lim).symm

end Convergence

end IsApproxSeq

end ContinuousLinearMap
