/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Stieltjes.FiniteVariation
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Integral
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Probability.Process.SimpleProcess.Approximation
import TauCeti.Probability.Process.SimpleProcess.Stieltjes
import TauCeti.Probability.StochasticIntegral.ControlProcess.FiniteVariation
import TauCeti.Topology.Instances.ENNReal

/-!
# The stochastic integral against a process of finite variation

Let `X` be a strongly adapted process of finite variation. Two integrals `∫ B(V, dX)` of a
predictable process `V` are available: the stochastic integral `ContinuousLinearMap.stochIntegral`,
an almost sure limit of elementary integrals of simple processes, and the Stieltjes integral process
`TauCeti.stieltjesIntegralProcess`, defined path by path. This file proves that, for a finite
measure, they are indistinguishable whenever both exist, that is, when `V` is `X`-integrable and
Stieltjes integrable against `X`.

An `X`-integrable process need not be Stieltjes integrable against `X`: if `X` is also a martingale,
the stochastic integral can exist thanks to cancellations between its jumps. Both integrals exist if
`∫_{(⊥, t]} ‖V‖² d|X| < ∞` for all `t`, on every path, where `|X|` is the variation process of `X`,
and in particular if the paths of `V` are bounded on each interval `[⊥, t]`. On `ℕ` both exist for
every predictable `V`, and the stochastic integral is the discrete transform
`∑ k ∈ (0, n], B(V k, X k - X (k - 1))`.

## Main statements

* `TauCeti.HasFiniteVariation.stochIntegral_indist_stieltjesIntegralProcess`: the stochastic
  integral against `X` is the Stieltjes integral process, when both exist.
* `TauCeti.HasFiniteVariation.stochIntegral_indist_of_isControlIntegrable`: the case of a
  predictable process with `∫_{(⊥, t]} ‖V‖² d|X| < ∞`.
* `TauCeti.HasFiniteVariation.stochIntegral_indist_of_bddAbove`: the case of a predictable process
  with paths bounded on each interval `[⊥, t]`.
* `MeasureTheory.StronglyAdapted.stochIntegral_nat_indist`: the stochastic integral on `ℕ`.

## Proof

Let `A₀` be a control process of `X` for which `V` is integrable. Then `A = A₀ + ‖B‖ |X|` is another
one, and the Stieltjes integrals satisfy, on each path, the control inequality
`‖∫_{(⊥, t]} B(U, dX)‖² ≤ A_{τ-} ∫_{(⊥, τ)} ‖U‖² dA` for `t < τ`. Truncate `V` to bounded processes
`V n`, and choose simple processes `W n` such that the control seminorms of `W n - V n` for `A` are
summable, at each of the times at which `A` reaches an integer. The elementary integrals of `W n`
then converge to the stochastic integral of `V`. They are also the Stieltjes integrals of `W n`,
which are close to those of `V n` by the control inequality, and hence converge to that of `V` by
dominated convergence.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, 24.4.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Integral/FiniteVariationIntegral.lean` by Rémy Degenne, declarations
`HasFiniteVariation.integrable_stieltjesMeasureIic` and
`HasFiniteVariation.stochIntegral_ae_eq_stieltjesIntegralProcess`. There the integrand satisfies
`∫_{(⊥, t]} ‖V‖² d|X| < ∞`. The truncation, which allows all processes for which both integrals
exist, is new.
-/

public section

open ContinuousLinearMap Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology TauCeti.SimpleProcess

variable {ι Ω E F G : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [CompleteSpace F] [NormedAddCommGroup G]
  {X : ι → Ω → F} {V : ι → Ω → E}

namespace TauCeti

section Pathwise

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [CompactIccSpace ι]
  [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]

/-- If `V` is predictable and `∫_{(⊥, t]} ‖V‖² d|X| < ∞` for all `t`, on every path, then `V` is
Stieltjes integrable against `X`. -/
theorem HasFiniteVariation.stieltjesIntegrable_of_isControlIntegrable {𝓕 : Filtration ι mΩ}
    (hX : HasFiniteVariation X) (hV : IsControlIntegrable 𝓕 (TauCeti.variationProcess X ⊥) V) :
    StieltjesIntegrable V X := by
  refine stieltjesIntegrable_iff.2 fun ω t ↦ ?_
  have hX_bv := hX.locallyBoundedVariationOn ω
  have h_var : (stieltjesMeasureIic (X · ω) t).variation =
      (stieltjesMeasureOfMono (TauCeti.variationProcess X ⊥ · ω)).restrict (Ioc ⊥ t) := by
    rw [← hX_bv.restrict_Ioc_bot_stieltjesMeasureIic (hX.isRightContinuous ω),
      VectorMeasure.variation_restrict measurableSet_Ioc, hX_bv.stieltjesMeasureIic_eq]
    exact hX_bv.restrict_Ioc_variation_stieltjesMeasure (hX.isRightContinuous ω) _ ⊥ ⊥
  have h_mem := hV.memLp ω t
  rw [← h_var] at h_mem
  exact h_mem.integrable one_le_two

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

/-- **The control inequality for Stieltjes integrals, on a path.** If `‖B‖ |X| ≤ A` and
`d(‖B‖ |X|) ≤ dA` on a path of a process `X` of finite variation, then
`‖∫_{(⊥, t]} B(V, dX)‖² ≤ A_{τ-} ∫_{(⊥, τ)} ‖V‖² dA` for `t < τ`. -/
private theorem HasFiniteVariation.eNorm_stieltjesIntegralProcess_sq_le
    (hX : HasFiniteVariation X) (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E) {A : ι → Ω → ℝ}
    {τ : Ω → WithTop ι} {t : ι} {ω : Ω} (hA : ∀ s, ‖B‖ * TauCeti.variationProcess X ⊥ s ω ≤ A s ω)
    (hdA : stieltjesMeasureOfMono (fun s ↦ ‖B‖ * TauCeti.variationProcess X ⊥ s ω) ≤
      stieltjesMeasureOfMono (A · ω)) (ht : (t : WithTop ι) < τ ω) :
    ‖stieltjesIntegralProcess B V X t ω‖ₑ ^ 2 ≤ leftValue A τ ω *
      ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, ‖V s ω‖ₑ ^ 2
        ∂stieltjesMeasureOfMono (A · ω) := by
  have hX_bv := hX.locallyBoundedVariationOn ω
  have h_sub : Ioc ⊥ t ⊆ {s | ⊥ < s ∧ (s : WithTop ι) < τ ω} :=
    fun s hs ↦ ⟨hs.1, (WithTop.coe_le_coe.2 hs.2).trans_lt ht⟩
  rw [stieltjesIntegralProcess_apply, stieltjesIntegral_def, hX_bv.stieltjesMeasureIic_eq]
  calc _ ≤ ‖B‖ₑ ^ 2 * ENNReal.ofReal (TauCeti.variationProcess X ⊥ t ω) *
        ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂stieltjesMeasureOfMono (TauCeti.variationProcess X ⊥ · ω) :=
        hX_bv.eNorm_setIntegral_stieltjesMeasure_sq_le (hX.isRightContinuous ω) _ _ B
    _ = ENNReal.ofReal (‖B‖ * TauCeti.variationProcess X ⊥ t ω) * ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2
          ∂stieltjesMeasureOfMono (fun s ↦ ‖B‖ * TauCeti.variationProcess X ⊥ s ω) := by
        rw [stieltjesMeasureOfMono_const_mul (norm_nonneg B), Measure.restrict_smul,
          lintegral_smul_measure, ENNReal.ofReal_mul (norm_nonneg B), ofReal_norm, smul_eq_mul]
        ring
    _ ≤ _ := by
        gcongr
        exact (ENNReal.ofReal_le_ofReal (hA t)).trans (le_leftValue ht)

end Pathwise

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ}
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] {B : E →L[ℝ] F →L[ℝ] G}

omit [SecondCountableTopology ι] [NormedSpace ℝ E] in
/-- The norm of the difference of two predictable processes is jointly measurable. -/
private theorem measurable_eNorm_sub {Y Z : ι → Ω → E} (hY : IsStronglyPredictable 𝓕 Y)
    (hZ : IsStronglyPredictable 𝓕 Z) : Measurable fun p : ι × Ω ↦ ‖(Y - Z) p.1 p.2‖ₑ :=
  ((hY.sub hZ).stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod).eNorm

omit [CompleteSpace F] in
/-- Let `V` be integrable with respect to a control process `A` of `X`, and let the predictable
processes `U n → V` take at each point the value of `V` or `0`. If the squared control seminorms of
`W n - U n` tend to `0` at a stopping time `ρ`, then those of `W n - V` tend to `0` at the minimum
of `ρ` and of a localizing time of `V`. -/
private theorem tendsto_controlNormSq_min_sub [IsFiniteMeasure P] {A : ι → Ω → ℝ}
    (hA : B.IsControlProcess X A 𝓕 P) (hV : IsControlIntegrable 𝓕 A V) {U W : ℕ → ι → Ω → E}
    (hU : ∀ n, IsStronglyPredictable 𝓕 (U n)) (hUV : ∀ n t ω, U n t ω = V t ω ∨ U n t ω = 0)
    (h_lim : ∀ t ω, Tendsto (U · t ω) atTop (𝓝 (V t ω)))
    (hW : ∀ n, IsStronglyPredictable 𝓕 (W n)) {ρ : Ω → WithTop ι} (hρ : IsStoppingTime 𝓕 ρ)
    (hWU : Tendsto (fun n ↦ P.controlNormSq A ρ (W n - U n)) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n ↦ P.controlNormSq A (fun ω ↦ min (ρ ω) (controlTime A V k ω)) (W n - V))
      atTop (𝓝 0) := by
  -- `U n - V` tends to `0` at the localizing time of `V`, by dominated convergence
  have h_UV : Tendsto (fun n ↦ P.controlNormSq A (controlTime A V k) (U n - V)) atTop (𝓝 0) := by
    refine Tendsto.congr (fun n ↦ hA.lintegral_controlMeasure_controlTime_eq hV
      ((hU n).sub hV.isStronglyPredictable) k) ?_
    refine tendsto_lintegral_eNorm_sq_of_dominated_convergence (φ := fun q ↦ ‖V q.1 q.2‖) ?_
      (.of_forall fun n ↦
        ((measurable_eNorm_sub (hU n) hV.isStronglyPredictable).pow_const 2).aemeasurable)
      (.of_forall fun n ↦ ae_of_all _ fun q ↦ ?_)
      (ae_of_all _ fun q ↦ by simpa using (h_lim q.1 q.2).sub_const (V q.1 q.2))
    · simp only [eNorm_norm]
      rw [hA.lintegral_controlMeasure_controlTime_eq hV hV.isStronglyPredictable]
      exact ne_top_of_le_ne_top (by finiteness) (controlNormSq_controlTime_le P A V k)
    · obtain h | h := hUV n q.1 q.2 <;> simp [h]
  simpa only [sub_add_sub_cancel] using P.tendsto_controlNormSq_add
    hA.measurable_stieltjesMeasureOfMono (hρ.min (hA.isStoppingTime_controlTime hV k)).measurable'
    (fun n ↦ measurable_eNorm_sub (hW n) (hU n))
    (fun n ↦ measurable_eNorm_sub (hU n) hV.isStronglyPredictable)
    (hWU.controlNormSq_of_le (ae_of_all _ fun ω ↦ min_le_left _ _))
    (h_UV.controlNormSq_of_le (ae_of_all _ fun ω ↦ min_le_right _ _))

omit [CompleteSpace F] in
/-- Bounded predictable processes `U n` are approximated by simple processes `W n`, with summable
squared control seminorms of `W n - U n` at the times `controlTime A 0 k`, for every `k`. -/
private theorem exists_seq_tsum_controlNormSq_sub_ne_top [IsFiniteMeasure P] {A : ι → Ω → ℝ}
    (hA : B.IsControlProcess X A 𝓕 P) {U : ℕ → ι → Ω → E}
    (hU : ∀ n, IsStronglyPredictable 𝓕 (U n)) (hU_le : ∀ n, ∃ C : ℝ, ∀ t ω, ‖U n t ω‖ ≤ C) :
    ∃ W : ℕ → SimpleProcess E 𝓕, ∀ k, ∑' n,
      P.controlNormSq A (controlTime A (0 : ι → Ω → E) k) (⇑(W n) - U n) ≠ ∞ := by
  have h_fin (k : ℕ) := hA.isFiniteMeasure_controlMeasure_controlTime (.zero (E := E)) k
  obtain ⟨W, hW⟩ := SimpleProcess.exists_seq_forall_eLpNorm_sub_le_of_norm_le
    (ν := fun k ↦ P.controlMeasure A (controlTime A (0 : ι → Ω → E) k)) one_le_two
    ENNReal.ofNat_ne_top hU hU_le (ε := fun n ↦ 2⁻¹ ^ n) (by simp)
  refine ⟨W, fun k ↦ ?_⟩
  obtain ⟨C, hC, hCW⟩ := hW k
  have h_pred (n : ℕ) : IsStronglyPredictable 𝓕 (⇑(W n) - U n) :=
    (W n).isStronglyPredictable.sub (hU n)
  refine ne_top_of_le_ne_top (b := ∑' n : ℕ, C ^ 2 * 4⁻¹ ^ n) ?_ (tsum_le_tsum fun n ↦ ?_)
  · rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (by finiteness) (tsum_geometric_lt_top.2 (by norm_num)).ne
  · have h_pow : ((2⁻¹ : ℝ≥0∞) ^ n) ^ 2 = 4⁻¹ ^ n := by
      rw [pow_right_comm (2⁻¹ : ℝ≥0∞) n 2, ← ENNReal.inv_pow]
      norm_num
    rw [← hA.lintegral_controlMeasure_controlTime_eq .zero (h_pred n), ← h_pow, ← mul_pow]
    refine le_trans ?_ (pow_le_pow_left₀ zero_le (hCW n) 2)
    exact (eLpNorm_two_sq_eq_lintegral ((h_pred n).stronglyMeasurable_uncurry.mono
      𝓕.predictable_le_prod).aestronglyMeasurable).ge

/-- On a path, let `U n → V` with `‖U n‖ ≤ ‖V‖`, where `V` is Stieltjes integrable against `X`, and
let `A` dominate `‖B‖ |X|` together with its Stieltjes measure. If the simple processes `W n`
satisfy `A_{τ-} ∫_{(⊥, τ)} ‖W n - U n‖² dA → 0`, then their elementary integrals converge to the
Stieltjes integral of `V` at every time `t < τ`. -/
private theorem HasFiniteVariation.tendsto_integral_apply [CompleteSpace G]
    (hX : HasFiniteVariation X) (hVX : StieltjesIntegrable V X) {U : ℕ → ι → Ω → E}
    (hU : ∀ n ω, StronglyMeasurable (U n · ω)) (hU_le : ∀ n t ω, ‖U n t ω‖ ≤ ‖V t ω‖)
    {ω : Ω} (hU_lim : ∀ t, Tendsto (U · t ω) atTop (𝓝 (V t ω))) {W : ℕ → SimpleProcess E 𝓕}
    {A : ι → Ω → ℝ} (hA : ∀ s, ‖B‖ * TauCeti.variationProcess X ⊥ s ω ≤ A s ω)
    (hdA : stieltjesMeasureOfMono (fun s ↦ ‖B‖ * TauCeti.variationProcess X ⊥ s ω) ≤
      stieltjesMeasureOfMono (A · ω)) {τ : Ω → WithTop ι} {t : ι} (ht : (t : WithTop ι) < τ ω)
    (h : Tendsto (fun n ↦ leftValue A τ ω *
      ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, ‖(⇑(W n) - U n) s ω‖ₑ ^ 2
        ∂stieltjesMeasureOfMono (A · ω)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (W n ●[B] X) t ω) atTop (𝓝 (stieltjesIntegralProcess B V X t ω)) := by
  have hUX (n : ℕ) : StieltjesIntegrable (U n) X := hVX.mono (hU n) (hU_le n)
  -- the integrals of `W n - U n` tend to `0` by the control inequality
  have h₁ : Tendsto (fun n ↦ stieltjesIntegralProcess B (⇑(W n) - U n) X t ω) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_eNorm_tendsto_zero, ← ENNReal.tendsto_pow_nhds_zero_iff two_ne_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun n ↦ hX.eNorm_stieltjesIntegralProcess_sq_le B _ hA hdA ht
  -- those of `U n` tend to the integral of `V` by dominated convergence
  have h₂ : Tendsto (fun n ↦ stieltjesIntegralProcess B (U n) X t ω) atTop
      (𝓝 (stieltjesIntegralProcess B V X t ω)) :=
    (hX.tendstoUniformlyOn_stieltjesIntegralProcess (T := t) (fun s ↦ ‖V s ω‖)
      (.of_forall fun n ↦ (hU n ω).aestronglyMeasurable)
      (.of_forall fun n ↦ ae_of_all _ fun s ↦ hU_le n s ω) (stieltjesIntegrable_iff.1 hVX ω t).norm
      (ae_of_all _ hU_lim)).tendsto_at self_mem_Iic
  simpa only [stieltjesIntegralProcess_sub_left ((W _).stieltjesIntegrable hX) (hUX _),
    hX.stieltjesIntegralProcess_simpleProcess, Pi.sub_apply, sub_add_cancel, zero_add]
    using h₁.add h₂

/-- **The stochastic integral against a process of finite variation is the Stieltjes integral.** For
a finite measure, let `X` be strongly adapted with finite variation, and let `V` be `X`-integrable
and Stieltjes integrable against `X`. Then the stochastic integral of `V` against `X` is
indistinguishable from the integral defined path by path. -/
theorem HasFiniteVariation.stochIntegral_indist_stieltjesIntegralProcess [CompleteSpace G]
    [IsFiniteMeasure P] (hX : HasFiniteVariation X) (hX_adapted : StronglyAdapted 𝓕 X)
    (hV : B.IsStochIntegrable V X 𝓕 P) (hVX : StieltjesIntegrable V X) :
    B.stochIntegral V X 𝓕 P ≡ᵐ[P] stieltjesIntegralProcess B V X := by
  obtain ⟨A₀, hA₀, hV₀⟩ := isStochIntegrable_iff.1 hV
  have hA₁ := hX.isControlProcess hX_adapted B P
  set A₁ : ι → Ω → ℝ := fun t ω ↦ ‖B‖ * TauCeti.variationProcess X ⊥ t ω
  have hA := hA₀.add_right hA₁.adapted hA₁.nonneg hA₁.monotone hA₁.isRightContinuous
  have h_dA (ω : Ω) : stieltjesMeasureOfMono ((A₀ + A₁) · ω) =
      stieltjesMeasureOfMono (A₀ · ω) + stieltjesMeasureOfMono (A₁ · ω) :=
    (hA₀.monotone ω).stieltjesMeasureOfMono_add (hA₀.isRightContinuous ω) (hA₁.monotone ω)
      (hA₁.isRightContinuous ω)
  -- `ρ k` is the first time at which `A₀ + A₁` reaches `k`, and `U n` are truncations of `V`
  let ρ (k : ℕ) : Ω → WithTop ι := controlTime (A₀ + A₁) (0 : ι → Ω → E) k
  have hρ (k : ℕ) : IsStoppingTime 𝓕 (ρ k) := hA.isStoppingTime_controlTime .zero k
  have hρ_lt (ω : Ω) (t : ι) : ∀ᶠ k in atTop, t < ρ k ω :=
    eventually_lt_controlTime (hA.monotone ω) (fun _ ↦ by simp) t
  obtain ⟨U, hU, hUV, hU_n, hU_le, hU_lim⟩ :=
    hV₀.isStronglyPredictable.exists_seq_tendsto_norm_le
  obtain ⟨W, hW⟩ := exists_seq_tsum_controlNormSq_sub_ne_top hA hU fun n ↦ ⟨n, hU_n n⟩
  refine (hA₀.indist_stochIntegral_of_tendsto (fun t ↦ ((hX_adapted t).mono
    (𝓕.le t)).aestronglyMeasurable) (ae_of_all _ hX.isRightContinuous) hV₀ (W := W)
    (ρ := fun k ω ↦ min (ρ k ω) (controlTime A₀ V k ω))
    (fun k ↦ (hρ k).min (hA₀.isStoppingTime_controlTime hV₀ k)) (ae_of_all _ fun ω t ↦ ?_)
    (fun k ↦ ?_) ?_).symm
  · obtain ⟨k, hk, hk'⟩ := ((hρ_lt ω t).and
      (eventually_lt_controlTime (hA₀.monotone ω) (hV₀.lintegral_ne_top ω) t)).exists
    exact ⟨k, lt_min hk hk'⟩
  · -- the simple processes approximate `V` for the control process `A₀`
    refine tendsto_controlNormSq_min_sub hA₀ hV₀ hU hUV hU_lim
      (fun n ↦ (W n).isStronglyPredictable) (hρ k) ?_ k
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top (hW k)) (fun _ ↦ zero_le) fun n ↦
        Measure.controlNormSq_le_of_le
          (ae_of_all _ fun ω t ↦ le_add_of_nonneg_right (hA₁.nonneg t ω))
          (ae_of_all _ fun ω ↦ h_dA ω ▸ Measure.le_add_right le_rfl) _
  · -- their elementary integrals converge to the Stieltjes integral of `V`
    filter_upwards [ae_all_iff.2 fun k ↦ Measure.ae_tendsto_of_tsum_controlNormSq_ne_top
      (fun t ↦ (hA.adapted t).mono (𝓕.le t) le_rfl) hA.monotone hA.isRightContinuous
      (hρ k).measurable' (fun n ↦ measurable_eNorm_sub (W n).isStronglyPredictable (hU n))
      (hW k)] with ω hω t
    obtain ⟨k, hk⟩ := (hρ_lt ω t).exists
    exact hX.tendsto_integral_apply hVX (fun n _ ↦ (hU n).stronglyMeasurable_path) hU_le
      (hU_lim · ω) (fun s ↦ le_add_of_nonneg_left (hA₀.nonneg s ω))
      (h_dA ω ▸ Measure.le_add_left le_rfl) hk (hω k)

omit [CompleteSpace F] in
/-- If `X` is strongly adapted with finite variation, a predictable process `V` such that
`∫_{(⊥, t]} ‖V‖² d|X| < ∞` for all `t`, on every path, is `X`-integrable. -/
theorem HasFiniteVariation.isStochIntegrable (hX : HasFiniteVariation X)
    (hX_adapted : StronglyAdapted 𝓕 X)
    (hV : IsControlIntegrable 𝓕 (TauCeti.variationProcess X ⊥) V) (B : E →L[ℝ] F →L[ℝ] G)
    (P : Measure Ω) : B.IsStochIntegrable V X 𝓕 P :=
  (hX.isControlProcess hX_adapted B P).isStochIntegrable (hV.const_mul_control (norm_nonneg B))

/-- For a finite measure, let `X` be strongly adapted with finite variation, and let `V` be
predictable with `∫_{(⊥, t]} ‖V‖² d|X| < ∞` for all `t`, on every path. Then the stochastic integral
of `V` against `X` is indistinguishable from the Stieltjes integral. -/
theorem HasFiniteVariation.stochIntegral_indist_of_isControlIntegrable [CompleteSpace G]
    [IsFiniteMeasure P] (hX : HasFiniteVariation X) (hX_adapted : StronglyAdapted 𝓕 X)
    (hV : IsControlIntegrable 𝓕 (TauCeti.variationProcess X ⊥) V) :
    B.stochIntegral V X 𝓕 P ≡ᵐ[P] stieltjesIntegralProcess B V X :=
  hX.stochIntegral_indist_stieltjesIntegralProcess hX_adapted
    (hX.isStochIntegrable hX_adapted hV B P) (hX.stieltjesIntegrable_of_isControlIntegrable hV)

/-- For a finite measure, the stochastic integral of a predictable process with paths bounded on
each interval `[⊥, t]`, against a strongly adapted process of finite variation, is indistinguishable
from the Stieltjes integral. -/
theorem HasFiniteVariation.stochIntegral_indist_of_bddAbove [CompleteSpace G] [IsFiniteMeasure P]
    (hX : HasFiniteVariation X) (hX_adapted : StronglyAdapted 𝓕 X) (hV : IsStronglyPredictable 𝓕 V)
    (h : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) :
    B.stochIntegral V X 𝓕 P ≡ᵐ[P] stieltjesIntegralProcess B V X :=
  hX.stochIntegral_indist_of_isControlIntegrable hX_adapted (hV.isControlIntegrable_of_bddAbove h)

end TauCeti

/-- **The stochastic integral in discrete time.** On `ℕ`, for a finite measure, the stochastic
integral of any predictable process `V` against any strongly adapted process `X` is the discrete
transform `∑ k ∈ (0, n], B(V k, X k - X (k - 1))`. -/
theorem MeasureTheory.StronglyAdapted.stochIntegral_nat_indist [NormedSpace ℝ E] [NormedSpace ℝ F]
    [NormedSpace ℝ G] [CompleteSpace G] [IsFiniteMeasure P] {𝓕 : Filtration ℕ mΩ} {X : ℕ → Ω → F}
    {V : ℕ → Ω → E} {B : E →L[ℝ] F →L[ℝ] G} (hX : StronglyAdapted 𝓕 X)
    (hV : IsStronglyPredictable 𝓕 V) :
    B.stochIntegral V X 𝓕 P ≡ᵐ[P]
      fun n ω ↦ ∑ k ∈ Finset.Ioc 0 n, B (V k ω) (X k ω - X (k - 1) ω) := by
  have hX_fv := TauCeti.hasFiniteVariation_of_locallyFiniteOrder X
  refine (hX_fv.stochIntegral_indist_of_isControlIntegrable hX
    hV.isControlIntegrable_of_locallyFiniteOrderBot).trans (.of_forall fun ω n ↦ ?_)
  rw [TauCeti.stieltjesIntegralProcess_apply, TauCeti.stieltjesIntegral_nat]
