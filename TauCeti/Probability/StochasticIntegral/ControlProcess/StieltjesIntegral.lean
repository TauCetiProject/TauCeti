/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Stieltjes.FiniteVariation
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Integral
import TauCeti.Probability.Process.SimpleProcess.Stieltjes
import TauCeti.Probability.StochasticIntegral.ControlProcess.FiniteVariation
import TauCeti.Topology.Instances.ENNReal

/-!
# The stochastic integral against a process of finite variation

Let `X` be a strongly adapted process of finite variation with values in a Banach space `F`, and let
`B` be a continuous bilinear map with values in a Banach space `G`. Two integrals `∫ B(V, dX)` of a
predictable process `V` are available: the stochastic integral `ContinuousLinearMap.stochIntegral`,
an almost sure limit of elementary integrals of simple processes, and the Stieltjes integral process
`ContinuousLinearMap.stieltjesIntegralProcess`, defined path by path. This file proves that, for a
finite measure, they are indistinguishable whenever both exist, that is, when `V` is `X`-integrable
and almost surely its path is integrable for the path of `X`. The completeness of `G` is needed:
otherwise the Stieltjes integral is `0` by convention, while the elementary integrals of simple
processes are not.

An `X`-integrable process need not be Stieltjes integrable against `X`: if `X` is also a martingale,
the stochastic integral can exist thanks to cancellations between its jumps. Both integrals exist if
`∫_{(⊥, t]} ‖V‖² d|X| < ∞` for all `t`, on every path, where `|X|` is the variation process of `X`,
and in particular if the paths of `V` are bounded on each interval `[⊥, t]`. On `ℕ` both exist for
every predictable `V`, and almost surely the stochastic integral is equal, at all times `n`, to the
discrete transform `∑ k ∈ (0, n], B(V k, X k - X (k - 1))`.

## Main statements

* `TauCeti.HasFiniteVariation.stochIntegral_indist_stieltjesIntegralProcess`: the stochastic
  integral against `X` is the Stieltjes integral process, when both exist.
* `TauCeti.HasFiniteVariation.stochIntegral_indist_of_isControlIntegrable`: the case of a
  predictable process with `∫_{(⊥, t]} ‖V‖² d|X| < ∞`.
* `TauCeti.HasFiniteVariation.stochIntegral_indist_of_bddAbove`: the case of a predictable process
  with paths bounded on each interval `[⊥, t]`.
* `MeasureTheory.StronglyAdapted.stochIntegral_nat_indist`: the stochastic integral on `ℕ` is
  indistinguishable from the discrete transform.

## Proof

Let `A₀` be a control process of `X` for which `V` is integrable. Then `A = A₀ + ‖B‖ |X|` is also a
control process of `X`, but `V` need not be integrable for it. The Stieltjes integrals satisfy, on
each path, the control inequality `‖∫_{(⊥, t]} B(U, dX)‖² ≤ A_{τ-} ∫_{(⊥, τ)} ‖U‖² dA` for `t < τ`.
Truncate `V` to bounded processes `V n`, and choose simple processes `W n` such that the squared
control seminorms of `W n - V n` for `A` are summable in `n`, at each of the times at which `A`
reaches an integer.

* The squared control seminorms of `W n - V n` for `A₀` are at most those for `A`, and those of
  `V n - V` for `A₀` tend to `0` at the localizing times of `V`. So the `W n` approximate `V` for
  `A₀`, and an almost sure limit of their elementary integrals is the stochastic integral of `V`.
* The elementary integrals of the `W n` are their Stieltjes integrals. By the summability and the
  control inequality for `A`, almost surely their differences with the Stieltjes integrals of the
  `V n` tend to `0`. By dominated convergence, the latter converge to that of `V` on every path on
  which `V` is integrable for the path of `X`, hence almost surely.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, 24.4.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Integral/FiniteVariationIntegral.lean` by Rémy Degenne, declaration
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

section Integrability

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [CompactIccSpace ι]
  [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

omit [CompleteSpace F] in
/-- If `X` is strongly adapted with finite variation, a predictable process `V` such that
`∫_{(⊥, t]} ‖V‖² d|X| < ∞` for all `t`, on every path, is `X`-integrable. -/
theorem HasFiniteVariation.isStochIntegrable {𝓕 : Filtration ι mΩ}
    (hX : HasFiniteVariation X) (hX_adapted : StronglyAdapted 𝓕 X)
    (hV : IsControlIntegrable 𝓕 (TauCeti.variationProcess X ⊥) V) (B : E →L[ℝ] F →L[ℝ] G)
    (P : Measure Ω) : B.IsStochIntegrable V X 𝓕 P :=
  (hX.isControlProcess hX_adapted B P).isStochIntegrable (hV.const_mul_control (norm_nonneg B))

end Integrability

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ}
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] {B : E →L[ℝ] F →L[ℝ] G}

/-- On a path, let `U n → V` with `‖U n‖ ≤ ‖V‖`, where the `U n` have strongly measurable paths and
the path of `V` is integrable, up to every time, for the variation of the Stieltjes measure of the
path of `X`, and let `A` dominate `‖B‖ |X|` together with its Stieltjes
measure. If the simple processes `W n` satisfy `A_{τ-} ∫_{(⊥, τ)} ‖W n - U n‖² dA → 0`, then their
elementary integrals converge to the Stieltjes integral of `V` at every time `t < τ`. -/
private theorem HasFiniteVariation.tendsto_integral_apply [CompleteSpace G]
    (hX : HasFiniteVariation X) {ω : Ω}
    (hVX : ∀ s, (stieltjesMeasureIic (X · ω) s).Integrable (V · ω)) {U : ℕ → ι → Ω → E}
    (hU : ∀ n ω, StronglyMeasurable (U n · ω)) (hU_le : ∀ n t ω, ‖U n t ω‖ ≤ ‖V t ω‖)
    (hU_lim : ∀ t, Tendsto (U · t ω) atTop (𝓝 (V t ω))) {W : ℕ → SimpleProcess E 𝓕}
    {A : ι → Ω → ℝ} (hA : ∀ s, ‖B‖ * TauCeti.variationProcess X ⊥ s ω ≤ A s ω)
    (hdA : stieltjesMeasureOfMono (fun s ↦ ‖B‖ * TauCeti.variationProcess X ⊥ s ω) ≤
      stieltjesMeasureOfMono (A · ω)) {τ : Ω → WithTop ι} {t : ι} (ht : (t : WithTop ι) < τ ω)
    (h : Tendsto (fun n ↦ leftValue A τ ω *
      ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, ‖(⇑(W n) - U n) s ω‖ₑ ^ 2
        ∂stieltjesMeasureOfMono (A · ω)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (W n ●[B] X) t ω) atTop (𝓝 (B.stieltjesIntegralProcess V X t ω)) := by
  have hUX (n : ℕ) (s : ι) : (stieltjesMeasureIic (X · ω) s).Integrable (U n · ω) :=
    (hVX s).norm.mono' (hU n ω).aestronglyMeasurable (ae_of_all _ fun r ↦ hU_le n r ω)
  -- the integrals of `W n - U n` tend to `0` by the control inequality
  have h₁ : Tendsto (fun n ↦ B.stieltjesIntegralProcess (⇑(W n) - U n) X t ω) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_eNorm_tendsto_zero, ← ENNReal.tendsto_pow_nhds_zero_iff two_ne_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun n ↦ (hX.locallyBoundedVariationOn ω).eNorm_stieltjesIntegralProcess_sq_le
        (hX.isRightContinuous ω) B _ (hA t) hdA ht
  -- those of `U n` tend to the integral of `V` by dominated convergence
  have h₂ : Tendsto (fun n ↦ B.stieltjesIntegralProcess (U n) X t ω) atTop
      (𝓝 (B.stieltjesIntegralProcess V X t ω)) :=
    (hX.tendstoUniformlyOn_stieltjesIntegralProcess (T := t) (fun s ↦ ‖V s ω‖)
      (.of_forall fun n ↦ (hU n ω).aestronglyMeasurable)
      (.of_forall fun n ↦ ae_of_all _ fun s ↦ hU_le n s ω) (hVX t).norm
      (ae_of_all _ hU_lim)).tendsto_at self_mem_Iic
  have h_sub (n : ℕ) : B.stieltjesIntegralProcess (⇑(W n) - U n) X t ω =
      B.stieltjesIntegralProcess (W n) X t ω - B.stieltjesIntegralProcess (U n) X t ω := by
    simp only [stieltjesIntegralProcess_apply]
    exact stieltjesIntegral_sub (stieltjesIntegrable_iff.1 ((W n).stieltjesIntegrable X) ω t)
      (hUX n t)
  simpa only [h_sub, hX.stieltjesIntegralProcess_simpleProcess, sub_add_cancel, zero_add]
    using h₁.add h₂

/-- **The stochastic integral against a process of finite variation is the Stieltjes integral.** For
a finite measure, let `X` be strongly adapted with finite variation, and let `V` be `X`-integrable
and such that almost surely the path of `V` is integrable, up to every time, for the variation of
the Stieltjes measure of the path of `X`. If the space `F` of values of `X` and the space `G` of
values of the integral are complete, then the stochastic integral of `V` against `X` is
indistinguishable from the integral defined path by path. -/
theorem HasFiniteVariation.stochIntegral_indist_stieltjesIntegralProcess [CompleteSpace G]
    [IsFiniteMeasure P] (hX : HasFiniteVariation X) (hX_adapted : StronglyAdapted 𝓕 X)
    (hV : B.IsStochIntegrable V X 𝓕 P)
    (hVX : ∀ᵐ ω ∂P, ∀ t, (stieltjesMeasureIic (X · ω) t).Integrable (V · ω)) :
    B.stochIntegral V X 𝓕 P ≡ᵐ[P] B.stieltjesIntegralProcess V X := by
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
  obtain ⟨W, hW⟩ := hA.exists_seq_tsum_controlNormSq_sub_ne_top hU fun n ↦ ⟨n, hU_n n⟩
  refine (hA₀.indist_stochIntegral_of_tendsto (fun t ↦ ((hX_adapted t).mono
    (𝓕.le t)).aestronglyMeasurable) (ae_of_all _ hX.isRightContinuous) hV₀ (W := W)
    (ρ := fun k ω ↦ min (ρ k ω) (controlTime A₀ V k ω))
    (fun k ↦ (hρ k).min (hA₀.isStoppingTime_controlTime hV₀ k)) (ae_of_all _ fun ω t ↦ ?_)
    (fun k ↦ ?_) ?_).symm
  · obtain ⟨k, hk, hk'⟩ := ((hρ_lt ω t).and
      (eventually_lt_controlTime (hA₀.monotone ω) (hV₀.lintegral_ne_top ω) t)).exists
    exact ⟨k, lt_min hk hk'⟩
  · -- the simple processes approximate `V` for the control process `A₀`
    refine hA₀.tendsto_controlNormSq_min_controlTime_sub hV₀ k
      (fun n ↦ ((hU n).sub hV₀.isStronglyPredictable).measurable_eNorm)
      (.of_forall fun n ↦ ae_of_all _ fun q ↦ by obtain h | h := hUV n q.1 q.2 <;> simp [h])
      (ae_of_all _ fun q ↦ hU_lim q.1 q.2)
      (fun n ↦ ((W n).isStronglyPredictable.sub (hU n)).measurable_eNorm) (hρ k).measurable' ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top (hW k)) (fun _ ↦ zero_le) fun n ↦
        Measure.controlNormSq_le_of_le
          (ae_of_all _ fun ω t ↦ le_add_of_nonneg_right (hA₁.nonneg t ω))
          (ae_of_all _ fun ω ↦ h_dA ω ▸ Measure.le_add_right le_rfl) _
  · -- their elementary integrals converge to the Stieltjes integral of `V`
    filter_upwards [ae_all_iff.2 fun k ↦ Measure.ae_tendsto_of_tsum_controlNormSq_ne_top
      (fun t ↦ (hA.adapted t).mono (𝓕.le t) le_rfl) hA.monotone hA.isRightContinuous
      (hρ k).measurable' (fun n ↦ ((W n).isStronglyPredictable.sub (hU n)).measurable_eNorm)
      (hW k), hVX] with ω hω hVXω t
    obtain ⟨k, hk⟩ := (hρ_lt ω t).exists
    exact hX.tendsto_integral_apply hVXω (fun n _ ↦ (hU n).stronglyMeasurable_path) hU_le
      (hU_lim · ω) (fun s ↦ le_add_of_nonneg_left (hA₀.nonneg s ω))
      (h_dA ω ▸ Measure.le_add_left le_rfl) hk (hω k)

/-- For a finite measure and complete spaces `F` and `G`, let the `F`-valued process `X` be strongly
adapted with finite variation, and let `V` be predictable with `∫_{(⊥, t]} ‖V‖² d|X| < ∞` for all
`t`, on every path. Then the `G`-valued stochastic integral of `V` against `X` is indistinguishable
from the Stieltjes integral. -/
theorem HasFiniteVariation.stochIntegral_indist_of_isControlIntegrable [CompleteSpace G]
    [IsFiniteMeasure P] (hX : HasFiniteVariation X) (hX_adapted : StronglyAdapted 𝓕 X)
    (hV : IsControlIntegrable 𝓕 (TauCeti.variationProcess X ⊥) V) :
    B.stochIntegral V X 𝓕 P ≡ᵐ[P] B.stieltjesIntegralProcess V X :=
  hX.stochIntegral_indist_stieltjesIntegralProcess hX_adapted
    (hX.isStochIntegrable hX_adapted hV B P)
    (ae_of_all _ (stieltjesIntegrable_iff.1 (hX.stieltjesIntegrable_of_isControlIntegrable hV)))

/-- For a finite measure and complete spaces `F` and `G`, the `G`-valued stochastic integral of a
predictable process with paths bounded on each interval `[⊥, t]`, against a strongly adapted
`F`-valued process of finite variation, is indistinguishable from the Stieltjes integral. -/
theorem HasFiniteVariation.stochIntegral_indist_of_bddAbove [CompleteSpace G] [IsFiniteMeasure P]
    (hX : HasFiniteVariation X) (hX_adapted : StronglyAdapted 𝓕 X) (hV : IsStronglyPredictable 𝓕 V)
    (h : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) :
    B.stochIntegral V X 𝓕 P ≡ᵐ[P] B.stieltjesIntegralProcess V X :=
  hX.stochIntegral_indist_of_isControlIntegrable hX_adapted (hV.isControlIntegrable_of_bddAbove h)

end TauCeti

/-- **The stochastic integral in discrete time.** On `ℕ`, for a finite measure and a complete space
`G`, the stochastic integral of any predictable process `V` against any strongly adapted process `X`
with values in a Banach space `F` is indistinguishable from the discrete transform: almost surely,
its value at every time `n` is `∑ k ∈ (0, n], B(V k, X k - X (k - 1))`. -/
theorem MeasureTheory.StronglyAdapted.stochIntegral_nat_indist [NormedSpace ℝ E] [NormedSpace ℝ F]
    [NormedSpace ℝ G] [CompleteSpace G] [IsFiniteMeasure P] {𝓕 : Filtration ℕ mΩ} {X : ℕ → Ω → F}
    {V : ℕ → Ω → E} {B : E →L[ℝ] F →L[ℝ] G} (hX : StronglyAdapted 𝓕 X)
    (hV : IsStronglyPredictable 𝓕 V) :
    B.stochIntegral V X 𝓕 P ≡ᵐ[P]
      fun n ω ↦ ∑ k ∈ Finset.Ioc 0 n, B (V k ω) (X k ω - X (k - 1) ω) := by
  have hX_fv := TauCeti.hasFiniteVariation_of_locallyFiniteOrder X
  refine (hX_fv.stochIntegral_indist_of_isControlIntegrable hX
    hV.isControlIntegrable_of_locallyFiniteOrderBot).trans (.of_forall fun ω n ↦ ?_)
  rw [B.stieltjesIntegralProcess_apply, TauCeti.stieltjesIntegral_nat]
