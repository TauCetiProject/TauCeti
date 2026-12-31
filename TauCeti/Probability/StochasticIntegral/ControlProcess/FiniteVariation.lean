/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Stieltjes.FiniteVariation
public import TauCeti.Probability.Process.Stieltjes.VectorMeasure
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Basic
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Integrable

/-!
# Control processes of processes with finite variation

Let `X` be a strongly adapted process with finite variation (`TauCeti.HasFiniteVariation`), and
`|X|` its variation process `TauCeti.variationProcess X ⊥`. This file proves that `‖B‖ |X|` is a
control process of `X` for every continuous bilinear map `B`
(`ContinuousLinearMap.IsControlProcess`), and so is `‖B‖ (1 + |X|)`, whose left value at a time
`τ > ⊥` is at least `‖B‖` (`TauCeti.ofReal_le_leftValue_const_mul_one_add`). There is no
integrability assumption, and the control process depends neither on the measure nor, apart from the
strong adaptedness of `X`, on the filtration.

Only the domination of the increments of `X` by those of `|X|` matters: both statements follow from
the criterion on increments `MeasureTheory.Adapted.isControlProcess_of_norm_sub_le`.

The same inequality holds for the pathwise Stieltjes integrals `∫_{(⊥, t]} B(V, dX)` of an arbitrary
process `V`, and not only for the elementary integrals of simple processes.

## Main statements

* `TauCeti.HasFiniteVariation.isControlProcess`: `‖B‖ |X|` is a control process of a strongly
  adapted process `X` with finite variation.
* `TauCeti.HasFiniteVariation.isControlProcess_one_add`: so is `‖B‖ (1 + |X|)`.
* `TauCeti.HasFiniteVariation.stieltjesIntegrable_of_isControlIntegrable`: a predictable process `V`
  such that `∫_{(⊥, t]} ‖V‖² d|X| < ∞` for all `t`, on every path, is Stieltjes integrable against
  `X`.
* `LocallyBoundedVariationOn.eNorm_stieltjesIntegralProcess_sq_le`: on a right-continuous path of
  locally bounded variation, the control inequality for the Stieltjes integral process and any `A`
  which dominates `‖B‖ |X|` together with its Stieltjes measure.
* `TauCeti.lintegral_iSup_eNorm_setIntegral_stieltjesMeasure_sq_le`: the control inequality of
  `‖B‖ |X|` for the pathwise Stieltjes integrals against `X`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, 23.9.

## Provenance

The control processes `‖B‖ |X|` and `‖B‖ (1 + |X|)` are adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne, by Rémy
Degenne: file `BrownianMotion/Integral/ControlFiniteVariation.lean`
(`HasFiniteVariation.isControlProcess` and `HasFiniteVariation.isControlProcess_one_add`). Here they
are deduced from the criterion on increments, and no completeness is assumed. The criterion
`HasFiniteVariation.stieltjesIntegrable_of_isControlIntegrable` is adapted from
`HasFiniteVariation.integrable_stieltjesMeasureIic` in
`BrownianMotion/Integral/FiniteVariationIntegral.lean`, at the same commit and by the same author.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal TauCeti.SimpleProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}

variable [CompactIccSpace ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace TauCeti

variable {X : ι → Ω → F}

namespace HasFiniteVariation

/-- **Control process of a process with finite variation.** If `X` is strongly adapted with finite
variation, and `|X|` is its variation process from `⊥`, then `‖B‖ |X|` is a control process of
`X`. -/
theorem isControlProcess (hX : HasFiniteVariation X) (hX_adapted : StronglyAdapted 𝓕 X)
    (B : E →L[ℝ] F →L[ℝ] G) (P : Measure Ω) :
    B.IsControlProcess X (fun t ω ↦ ‖B‖ * TauCeti.variationProcess X ⊥ t ω) 𝓕 P := by
  have hV : HasFiniteVariation (TauCeti.variationProcess X ⊥) := hX.variationProcess ⊥
  have h_mono (ω : Ω) := (hX.locallyBoundedVariationOn ω).monotone_variationProcess ⊥
  refine Adapted.isControlProcess_of_norm_sub_le
    (fun t ↦ (hX_adapted.variationProcess hX.isRightContinuous t).measurable)
    (fun t ω ↦ variationProcess_nonneg bot_le) h_mono hV.isRightContinuous
    (ae_of_all _ fun ω s t hst ↦ ?_) B
  have h := (hX.locallyBoundedVariationOn ω).edist_le_ofReal_variationProcess_sub ⊥ hst
  rwa [edist_comm, edist_dist, ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (h_mono ω hst)),
    dist_eq_norm] at h

/-- If `X` is strongly adapted with finite variation, and `|X|` is its variation process from `⊥`,
then `‖B‖ (1 + |X|)` is a control process of `X`. Its left value at a time `τ > ⊥` is at least
`‖B‖`, by `TauCeti.ofReal_le_leftValue_const_mul_one_add`. -/
theorem isControlProcess_one_add (hX : HasFiniteVariation X) (hX_adapted : StronglyAdapted 𝓕 X)
    (B : E →L[ℝ] F →L[ℝ] G) (P : Measure Ω) :
    B.IsControlProcess X (fun t ω ↦ ‖B‖ * (1 + TauCeti.variationProcess X ⊥ t ω)) 𝓕 P := by
  simpa only [mul_add, mul_one, add_comm] using
    (hX.isControlProcess hX_adapted B P).add_const (norm_nonneg B)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- If `V` is predictable and `∫_{(⊥, t]} ‖V‖² d|X| < ∞` for all `t`, on every path, then `V` is
Stieltjes integrable against `X`. -/
theorem stieltjesIntegrable_of_isControlIntegrable [CompleteSpace F] {V : ι → Ω → E}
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

end HasFiniteVariation

/-- **The control inequality for Stieltjes integrals, on a path.** On a right-continuous path of `X`
of locally bounded variation, let `|X|` be its variation process from `⊥`. If `t < τ`,
`‖B‖ |X|_t ≤ A_t` and `d(‖B‖ |X|) ≤ dA`, then
`‖∫_{(⊥, t]} B(V, dX)‖² ≤ A_{τ-} ∫_{(⊥, τ)} ‖V‖² dA`. -/
theorem _root_.LocallyBoundedVariationOn.eNorm_stieltjesIntegralProcess_sq_le [CompleteSpace F]
    {ω : Ω} (hX : LocallyBoundedVariationOn (X · ω) univ) (hX_rc : IsRightContinuous (X · ω))
    (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E) {A : ι → Ω → ℝ} {τ : Ω → WithTop ι} {t : ι}
    (hA : ‖B‖ * TauCeti.variationProcess X ⊥ t ω ≤ A t ω)
    (hdA : stieltjesMeasureOfMono (fun s ↦ ‖B‖ * TauCeti.variationProcess X ⊥ s ω) ≤
      stieltjesMeasureOfMono (A · ω)) (ht : (t : WithTop ι) < τ ω) :
    ‖B.stieltjesIntegralProcess V X t ω‖ₑ ^ 2 ≤ leftValue A τ ω *
      ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, ‖V s ω‖ₑ ^ 2
        ∂stieltjesMeasureOfMono (A · ω) := by
  have h_sub : Ioc ⊥ t ⊆ {s | ⊥ < s ∧ (s : WithTop ι) < τ ω} :=
    fun s hs ↦ ⟨hs.1, (WithTop.coe_le_coe.2 hs.2).trans_lt ht⟩
  rw [B.stieltjesIntegralProcess_apply, stieltjesIntegral_def, hX.stieltjesMeasureIic_eq]
  calc _ ≤ ‖B‖ₑ ^ 2 * ENNReal.ofReal (TauCeti.variationProcess X ⊥ t ω) *
        ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂stieltjesMeasureOfMono (TauCeti.variationProcess X ⊥ · ω) :=
        hX.eNorm_setIntegral_stieltjesMeasure_sq_le hX_rc _ _ B
    _ = ENNReal.ofReal (‖B‖ * TauCeti.variationProcess X ⊥ t ω) * ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2
          ∂stieltjesMeasureOfMono (fun s ↦ ‖B‖ * TauCeti.variationProcess X ⊥ s ω) := by
        rw [stieltjesMeasureOfMono_const_mul (norm_nonneg B), Measure.restrict_smul,
          lintegral_smul_measure, ENNReal.ofReal_mul (norm_nonneg B), ofReal_norm, smul_eq_mul]
        ring
    _ ≤ _ := by
        gcongr
        exact (ENNReal.ofReal_le_ofReal hA).trans (le_leftValue ht)

/-- **The control inequality for pathwise Stieltjes integrals.** Let `X` have paths of locally
bounded variation, almost surely right-continuous, and `|X|` be its variation process from `⊥`. For
every process `V` and every random time `τ`, `E[sup_{t < τ} ‖∫_{(⊥, t]} B(V, dX)‖²]` is at most the
squared control seminorm of `V` for `‖B‖ |X|`. The integral at time `t` is taken against the
Stieltjes measure of the path of `X` stopped at `t`. No measurability is required: both sides are
lower Lebesgue integrals, and a pathwise integral is `0` where `V` is not integrable. -/
theorem lintegral_iSup_eNorm_setIntegral_stieltjesMeasure_sq_le [CompleteSpace F]
    (hX_bv : ∀ ω, LocallyBoundedVariationOn (X · ω) univ)
    (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E)
    (τ : Ω → WithTop ι) :
    ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω),
        ‖∫ᵛ s in Ioc ⊥ t, V s ω
          ∂[B; ((hX_bv ω).boundedVariationOn_comp_min t).stieltjesMeasure]‖ₑ ^ 2 ∂P ≤
      P.controlNormSq (fun t ω ↦ ‖B‖ * variationProcess X ⊥ t ω) τ V := by
  refine Measure.lintegral_iSup_le_controlNormSq_const_mul (norm_nonneg B) ?_
  filter_upwards [hX_rc] with ω hω t _
  rw [ofReal_norm B]
  exact (hX_bv ω).eNorm_setIntegral_stieltjesMeasure_sq_le hω _ (V · ω) B

end TauCeti
