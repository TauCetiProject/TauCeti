/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Stieltjes.VectorMeasure
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Basic
import TauCeti.Probability.Process.SimpleProcess.Stieltjes

/-!
# Control processes of processes with finite variation

Let `X` be an adapted process with right-continuous paths of locally bounded variation, and `|X|`
its variation process `TauCeti.variationProcess X ⊥`. This file proves that `‖B‖ |X|` is a control
process of `X` for every continuous bilinear map `B` (`ContinuousLinearMap.IsControlProcess`), and
so is `‖B‖ (1 + |X|)`, whose left value at a time `τ > ⊥` is at least `‖B‖`
(`TauCeti.ofReal_le_leftValue_const_mul_one_add`). There is no integrability assumption, and the
control process depends neither on the measure nor, apart from the adaptedness of `X`, on the
filtration.

Only the domination of the increments of `X` by those of `|X|` matters: if `A` is an adapted
process with nonnegative, nondecreasing and right-continuous paths such that
`‖X_t - X_s‖ ≤ A_t - A_s` for `s ≤ t`, then `‖B‖ A` is a control process of `X`. This form applies
without computing a variation, for instance to a process with Lipschitz paths or to a process in
discrete time.

The same inequality holds for the pathwise Stieltjes integrals `∫_{(⊥, t]} B(V, dX)` of an arbitrary
process `V`, and not only for the elementary integrals of simple processes.

## Main statements

* `MeasureTheory.Adapted.isControlProcess_of_norm_sub_le`: if the increments of `A` dominate those
  of `X`, then `‖B‖ A` is a control process of `X`.
* `MeasureTheory.StronglyAdapted.isControlProcess_variationProcess`: `‖B‖ |X|` is a control process
  of an adapted process `X` with finite variation.
* `MeasureTheory.StronglyAdapted.isControlProcess_one_add_variationProcess`: so is `‖B‖ (1 + |X|)`.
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
are deduced from the criterion on increments, and no completeness is assumed.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal TauCeti.SimpleProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}

/-- If on almost every path `Y_t ≤ c² A_t ∫_{(⊥, t]} ‖V‖² dA` for all `t`, then
`E[sup_{t < τ} Y_t]` is at most the squared control seminorm of `V` for `c A`. -/
private theorem lintegral_iSup_le_controlNormSq_const_mul [ENorm E] {Y : ι → Ω → ℝ≥0∞}
    {A : ι → Ω → ℝ} {V : ι → Ω → E} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ ω ∂P, ∀ t, Y t ω ≤ ENNReal.ofReal c ^ 2 * ENNReal.ofReal (A t ω) *
      ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂stieltjesMeasureOfMono (A · ω)) (τ : Ω → WithTop ι) :
    ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), Y t ω ∂P ≤
      P.controlNormSq (fun t ω ↦ c * A t ω) τ V := by
  rw [Measure.controlNormSq_const_mul hc, Measure.controlNormSq_def,
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with ω hω
  refine iSup₂_le fun t ht ↦ (hω t).trans ?_
  rw [mul_assoc]
  gcongr
  · exact le_leftValue ht
  · exact fun s hs ↦ ⟨hs.1, (WithTop.coe_le_coe.2 hs.2).trans_lt ht⟩

variable [CompactIccSpace ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ### Processes with dominated increments -/

/-- **Control processes from increments.** Let `A` be adapted, with nonnegative, nondecreasing and
right-continuous paths. If on almost every path the increments of `A` dominate those of `X`, that is
`‖X_t - X_s‖ ≤ A_t - A_s` for `s ≤ t`, then `‖B‖ A` is a control process of `X`. -/
theorem MeasureTheory.Adapted.isControlProcess_of_norm_sub_le {X : ι → Ω → F} {A : ι → Ω → ℝ}
    (hA : Adapted 𝓕 A) (hA_nonneg : ∀ t ω, 0 ≤ A t ω) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (h : ∀ᵐ ω ∂P, ∀ ⦃s t⦄, s ≤ t → ‖X t ω - X s ω‖ ≤ A t ω - A s ω) (B : E →L[ℝ] F →L[ℝ] G) :
    B.IsControlProcess X (fun t ω ↦ ‖B‖ * A t ω) 𝓕 P where
  adapted t := (hA t).const_mul ‖B‖
  nonneg t ω := mul_nonneg (norm_nonneg B) (hA_nonneg t ω)
  monotone ω := (hA_mono ω).const_mul (norm_nonneg B)
  isRightContinuous ω := (hA_rc ω).const_smul ‖B‖
  lintegral_iSup_le V τ _ := by
    refine lintegral_iSup_le_controlNormSq_const_mul (norm_nonneg B) ?_ τ
    filter_upwards [h] with ω hω t
    have h_Ioc := (hA_mono ω).stieltjesMeasureOfMono_Ioc (hA_rc ω)
    have h_sq := V.eNorm_integral_apply_sub_sq_le_lintegral (X := X) (ω := ω)
      (m := stieltjesMeasureOfMono (A · ω)) B (bot_le (a := t)) fun u v _ huv _ ↦ by
        rw [h_Ioc, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hω huv)
    rw [SimpleProcess.integral_bot, Pi.zero_apply, sub_zero, h_Ioc] at h_sq
    rw [ofReal_norm]
    refine h_sq.trans ?_
    gcongr
    exact sub_le_self _ (hA_nonneg ⊥ ω)

/-! ### Processes with finite variation -/

namespace MeasureTheory.StronglyAdapted

variable {X : ι → Ω → F}

/-- **Control process of a process with finite variation.** If `X` is adapted, with right-continuous
paths of locally bounded variation, and `|X|` is its variation process from `⊥`, then `‖B‖ |X|` is a
control process of `X`. -/
theorem isControlProcess_variationProcess (hX : StronglyAdapted 𝓕 X)
    (hX_bv : ∀ ω, LocallyBoundedVariationOn (X · ω) univ) (hX_rc : ∀ ω, IsRightContinuous (X · ω))
    (B : E →L[ℝ] F →L[ℝ] G) (P : Measure Ω) :
    B.IsControlProcess X (fun t ω ↦ ‖B‖ * TauCeti.variationProcess X ⊥ t ω) 𝓕 P := by
  refine Adapted.isControlProcess_of_norm_sub_le (fun t ↦ (hX.variationProcess hX_rc t).measurable)
    (fun t ω ↦ variationProcess_nonneg bot_le) (fun ω ↦ (hX_bv ω).monotone_variationProcess ⊥)
    (fun ω ↦ (hX_bv ω).isRightContinuous_variationProcess (hX_rc ω) ⊥)
    (ae_of_all _ fun ω s t hst ↦ ?_) B
  have h := (hX_bv ω).edist_le_ofReal_variationProcess_sub ⊥ hst
  rwa [edist_comm, edist_dist, ENNReal.ofReal_le_ofReal_iff
    (sub_nonneg.2 ((hX_bv ω).monotone_variationProcess ⊥ hst)), dist_eq_norm] at h

/-- If `X` is adapted, with right-continuous paths of locally bounded variation, and `|X|` is its
variation process from `⊥`, then `‖B‖ (1 + |X|)` is a control process of `X`. Its left value at a
time `τ > ⊥` is at least `‖B‖`, by `TauCeti.ofReal_le_leftValue_const_mul_one_add`. -/
theorem isControlProcess_one_add_variationProcess (hX : StronglyAdapted 𝓕 X)
    (hX_bv : ∀ ω, LocallyBoundedVariationOn (X · ω) univ) (hX_rc : ∀ ω, IsRightContinuous (X · ω))
    (B : E →L[ℝ] F →L[ℝ] G) (P : Measure Ω) :
    B.IsControlProcess X (fun t ω ↦ ‖B‖ * (1 + TauCeti.variationProcess X ⊥ t ω)) 𝓕 P := by
  simpa only [mul_add, mul_one, add_comm] using
    (hX.isControlProcess_variationProcess hX_bv hX_rc B P).add_const (norm_nonneg B)

end MeasureTheory.StronglyAdapted

namespace TauCeti

/-- **The control inequality for pathwise Stieltjes integrals.** Let `X` have right-continuous paths
of locally bounded variation, and `|X|` be its variation process from `⊥`. For every process `V` and
every random time `τ`, `E[sup_{t < τ} ‖∫_{(⊥, t]} B(V, dX)‖²]` is at most the squared control
seminorm of `V` for `‖B‖ |X|`. The integral at time `t` is taken against the Stieltjes measure of
the path of `X` stopped at `t`. No measurability is required: both sides are lower Lebesgue
integrals, and a pathwise integral is `0` where `V` is not integrable. -/
theorem lintegral_iSup_eNorm_setIntegral_stieltjesMeasure_sq_le [CompleteSpace F] {X : ι → Ω → F}
    (hX_bv : ∀ ω, LocallyBoundedVariationOn (X · ω) univ) (hX_rc : ∀ ω, IsRightContinuous (X · ω))
    (B : E →L[ℝ] F →L[ℝ] G) (P : Measure Ω) (V : ι → Ω → E) (τ : Ω → WithTop ι) :
    ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω),
        ‖∫ᵛ s in Ioc ⊥ t, V s ω
          ∂[B; ((hX_bv ω).boundedVariationOn_comp_min t).stieltjesMeasure]‖ₑ ^ 2 ∂P ≤
      P.controlNormSq (fun t ω ↦ ‖B‖ * variationProcess X ⊥ t ω) τ V :=
  lintegral_iSup_le_controlNormSq_const_mul (norm_nonneg B) (ae_of_all _ fun ω t ↦ by
    rw [ofReal_norm]
    exact (hX_bv ω).eNorm_setIntegral_stieltjesMeasure_sq_le (hX_rc ω) _ (V · ω) B) τ

end TauCeti
