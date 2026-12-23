/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.MeasureTheory.Function.ConditionalExpectation.CauchySchwarz
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Modifying a conditionally centered function off a set

Let `f` be square integrable with `E[f | m] = 0`, and let `A` be a null-measurable set which need
not belong to `m`. The function `1_A f` is in general no longer conditionally centered. The main
result of this file corrects it off `A` by an `m`-measurable function `ζ`: the function
`1_A f + 1_{Aᶜ} ζ`, which coincides with `f` on `A`, has conditional expectation zero, and
`E‖1_{Aᶜ} ζ‖² ≤ E[1_A E[‖f‖² | m]]`.

This is how a jump `ΔM_σ` of a square-integrable martingale at a predictable time `σ` is replaced
by a centered jump which is unchanged on `{σ < τ}` and whose second moment is controlled by the
values strictly before the stopping time `τ`, in the proof of the maximal inequality of Métivier
and Pellaumail.

## Main results

* `MeasureTheory.MemLp.exists_centered_indicator_add`: the centered modification off a set.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, 19.5.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/MartingaleStructure/MaximalInequality.lean` by Rémy Degenne, declaration
`exists_centered_indicator_add`.
-/

public section

open Set

namespace MeasureTheory.MemLp

variable {Ω F : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {A : Set Ω} {f : Ω → F}

/-- **Centering a square-integrable function on a set** (Métivier 19.5). Let `f` be square
integrable with `E[f | m] = 0`, let `A` be a null-measurable set, and let `g` be a version of
`E[‖f‖² | m]`. There is an `m`-measurable `ζ` such that `1_A f + 1_{Aᶜ} ζ`, which coincides with
`f` on `A`, has zero conditional expectation given `m`, and `E‖1_{Aᶜ} ζ‖² ≤ E[1_A g]`. -/
theorem exists_centered_indicator_add (hf : MemLp f 2 P) (hf_cond : P[f | m] =ᵐ[P] 0)
    (hA : NullMeasurableSet A P) {g : Ω → ℝ} (hg : P[fun ω ↦ ‖f ω‖ ^ 2 | m] =ᵐ[P] g) :
    ∃ ζ : Ω → F, StronglyMeasurable[m] ζ ∧ MemLp (Aᶜ.indicator ζ) 2 P ∧
      P[A.indicator f + Aᶜ.indicator ζ | m] =ᵐ[P] 0 ∧
      ∫ ω, ‖Aᶜ.indicator ζ ω‖ ^ 2 ∂P ≤ ∫ ω in A, g ω ∂P := by
  have hG_nonneg : 0 ≤ᵐ[P] P[fun ω ↦ ‖f ω‖ ^ 2 | m] :=
    condExp_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _)
  rw [← setIntegral_congr_ae₀ hA (hg.mono fun ω hω _ ↦ hω)]
  by_cases hm : m ≤ mΩ
  swap
  · exact ⟨0, stronglyMeasurable_zero, by simp, by simp [condExp_of_not_le hm],
      by simpa using integral_nonneg_of_ae (ae_restrict_of_ae hG_nonneg)⟩
  -- `ζ = - E[1_A f | m] / P[Aᶜ | m]`
  set a := P[A.indicator (1 : Ω → ℝ) | m]
  set b := P[Aᶜ.indicator (1 : Ω → ℝ) | m]
  set c := P[A.indicator f | m]
  set G := P[fun ω ↦ ‖f ω‖ ^ 2 | m]
  have h_cs : ∀ᵐ ω ∂P, ‖c ω‖ ^ 2 ≤ a ω * b ω * G ω :=
    hf.norm_condExp_indicator_sq_le_mul hf_cond hA
  have ha : 0 ≤ᵐ[P] a :=
    condExp_nonneg (ae_of_all _ (indicator_nonneg fun ω _ ↦ zero_le_one (α := ℝ)))
  set ζ : Ω → F := fun ω ↦ -((b ω)⁻¹ • c ω)
  have hζ : StronglyMeasurable[m] ζ :=
    (stronglyMeasurable_condExp.measurable.inv.stronglyMeasurable.smul
      stronglyMeasurable_condExp).neg
  have h_key : ∀ᵐ ω ∂P, b ω * ‖ζ ω‖ ^ 2 ≤ a ω * G ω := by
    filter_upwards [h_cs, ha, hG_nonneg] with ω h1 h2 h3
    rw [norm_neg]
    exact TauCeti.mul_norm_inv_smul_sq_le (mul_nonneg h2 h3) (h1.trans_eq (by ring))
  -- `E[1_A G | m] = a G`, so `a G` is integrable with integral `E[1_A G]`.
  have haG := hA.condExp_indicator_of_aestronglyMeasurable (measure_ne_top P A)
    (stronglyMeasurable_condExp (m := m)).aestronglyMeasurable
    (integrable_condExp (f := fun ω ↦ ‖f ω‖ ^ 2)).integrableOn
  have haG_int : Integrable (fun ω ↦ a ω * G ω) P := integrable_condExp.congr haG
  have hζA : MemLp (Aᶜ.indicator ζ) 2 P := TauCeti.memLp_two_indicator_of_condExp_mul_le hm
    hA.compl (measure_ne_top P Aᶜ) hζ.aestronglyMeasurable haG_int h_key
  refine ⟨ζ, hζ, hζA, ?_, (TauCeti.integral_indicator_sq_le_of_condExp_mul_le hm hA.compl
    (measure_ne_top P Aᶜ) hζ.aestronglyMeasurable haG_int h_key).trans_eq ?_⟩
  swap
  · rw [← integral_indicator₀ hA, ← integral_condExp hm (f := A.indicator G)]
    exact (integral_congr_ae haG).symm
  -- `E[1_A f + 1_{Aᶜ} ζ | m] = c + b • ζ = 0`
  have hζi : Integrable (Aᶜ.indicator ζ) P := hζA.integrable one_le_two
  filter_upwards [condExp_add ((hf.integrable one_le_two).indicator₀ hA) hζi m,
    hA.compl.condExp_indicator_of_aestronglyMeasurable (measure_ne_top P Aᶜ)
      hζ.aestronglyMeasurable ((integrable_indicator_iff₀ hA.compl).1 hζi), h_cs] with ω h1 h2 h3
  rw [h1, Pi.add_apply, h2, Pi.zero_apply]
  rcases eq_or_ne (b ω) 0 with h0 | h0
  · rw [h0, mul_zero, zero_mul] at h3
    simpa [b, h0] using h3
  · rw [smul_neg, smul_inv_smul₀ h0, add_neg_cancel]

end MeasureTheory.MemLp
