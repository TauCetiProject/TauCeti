/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Probability.Process.Stieltjes.Doleans
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.DoobMeyer.Comparison
import TauCeti.Probability.Martingale.SquareIntegrable.DoleansMeasure
import TauCeti.Probability.Process.Adapted

/-!
# Comparison of a predictable quadratic variation with an increasing process

Let `Y` be a Hilbert-valued martingale with square-integrable values, and let `A` be a process with
nondecreasing right-continuous paths such that `‖Y‖² - A` is a martingale. When `A` is predictable,
it is the predictable quadratic variation `⟨Y⟩`, up to its initial value. This file bounds the
increments of `A` by those of a process `K` with nondecreasing right-continuous paths such that
`K - A` is predictable and the increments `K t - K ⊥` are integrable. It is enough that

`E[1_S ‖Y b - Y a‖²] ≤ E[1_S (K b - K a)]` for all `a ≤ b` and `S ∈ 𝓕 a`.

Then almost surely `K - A` is nondecreasing: `A t - A s ≤ K t - K s` for all `s ≤ t`, outside a
single null set.

The inner product of the space of values is needed: it makes `E[1_S ‖Y b - Y a‖²]` the increment of
`E[1_S ‖Y‖²]`. In `ℝ²` with the `ℓ¹` norm the statement fails for the martingale with
`Y 0 = (1, 0)` and `Y 1 = (1, ε)`, where `ε = ±1` with probability `1/2`. There `‖Y‖²` increases
from `1` to `4`, but `‖Y 1 - Y 0‖² = 1`.

For instance, if `Y` is a stochastic integral `∫ V dM`, such bounds of the second moments of its
increments follow from the Itô isometry, and the comparison bounds `⟨Y⟩` path by path.

## Main statements

* `MeasureTheory.Martingale.ae_monotone_sub_of_setLIntegral_eNorm_sub_sq_le`: the comparison, where
  the right side of the assumption is the mass of `(a, b] × S` for the Doléans measure of `K`.
* `MeasureTheory.Martingale.ae_monotone_sub_of_setIntegral_norm_sub_sq_le`: the comparison under the
  assumption displayed above.

Both statements assume that `K t - K ⊥` is integrable for every `t`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §18.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal

namespace MeasureTheory.Martingale

variable {ι Ω F : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [CompactIccSpace ι] [SecondCountableTopology ι] {P : Measure Ω}
  {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration P 𝓕]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {Y : ι → Ω → F}
  {A K : ι → Ω → ℝ}

/-- **Comparison principle for the predictable quadratic variation.** Let `Y` be a Hilbert-valued
martingale with square-integrable values. Let `A` and `K` have nondecreasing right-continuous paths,
with `‖Y‖² - A` a martingale, `K - A` predictable and the increments `K t - K ⊥` integrable. If
`E[1_S ‖Y b - Y a‖²]` is at most the mass of `(a, b] × S` for the Doléans measure of `K`, for all
`a ≤ b` and `S ∈ 𝓕 a`, then almost surely `K - A` is nondecreasing. -/
theorem ae_monotone_sub_of_setLIntegral_eNorm_sub_sq_le [MeasurableSpace ι] [BorelSpace ι]
    (hY : Martingale Y 𝓕 P) (hY_two : ∀ t, MemLp (Y t) 2 P)
    (hYA : Martingale (fun t ω ↦ ‖Y t ω‖ ^ 2 - A t ω) 𝓕 P)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hKA : IsStronglyPredictable 𝓕 (K - A)) (hK_mono : ∀ ω, Monotone (K · ω))
    (hK_rc : ∀ ω, IsRightContinuous (K · ω))
    (hK_int : ∀ t, Integrable (fun ω ↦ K t ω - K ⊥ ω) P)
    (h : ∀ ⦃a b⦄, a ≤ b → ∀ S, MeasurableSet[𝓕 a] S →
      ∫⁻ ω in S, ‖Y b ω - Y a ω‖ₑ ^ 2 ∂P ≤ P.doleansMeasureOfMono K (Ioc a b ×ˢ S)) :
    ∀ᵐ ω ∂P, Monotone ((K - A) · ω) := by
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hA (t : ι) : Measurable (A t) := (hYA.stronglyMeasurable_of_sub
    (fun t ↦ ((hY.stronglyMeasurable t).norm.pow 2).mono (𝓕.le t)) t).measurable
  have hK (t : ι) : Measurable (K t) :=
    ((hKA.stronglyAdapted.stronglyMeasurable_iff_of_sub t).2 (hA t).stronglyMeasurable).measurable
  have hA_int (t : ι) : Integrable (fun ω ↦ A t ω - A ⊥ ω) P := by
    have hA_int (t : ι) : Integrable (A t) P :=
      ((hY_two t).norm.integrable_sq.sub (hYA.integrable t)).congr (ae_of_all _ fun ω ↦ by simp)
    exact (hA_int t).sub (hA_int ⊥)
  refine hKA.ae_monotone_sub_of_trim_doleansMeasureOfMono_le hA hA_mono hA_rc hA_int hK_mono
    hK_rc (Measure.trim_doleansMeasureOfMono_le_of_forall_Ioc_prod (fun t ↦ ?_)
      fun a b hab S hS ↦ ?_)
  · exact (Measure.integrable_sub_iff_doleansMeasureOfMono_ne_top hK hK_mono hK_rc bot_le).1
      (hK_int t)
  · rw [hY.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral hYA hA_mono hA_rc hab (hY_two b) hS]
    exact h hab S hS

/-- **Comparison principle for the predictable quadratic variation.** Let `Y` be a Hilbert-valued
martingale with square-integrable values. Let `A` and `K` have nondecreasing right-continuous paths,
with `‖Y‖² - A` a martingale, `K - A` predictable and the increments `K t - K ⊥` integrable. If
`E[1_S ‖Y b - Y a‖²] ≤ E[1_S (K b - K a)]` for all `a ≤ b` and `S ∈ 𝓕 a`, then almost surely
`K - A` is nondecreasing. -/
theorem ae_monotone_sub_of_setIntegral_norm_sub_sq_le
    (hY : Martingale Y 𝓕 P) (hY_two : ∀ t, MemLp (Y t) 2 P)
    (hYA : Martingale (fun t ω ↦ ‖Y t ω‖ ^ 2 - A t ω) 𝓕 P)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hKA : IsStronglyPredictable 𝓕 (K - A)) (hK_mono : ∀ ω, Monotone (K · ω))
    (hK_rc : ∀ ω, IsRightContinuous (K · ω))
    (hK_int : ∀ t, Integrable (fun ω ↦ K t ω - K ⊥ ω) P)
    (h : ∀ ⦃a b⦄, a ≤ b → ∀ S, MeasurableSet[𝓕 a] S →
      ∫ ω in S, ‖Y b ω - Y a ω‖ ^ 2 ∂P ≤ ∫ ω in S, (K b ω - K a ω) ∂P) :
    ∀ᵐ ω ∂P, Monotone ((K - A) · ω) := by
  borelize ι
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hA (t : ι) : Measurable (A t) := (hYA.stronglyMeasurable_of_sub
    (fun t ↦ ((hY.stronglyMeasurable t).norm.pow 2).mono (𝓕.le t)) t).measurable
  have hK (t : ι) : Measurable (K t) :=
    ((hKA.stronglyAdapted.stronglyMeasurable_iff_of_sub t).2 (hA t).stronglyMeasurable).measurable
  refine hY.ae_monotone_sub_of_setLIntegral_eNorm_sub_sq_le hY_two hYA hA_mono hA_rc hKA hK_mono
    hK_rc hK_int fun a b hab S hS ↦ ?_
  have hK_ab : Integrable (fun ω ↦ K b ω - K a ω) P :=
    ((hK_int b).sub (hK_int a)).congr (ae_of_all _ fun ω ↦ by simp)
  rw [Measure.doleansMeasureOfMono_Ioc_prod hK hK_mono hK_rc (𝓕.le a S hS) hK_ab.integrableOn]
  refine le_of_eq_of_le ?_ (ENNReal.ofReal_le_ofReal (h hab S hS))
  have hY_ab : Integrable (fun ω ↦ ‖Y b ω - Y a ω‖ ^ 2) P :=
    ((hY_two b).sub (hY_two a)).norm.integrable_sq
  rw [ofReal_integral_eq_lintegral_ofReal hY_ab.integrableOn (ae_of_all _ fun ω ↦ by positivity)]
  simp [ENNReal.ofReal_pow]

end MeasureTheory.Martingale
