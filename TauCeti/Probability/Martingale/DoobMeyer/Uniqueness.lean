/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Topology.Order.Cadlag
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.DoobMeyer.Comparison
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Uniqueness of the Doob–Meyer decomposition

A submartingale has at most one decomposition `M + A` into a martingale `M` and a predictable
process `A` with nondecreasing right-continuous paths and a given initial value. This is what makes
the compensator of a submartingale, for instance the predictable quadratic variation of a
square-integrable martingale, a well-defined process.

The uniqueness follows from a statement about martingales: if a martingale `N` is predictable and is
the difference `A - B` of two processes with nondecreasing right-continuous paths, where the
increments `A t - A ⊥` are integrable, then `N` is constant in time. The filtration is assumed to be
σ-finite, but no usual conditions are needed. The time index is any linear order with a bottom
element, a second-countable order topology and compact closed intervals. It may have gaps, as `ℕ`
does, and it may have a last element.

## Main results

* `MeasureTheory.Martingale.indist_initial_of_isStronglyPredictable_sub`: a predictable martingale
  `A - B`, where `A` and `B` have nondecreasing right-continuous paths and the increments
  `A t - A ⊥` are integrable, is indistinguishable from its initial value.
* `MeasureTheory.Martingale.indist_of_isStronglyPredictable_sub`: if moreover `A` and `B` have
  almost surely the same initial value, then they are indistinguishable.
* `MeasureTheory.doob_meyer_unique`, `MeasureTheory.doob_meyer_unique_of_integrable`: uniqueness of
  the Doob–Meyer decomposition.

## Proof

Both `A - B` and `B - A` are predictable submartingales, so both are almost surely nondecreasing by
the comparison principle for predictable increasing processes
(`MeasureTheory.Submartingale.ae_monotone_sub_of_isStronglyPredictable_sub`). Hence `A - B` is
almost surely constant in time.

The usual proofs identify the jumps of `A - B` at predictable times, or use an exact change of
variables formula, which involves its left limits. The comparison principle relies on a convexity
inequality in which the present value of `A - B` is sufficient, so neither predictable times nor
left limits appear.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/DoobMeyerUniqueness.lean` by Rémy Degenne, declarations
`ae_eq_top_of_martingale_sub`, `indistinguishable_of_martingale_sub`, `doob_meyer_unique` and
`doob_meyer_unique_of_integrable`. The bounded test function `x ^ 2 / (1 + x ^ 2)` and the exact
increment formula of that file are replaced here by the comparison principle, which is proved with a
convex function and an inequality.

## References

* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B*, North-Holland, 1982,
  Chapters VI and VII.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition, Springer,
  1991, Section 1.4.
* M. Métivier, *Semimartingales*, de Gruyter, 1982, Section 13.
-/

public section

open Filter ProbabilityTheory Set TauCeti
open scoped Topology

namespace MeasureTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι]
  {P : Measure Ω} {𝓕 : Filtration ι mΩ} {A B : ι → Ω → ℝ}

/-- A predictable martingale which is the difference `A - B` of two processes with nondecreasing
right-continuous paths, where the increments `A t - A ⊥` are integrable, is constant in time: it is
indistinguishable from its initial value. -/
theorem Martingale.indist_initial_of_isStronglyPredictable_sub [SigmaFiniteFiltration P 𝓕]
    (hAB : Martingale (A - B) 𝓕 P) (hAB_pred : IsStronglyPredictable 𝓕 (A - B))
    (hA : ∀ t, Measurable (A t)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_int : ∀ t, Integrable (fun ω ↦ A t ω - A ⊥ ω) P)
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_rc : ∀ ω, IsRightContinuous (B · ω)) :
    A - B ≡ᵐ[P] fun _ ↦ (A - B) ⊥ := by
  have hB (t : ι) : Measurable (B t) :=
    (hAB.stronglyMeasurable_of_sub (fun t ↦ (hA t).stronglyMeasurable) t).measurable
  have hB_int (t : ι) : Integrable (fun ω ↦ B t ω - B ⊥ ω) P :=
    ((hA_int t).sub ((hAB.integrable t).sub (hAB.integrable ⊥))).congr
      (ae_of_all _ fun ω ↦ by simp only [Pi.sub_apply]; ring)
  have hBA : Martingale (B - A) 𝓕 P := by simpa using hAB.neg
  have hBA_pred : IsStronglyPredictable 𝓕 (B - A) := by
    simpa only [Pi.sub_def, Pi.sub_apply, neg_sub] using hAB_pred.neg
  filter_upwards [hAB.submartingale.ae_monotone_sub_of_isStronglyPredictable_sub hAB_pred hB_mono
      hB_rc hA hA_mono hA_rc hA_int,
    hBA.submartingale.ae_monotone_sub_of_isStronglyPredictable_sub hBA_pred hA_mono hA_rc hB hB_mono
      hB_rc hB_int] with ω h h' t
  refine le_antisymm ?_ (h bot_le)
  simpa using neg_le_neg (h' (bot_le (a := t)))

/-- Let `A` and `B` be processes with nondecreasing right-continuous paths and with almost surely
the same initial value, where the increments `A t - A ⊥` are integrable. If `A - B` is a predictable
martingale, then `A` and `B` are indistinguishable. -/
theorem Martingale.indist_of_isStronglyPredictable_sub [SigmaFiniteFiltration P 𝓕]
    (hAB : Martingale (A - B) 𝓕 P) (hAB_pred : IsStronglyPredictable 𝓕 (A - B))
    (hA : ∀ t, Measurable (A t)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_int : ∀ t, Integrable (fun ω ↦ A t ω - A ⊥ ω) P)
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (h_bot : A ⊥ =ᵐ[P] B ⊥) :
    A ≡ᵐ[P] B := by
  filter_upwards [hAB.indist_initial_of_isStronglyPredictable_sub hAB_pred hA hA_mono hA_rc hA_int
    hB_mono hB_rc, h_bot] with ω hω h_bot t
  exact sub_eq_zero.1 ((hω t).trans (sub_eq_zero.2 h_bot))

/-- **Uniqueness of the Doob–Meyer decomposition.** If `M + A = M' + A'`, where `M` and `M'` are
martingales and `A` and `A'` are predictable processes with nondecreasing right-continuous paths and
almost surely the same initial value, where the increments `A t - A ⊥` are integrable, then `A` and
`A'` are indistinguishable, and so are `M` and `M'`. -/
theorem doob_meyer_unique [SigmaFiniteFiltration P 𝓕] {M M' A A' : ι → Ω → ℝ}
    (h : M + A = M' + A') (hM : Martingale M 𝓕 P) (hM' : Martingale M' 𝓕 P)
    (hA : IsStronglyPredictable 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_int : ∀ t, Integrable (fun ω ↦ A t ω - A ⊥ ω) P)
    (hA' : IsStronglyPredictable 𝓕 A') (hA'_mono : ∀ ω, Monotone (A' · ω))
    (hA'_rc : ∀ ω, IsRightContinuous (A' · ω)) (h_bot : A ⊥ =ᵐ[P] A' ⊥) :
    A ≡ᵐ[P] A' ∧ M ≡ᵐ[P] M' := by
  have h_sub : A - A' = M' - M := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm, h]
  borelize ι
  have hAA' : A ≡ᵐ[P] A' := Martingale.indist_of_isStronglyPredictable_sub (𝓕 := 𝓕)
    (h_sub ▸ hM'.sub hM) (hA.sub hA')
    (fun t ↦ ((hA.stronglyAdapted t).mono (𝓕.le t)).measurable) hA_mono hA_rc
    hA_int hA'_mono hA'_rc h_bot
  refine ⟨hAA', ?_⟩
  filter_upwards [hAA'] with ω hω t
  have h_apply : M t ω + A t ω = M' t ω + A' t ω := congr_fun₂ h t ω
  rw [hω t] at h_apply
  exact add_right_cancel h_apply

/-- **Uniqueness of the Doob–Meyer decomposition** of an integrable process `S`. If
`S = M + A = M' + A'`, where `M` and `M'` are martingales and `A` and `A'` are predictable processes
with nondecreasing right-continuous paths and almost surely the same initial value, then `A` and
`A'` are indistinguishable, and so are `M` and `M'`. -/
theorem doob_meyer_unique_of_integrable [SigmaFiniteFiltration P 𝓕] {S M M' A A' : ι → Ω → ℝ}
    (hS_int : ∀ t, Integrable (S t) P) (hS : S = M + A) (hS' : S = M' + A')
    (hM : Martingale M 𝓕 P) (hM' : Martingale M' 𝓕 P)
    (hA : IsStronglyPredictable 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA' : IsStronglyPredictable 𝓕 A') (hA'_mono : ∀ ω, Monotone (A' · ω))
    (hA'_rc : ∀ ω, IsRightContinuous (A' · ω)) (h_bot : A ⊥ =ᵐ[P] A' ⊥) :
    A ≡ᵐ[P] A' ∧ M ≡ᵐ[P] M' := by
  have hA_int (t : ι) : Integrable (A t) P := by
    simpa [hS] using (hS_int t).sub (hM.integrable t)
  exact doob_meyer_unique (hS.symm.trans hS') hM hM' hA hA_mono hA_rc
    (fun t ↦ (hA_int t).sub (hA_int ⊥)) hA' hA'_mono hA'_rc h_bot

end MeasureTheory
