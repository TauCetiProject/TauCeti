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
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Measure.Stieltjes.Convex
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Process.Indistinguishable
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Stieltjes.Doleans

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

Suppose that `N = A - B` starts at `0`, and let `f x = √(1 + x ^ 2)`. This function is convex, and
its derivative `f'` is continuous and bounded by `1`. By the convexity inequality for Stieltjes
measures (`ConvexOn.sub_le_setIntegral_deriv_stieltjesMeasureOfMono`), for every time `b`,

`f (N b) - 1 ≤ ∫_{(⊥, b]} f' (N s) dA(s) - ∫_{(⊥, b]} f' (N s) dB(s)`.

The process `f' (N)` is bounded and predictable. Since `A - B` is a martingale, the two integrals
have the same expectation, because the Doléans measures of `A` and `B` agree on predictable sets
(`MeasureTheory.Martingale.integral_setIntegral_Ioc_stieltjesMeasureOfMono_eq`). So
`E[f (N b) - 1] ≤ 0`. As `f - 1 ≥ 0`, with equality only at `0`, this gives `N b = 0` almost surely.
Right-continuity then gives the equality at all times simultaneously.

The usual proofs identify the jumps of `N` at predictable times, or use an exact change of variables
formula, which involves the left limits of `N`. Here convexity makes the present value of `N`
sufficient, so neither predictable times nor left limits appear.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/DoobMeyerUniqueness.lean` by Rémy Degenne, declarations
`ae_eq_top_of_martingale_sub`, `indistinguishable_of_martingale_sub`, `doob_meyer_unique` and
`doob_meyer_unique_of_integrable`. The bounded test function `x ^ 2 / (1 + x ^ 2)` and the exact
increment formula of that file are replaced here by a convex function and an inequality.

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

/-- A predictable martingale `A - B` which starts at `0`, where `A` and `B` have nondecreasing
right-continuous paths, vanishes almost surely at each time. -/
private lemma Martingale.ae_eq_of_isStronglyPredictable_sub [SigmaFiniteFiltration P 𝓕]
    (hAB : Martingale (A - B) 𝓕 P) (hAB_pred : IsStronglyPredictable 𝓕 (A - B))
    (hA : ∀ t, Measurable (A t)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_int : ∀ t, Integrable (fun ω ↦ A t ω - A ⊥ ω) P)
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (h_bot : A ⊥ =ᵐ[P] B ⊥) (b : ι) :
    A b =ᵐ[P] B b := by
  borelize ι
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hB (t : ι) : Measurable (B t) :=
    (hAB.stronglyMeasurable_of_sub (fun t ↦ (hA t).stronglyMeasurable) t).measurable
  have hB_int : Integrable (fun ω ↦ B b ω - B ⊥ ω) P :=
    ((hA_int b).sub ((hAB.integrable b).sub (hAB.integrable ⊥))).congr
      (ae_of_all _ fun ω ↦ by simp only [Pi.sub_apply]; ring)
  have hderiv : deriv (fun x : ℝ ↦ √(1 + x ^ 2)) = fun x ↦ x / √(1 + x ^ 2) :=
    funext fun x ↦ (Real.hasDerivAt_sqrt_one_add_sq x).deriv
  have hC1 : ContDiff ℝ 1 fun x : ℝ ↦ √(1 + x ^ 2) := Real.contDiff_sqrt_one_add_sq
  have hconv : ConvexOn ℝ univ fun x : ℝ ↦ √(1 + x ^ 2) :=
    convexOn_univ_of_deriv2_nonneg (hC1.differentiable one_ne_zero)
      ((Real.contDiff_sqrt_one_add_sq (n := 2)).differentiable_deriv_two) fun x ↦ by
        rw [Real.iter_deriv_two_sqrt_one_add_sq]; positivity
  have hH : IsStronglyPredictable 𝓕 fun t ω ↦ (A - B) t ω / √(1 + (A - B) t ω ^ 2) :=
    hAB_pred.continuous_comp (g := fun x : ℝ ↦ x / √(1 + x ^ 2))
      (hderiv ▸ hC1.continuous_deriv_one)
  have hbound (t : ι) (ω : Ω) : ‖(A - B) t ω / √(1 + (A - B) t ω ^ 2)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, add_comm]
    exact Real.abs_div_sqrt_sq_add_le_one zero_le_one _
  have hHm := hH.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod
  have hIA := Measure.integrable_setIntegral_Ioc_stieltjesMeasureOfMono hA hA_mono hA_rc
    (hA_int b) hHm.aestronglyMeasurable hbound
  have hIB := Measure.integrable_setIntegral_Ioc_stieltjesMeasureOfMono hB hB_mono hB_rc
    hB_int hHm.aestronglyMeasurable hbound
  have heq := hAB.integral_setIntegral_Ioc_stieltjesMeasureOfMono_eq hA hA_mono hA_rc hA_int
    hB_mono hB_rc hH hbound ⊥ b
  -- The pathwise inequality, whose right side has expectation `0`.
  have hpath : ∀ᵐ ω ∂P, √(1 + (A b ω - B b ω) ^ 2) - 1 ≤
      (∫ t in Ioc ⊥ b, (A - B) t ω / √(1 + (A - B) t ω ^ 2) ∂stieltjesMeasureOfMono (A · ω))
        - ∫ t in Ioc ⊥ b, (A - B) t ω / √(1 + (A - B) t ω ^ 2)
          ∂stieltjesMeasureOfMono (B · ω) := by
    filter_upwards [h_bot] with ω hω
    have h := hconv.sub_le_setIntegral_deriv_stieltjesMeasureOfMono hC1
      (hA_mono ω) (hA_rc ω) (hB_mono ω) (hB_rc ω) (bot_le : ⊥ ≤ b)
    simpa [hderiv, hω] using h
  have hnonneg (x : ℝ) : 0 ≤ √(1 + x ^ 2) - 1 :=
    sub_nonneg.2 (Real.one_le_sqrt_one_add_sq x)
  have hint : Integrable (fun ω ↦ √(1 + (A b ω - B b ω) ^ 2) - 1) P := by
    refine (hIA.sub hIB).mono' ?_ (hpath.mono fun ω hω ↦ ?_)
    · exact (((((hA b).sub (hB b)).pow_const 2).const_add 1).sqrt.sub_const 1).aestronglyMeasurable
    · rwa [Real.norm_of_nonneg (hnonneg _)]
  have hle : ∫ ω, (√(1 + (A b ω - B b ω) ^ 2) - 1) ∂P ≤ 0 := by
    refine (integral_mono_ae hint (hIA.sub hIB) hpath).trans_eq ?_
    rw [integral_sub' hIA hIB, heq, sub_self]
  have hzero := (integral_eq_zero_iff_of_nonneg (fun ω ↦ hnonneg _) hint).1
    (hle.antisymm (integral_nonneg fun ω ↦ hnonneg _))
  filter_upwards [hzero] with ω hω
  have h1 : 1 + (A b ω - B b ω) ^ 2 = 1 := Real.sqrt_eq_one.1 (sub_eq_zero.1 hω)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (add_eq_left.1 h1))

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
    A ≡ᵐ[P] B :=
  indist_of_ae_isRightContinuous (ae_of_all _ hA_rc) (ae_of_all _ hB_rc)
    (hAB.ae_eq_of_isStronglyPredictable_sub hAB_pred hA hA_mono hA_rc hA_int hB_mono hB_rc h_bot)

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
  -- Apply the previous theorem to `A` and `B + (A - B) ⊥`.
  have h_bot : StronglyMeasurable[𝓕 ⊥] ((A - B) ⊥) := hAB.stronglyAdapted ⊥
  have h_eq : A - (B + fun _ ↦ (A - B) ⊥) = (A - B) - fun _ ↦ (A - B) ⊥ := sub_add_eq_sub_sub _ _ _
  have h := Martingale.indist_of_isStronglyPredictable_sub (P := P) (𝓕 := 𝓕) (A := A)
    (B := B + fun _ ↦ (A - B) ⊥)
    (h_eq ▸ hAB.sub (martingale_const_fun 𝓕 P h_bot (hAB.integrable ⊥)))
    (h_eq ▸ hAB_pred.sub (isStronglyPredictable_const_bot h_bot))
    hA hA_mono hA_rc hA_int (fun ω ↦ (hB_mono ω).add_const _)
    (fun ω t ↦ (hB_rc ω t).add continuousWithinAt_const) (ae_of_all _ fun ω ↦ by simp)
  filter_upwards [h] with ω hω t
  have := hω t
  simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
  linarith

/-- **Uniqueness of the Doob–Meyer decomposition.** If `M + A = M' + A'`, where `M` and `M'` are
martingales and `A` and `A'` are predictable processes with nondecreasing right-continuous paths and
almost surely the same initial value, with `A` integrable, then `A` and `A'` are indistinguishable,
and so are `M` and `M'`. -/
theorem doob_meyer_unique [SigmaFiniteFiltration P 𝓕] {M M' A A' : ι → Ω → ℝ}
    (h : M + A = M' + A') (hM : Martingale M 𝓕 P) (hM' : Martingale M' 𝓕 P)
    (hA : IsStronglyPredictable 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_int : ∀ t, Integrable (A t) P)
    (hA' : IsStronglyPredictable 𝓕 A') (hA'_mono : ∀ ω, Monotone (A' · ω))
    (hA'_rc : ∀ ω, IsRightContinuous (A' · ω)) (h_bot : A ⊥ =ᵐ[P] A' ⊥) :
    A ≡ᵐ[P] A' ∧ M ≡ᵐ[P] M' := by
  have h_sub : A - A' = M' - M := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm, h]
  borelize ι
  have hAA' : A ≡ᵐ[P] A' := Martingale.indist_of_isStronglyPredictable_sub (𝓕 := 𝓕)
    (h_sub ▸ hM'.sub hM) (hA.sub hA')
    (fun t ↦ ((hA.stronglyAdapted t).mono (𝓕.le t)).measurable) hA_mono hA_rc
    (fun t ↦ (hA_int t).sub (hA_int ⊥)) hA'_mono hA'_rc h_bot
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
  refine doob_meyer_unique (hS.symm.trans hS') hM hM' hA hA_mono hA_rc (fun t ↦ ?_) hA' hA'_mono
    hA'_rc h_bot
  simpa [hS] using (hS_int t).sub (hM.integrable t)

end MeasureTheory
