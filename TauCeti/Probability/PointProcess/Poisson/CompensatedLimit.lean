/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.Lp.Complete
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Probability.PointProcess.Poisson.Covariance
import TauCeti.Probability.PointProcess.Poisson.Intensity

/-!
# Limits of compensated Poisson integrals

Let `N` be a Poisson random measure with intensity `Λ` on a measurable space. For `f` integrable
against `Λ`, the compensated integral of `f` is `∫ f dN - ∫ f dΛ`. When `f` is only square
integrable, neither integral needs to make sense, but the compensated integral still does, as a
limit of the compensated integrals of integrable functions approximating `f`. This file shows that
almost sure limits of this kind are limits in `L²`, and computes the first two moments of the
limit. The main example is the compensated sum of the small jumps of a Lévy process, whose jumps
need not be absolutely summable.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.tendsto_eLpNorm_integral_sub_integral_sub`: if `g i`
  converges to `f` in `L²(Λ)` and the compensated integrals of `g i` converge almost surely, along
  a countably generated filter, then they converge in `L²(P)`.
* `TauCeti.Probability.IsPoissonRandomMeasure.integral_eq_zero_of_tendsto_eLpNorm` and
  `TauCeti.Probability.IsPoissonRandomMeasure.integral_mul_eq_of_tendsto_eLpNorm`: the limits `Y`
  and `Y'` in `L²(P)` of the compensated integrals along `g i → f` and `g' i → f'` in `L²(Λ)` have
  mean `0` and satisfy `𝔼[Y Y'] = ∫ f f' dΛ`. For the mean, convergence in `Lᵖ(P)` with `1 ≤ p`
  suffices.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  §12.1.
* R. L. Schilling, *An introduction to Lévy and Feller processes*, arXiv:1603.00251v2, the proof of
  Theorem 9.12.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace TauCeti.Probability

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

/-- **Almost sure limits of compensated Poisson integrals are limits in `L²`.** Let `g i` be
eventually integrable against the intensity `Λ` of a Poisson random measure `N`, and let `g i - f`
tend to `0` in `L²(Λ)`, along a countably generated filter. If `∫ g i dN - ∫ g i dΛ` converges to
`Y` almost surely, then it converges to `Y` in `L²(P)`. Neither `f` nor the `g i` need to be square
integrable. The filter can be `atTop` on `ℕ`, or `𝓝[>] 0` on `ℝ` for a cutoff `ε ↓ 0`. -/
theorem IsPoissonRandomMeasure.tendsto_eLpNorm_integral_sub_integral_sub
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (h : IsPoissonRandomMeasure P N Λ) {g : ι → X → ℝ} {f : X → ℝ} {Y : Ω → ℝ}
    (hg : ∀ᶠ i in l, Integrable (g i) Λ)
    (hgf : Tendsto (fun i ↦ eLpNorm (g i - f) 2 Λ) l (𝓝 0))
    (hY : ∀ᵐ ω ∂P, Tendsto (fun i ↦ ∫ x, g i x ∂N ω - ∫ x, g i x ∂Λ) l (𝓝 (Y ω))) :
    Tendsto (fun i ↦ eLpNorm ((fun ω ↦ ∫ x, g i x ∂N ω - ∫ x, g i x ∂Λ) - Y) 2 P) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  -- Eventually `g i` is integrable and at finite distance from `f`.
  have hgood : ∀ᶠ i in l, Integrable (g i) Λ ∧ MemLp (g i - f) 2 Λ :=
    hg.and ((hgf.eventually (gt_mem_nhds ENNReal.zero_lt_top)).mono
      fun _ hi ↦ (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hi)
  -- Fatou's lemma in `j` bounds the distance to the limit by the distance in `L²(Λ)`.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgf
    (.of_forall fun _ ↦ zero_le) (hgood.mono fun i ⟨hi₁, hi₂⟩ ↦ ?_)
  refine eLpNorm_le_of_ae_tendsto_of_eLpNorm_le_add
    (Φ := fun j ↦ (fun ω ↦ ∫ x, g i x ∂N ω - ∫ x, g i x ∂Λ) -
      fun ω ↦ ∫ x, g j x ∂N ω - ∫ x, g j x ∂Λ)
    (hY.mono fun _ hω ↦ tendsto_const_nhds.sub hω) hgf
    (hgood.mono fun j ⟨hj₁, hj₂⟩ ↦ ?_).frequently
  have hij : g i - g j = (g i - f) - (g j - f) := (sub_sub_sub_cancel_right _ _ _).symm
  rw [h.eLpNorm_two_integral_sub_integral_sub hi₁ hj₁ (hij ▸ hi₂.sub hj₂), hij]
  exact eLpNorm_sub_le one_le_two

section Moments

variable {ι : Type*} {l : Filter ι} [l.NeBot] {g g' : ι → X → ℝ} {f f' : X → ℝ} {Y Y' : Ω → ℝ}

/-- **Limits in `Lᵖ` of compensated Poisson integrals are centred**, for `1 ≤ p`. The integrands
take values in any real normed space. -/
theorem IsPoissonRandomMeasure.integral_eq_zero_of_tendsto_eLpNorm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ι → X → E} {Y : Ω → E} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : IsPoissonRandomMeasure P N Λ) (hg : ∀ᶠ i in l, Integrable (g i) Λ)
    (hY : Tendsto (fun i ↦ eLpNorm ((fun ω ↦ ∫ x, g i x ∂N ω - ∫ x, g i x ∂Λ) - Y) p P) l
      (𝓝 0)) : ∫ ω, Y ω ∂P = 0 := by
  by_cases hE : CompleteSpace E
  swap
  · exact integral_of_not_completeSpace hE
  have := h.isProbabilityMeasure
  refine tendsto_nhds_unique (tendsto_integral_of_L1' Y
    (hg.mono fun i hi ↦ (h.integrable_integral hi).sub (integrable_const _))
    (MeasureTheory.tendsto_eLpNorm_one_of_tendsto_eLpNorm hp hY))
    (tendsto_const_nhds.congr' (hg.mono fun i hi ↦ ?_))
  simp [integral_sub (h.integrable_integral hi) (integrable_const _), h.integral_integral hi]

/-- **The covariance of limits of compensated Poisson integrals.** Let `g i → f` and `g' i → f'` in
`L²(Λ)`, with `g i` and `g' i` eventually integrable and square integrable, and let `Y` and `Y'` be
the limits in `L²(P)` of the compensated integrals of `g i` and `g' i` against a Poisson random
measure of intensity `Λ`. Then `𝔼[Y Y'] = ∫ f f' dΛ`. -/
theorem IsPoissonRandomMeasure.integral_mul_eq_of_tendsto_eLpNorm
    (h : IsPoissonRandomMeasure P N Λ) (hg₁ : ∀ᶠ i in l, Integrable (g i) Λ)
    (hg₂ : ∀ᶠ i in l, MemLp (g i) 2 Λ) (hg₁' : ∀ᶠ i in l, Integrable (g' i) Λ)
    (hg₂' : ∀ᶠ i in l, MemLp (g' i) 2 Λ)
    (hgf : Tendsto (fun i ↦ eLpNorm (g i - f) 2 Λ) l (𝓝 0))
    (hgf' : Tendsto (fun i ↦ eLpNorm (g' i - f') 2 Λ) l (𝓝 0))
    (hY : Tendsto (fun i ↦ eLpNorm ((fun ω ↦ ∫ x, g i x ∂N ω - ∫ x, g i x ∂Λ) - Y) 2 P) l
      (𝓝 0))
    (hY' : Tendsto (fun i ↦ eLpNorm ((fun ω ↦ ∫ x, g' i x ∂N ω - ∫ x, g' i x ∂Λ) - Y') 2 P) l
      (𝓝 0)) :
    ∫ ω, Y ω * Y' ω ∂P = ∫ x, f x * f' x ∂Λ := by
  have := h.isProbabilityMeasure
  have hC : ∀ᶠ i in l, MemLp (fun ω ↦ ∫ x, g i x ∂N ω - ∫ x, g i x ∂Λ) 2 P :=
    (hg₁.and hg₂).mono fun i hi ↦ (h.memLp_two_integral hi.1 hi.2).sub (memLp_const _)
  have hC' : ∀ᶠ i in l, MemLp (fun ω ↦ ∫ x, g' i x ∂N ω - ∫ x, g' i x ∂Λ) 2 P :=
    (hg₁'.and hg₂').mono fun i hi ↦ (h.memLp_two_integral hi.1 hi.2).sub (memLp_const _)
  have hlim := tendsto_integral_inner_of_tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (𝕜 := ℝ)
    hC hC' hY hY'
  have hlimΛ := tendsto_integral_inner_of_tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (𝕜 := ℝ)
    hg₂ hg₂' hgf hgf'
  simp only [Real.inner_apply] at hlim hlimΛ
  refine tendsto_nhds_unique hlim (hlimΛ.congr' ?_)
  filter_upwards [hg₁, hg₂, hg₁', hg₂'] with i h₁ h₂ h₁' h₂'
  rw [← h.covariance_integral h₁ h₂ h₁' h₂', covariance, h.integral_integral h₁,
    h.integral_integral h₁']

end Moments

end TauCeti.Probability
