/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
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

* `TauCeti.Probability.IsPoissonRandomMeasure.eLpNorm_two_integral_sub_integral_sub`: the `L²(P)`
  distance between the compensated integrals of `f` and `g` is the `L²(Λ)` distance between `f` and
  `g`.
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

/-- **The compensated Poisson integral is an `L²` isometry.** For `f` and `g` integrable against
the intensity `Λ` of a Poisson random measure `N`, with `f - g` square integrable, the `L²(P)`
distance between `∫ f dN - ∫ f dΛ` and `∫ g dN - ∫ g dΛ` is the `L²(Λ)` distance between `f` and
`g`. Neither `f` nor `g` needs to be square integrable. -/
theorem IsPoissonRandomMeasure.eLpNorm_two_integral_sub_integral_sub
    (h : IsPoissonRandomMeasure P N Λ) {f g : X → ℝ} (hf : Integrable f Λ) (hg : Integrable g Λ)
    (hfg : MemLp (f - g) 2 Λ) :
    eLpNorm ((fun ω ↦ ∫ x, f x ∂N ω - ∫ x, f x ∂Λ) - fun ω ↦ ∫ x, g x ∂N ω - ∫ x, g x ∂Λ) 2 P =
      eLpNorm (f - g) 2 Λ := by
  rw [← h.eLpNorm_two_integral_sub_integral (hf.sub hg) hfg]
  refine eLpNorm_congr_ae ?_
  filter_upwards [h.ae_integrable hf, h.ae_integrable hg] with ω hfω hgω
  rw [integral_sub' hfω hgω, integral_sub' hf hg, Pi.sub_apply]
  ring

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
  have := h.isProbabilityMeasure
  -- It suffices to consider the functions `g (u n)` along a sequence `u` tending to `l`.
  refine tendsto_of_seq_tendsto fun u hu ↦ ?_
  replace hg := hu.eventually hg
  replace hgf := hgf.comp hu
  replace hY := hY.mono fun ω hω ↦ hω.comp hu
  simp only [Function.comp_def] at hgf hY ⊢
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hg.and (hgf.eventually (gt_mem_nhds ENNReal.zero_lt_top)))
  -- Discard the first `k` functions, so that all the others are integrable and at finite distance
  -- from `f`, hence from each other.
  rw [← tendsto_add_atTop_iff_nat k] at hgf ⊢
  replace hY := hY.mono fun ω hω ↦ (tendsto_add_atTop_iff_nat k).2 hω
  replace hk (n : ℕ) := hk (n + k) (Nat.le_add_left k n)
  have hgg (n m : ℕ) : MemLp (g (u (n + k)) - g (u (m + k))) 2 Λ := by
    simpa only [sub_sub_sub_cancel_right] using
      ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hk n).2).sub
        ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hk m).2)
  set C : ℕ → Ω → ℝ := fun n ω ↦ ∫ x, g (u (n + k)) x ∂N ω - ∫ x, g (u (n + k)) x ∂Λ
  have hC (n : ℕ) : AEStronglyMeasurable (C n) P :=
    ((h.integrable_integral (hk n).1).sub (integrable_const _)).aestronglyMeasurable
  -- Fatou's lemma in `m` bounds the distance to the limit by the distance in `L²(Λ)`.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgf (fun _ ↦ zero_le)
    fun n ↦ ?_
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun m ↦ C n - C m)
    (fun m ↦ (hC n).sub (hC m)) _ ((hC n).sub (aestronglyMeasurable_of_tendsto_ae atTop hC hY))
    (hY.mono fun ω hω ↦ tendsto_const_nhds.sub hω)).trans_eq ?_
  simp_rw [C, fun m ↦ h.eLpNorm_two_integral_sub_integral_sub (hk n).1 (hk m).1 (hgg n m),
    eLpNorm_sub_comm (g (u (n + k)))]
  exact (tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub
    (by simpa only [eLpNorm_sub_comm f] using hgf)).liminf_eq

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
