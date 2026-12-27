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
import TauCeti.MeasureTheory.Integral.Bochner.Finset
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.IndependentSeries.TwoSeries
import TauCeti.Probability.PointProcess.Poisson.Covariance
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.Intensity

/-!
# Limits of compensated Poisson integrals

Let `N` be a Poisson random measure with intensity `Λ` on a measurable space. For `f` integrable
against `Λ`, the compensated integral of `f` is `∫ f dN - ∫ f dΛ`. When `f` is only square
integrable, neither integral needs to make sense, but the compensated integral still does, as a
limit of the compensated integrals of integrable functions approximating `f`. This file proves the
convergence and computes the first two moments of the limit. The main example is the compensated sum
of the small jumps of a Lévy process, whose jumps need not be absolutely summable.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.ae_exists_tendsto_setIntegral_sub_setIntegral`: along
  an increasing sequence of sets `B n`, on each of which `f` is integrable, the compensated
  integrals of `f` over `B n` converge almost surely if `f` is square integrable on `⋃ n, B n`.
* `TauCeti.Probability.IsPoissonRandomMeasure.tendsto_eLpNorm_integral_sub_integral_sub`: if `g n`
  converges to `f` in `L²(Λ)` and the compensated integrals of `g n` converge almost surely, then
  they converge in `L²(P)`.
* `TauCeti.Probability.IsPoissonRandomMeasure.integral_eq_zero_of_tendsto_eLpNorm` and
  `TauCeti.Probability.IsPoissonRandomMeasure.integral_mul_eq_of_tendsto_eLpNorm`: the limits `Y`
  and `Y'` in `L²(P)` of the compensated integrals along `g i → f` and `g' i → f'` in `L²(Λ)` have
  mean `0` and satisfy `𝔼[Y Y'] = ∫ f f' dΛ`.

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

/-! ### Almost sure convergence along increasing sets -/

/-- **Compensated Poisson integrals converge almost surely along increasing sets.** Let `N` be a
Poisson random measure with intensity `Λ`, let `B n` be an increasing sequence of measurable sets,
and let `f` be integrable against `Λ` on every `B n` and square integrable on their union. Then
`∫_{B n} f dN - ∫_{B n} f dΛ` converges almost surely, although `f` need not be integrable on the
union. -/
theorem IsPoissonRandomMeasure.ae_exists_tendsto_setIntegral_sub_setIntegral
    (h : IsPoissonRandomMeasure P N Λ) {B : ℕ → Set X} (hB : ∀ n, MeasurableSet (B n))
    (hmono : Monotone B) {f : X → ℝ} (hf₁ : ∀ n, IntegrableOn f (B n) Λ)
    (hf₂ : MemLp f 2 (Λ.restrict (⋃ n, B n))) :
    ∀ᵐ ω ∂P, ∃ c, Tendsto (fun n ↦ ∫ x in B n, f x ∂N ω - ∫ x in B n, f x ∂Λ) atTop (𝓝 c) := by
  have hD (k : ℕ) : MeasurableSet (disjointed B k) := .disjointed hB k
  have hND (k : ℕ) := h.restrict (hD k)
  have hDU (k : ℕ) : disjointed B k ⊆ ⋃ n, B n :=
    (disjointed_subset B k).trans (subset_iUnion B k)
  have hD₁ (k : ℕ) : IntegrableOn f (disjointed B k) Λ := (hf₁ k).mono_set (disjointed_subset B k)
  have hD₂ (k : ℕ) : MemLp f 2 (Λ.restrict (disjointed B k)) :=
    hf₂.mono_measure (Measure.restrict_mono_set Λ (hDU k))
  -- The integrals over the disjoint pieces are independent.
  have hind : ProbabilityTheory.iIndepFun (fun k ω ↦ ∫ x in disjointed B k, f x ∂N ω) P := by
    refine ((h.iIndepFun_restrict hD (disjoint_disjointed B)).comp
      (fun _ μ ↦ ∫ x, hf₂.aestronglyMeasurable.mk f x ∂μ) fun _ ↦
        hf₂.aestronglyMeasurable.stronglyMeasurable_mk.integral_measure.measurable).congr fun k ↦ ?_
    exact ((hND k).ae_integral_eq_of_ae_eq
      (ae_restrict_of_ae_restrict_of_subset (hDU k) hf₂.aestronglyMeasurable.ae_eq_mk)).symm
  -- Their variances are summable, since `f` is square integrable on the union.
  have hvar : Summable fun k ↦ Var[fun ω ↦ ∫ x in disjointed B k, f x ∂N ω; P] := by
    simp_rw [fun k ↦ (hND k).variance_integral (hD₁ k) (hD₂ k)]
    refine (hasSum_integral_iUnion hD (disjoint_disjointed B) ?_).summable
    rw [iUnion_disjointed]
    exact hf₂.integrable_sq
  filter_upwards [ae_exists_tendsto_partialSum_sub_integral_of_summable_variance _ hind
    (fun k ↦ (hND k).memLp_two_integral (hD₁ k) (hD₂ k)) hvar,
    ae_all_iff.2 fun n ↦ (h.restrict (hB n)).ae_integrable (hf₁ n)] with ω ⟨c, hc⟩ hω
  refine ⟨c, ((tendsto_add_atTop_iff_nat 1).2 hc).congr fun n ↦ ?_⟩
  simp_rw [partialSum_apply, fun k ↦ (hND k).integral_integral (hD₁ k), Finset.sum_sub_distrib]
  rw [sum_setIntegral_disjointed hB hmono (hω n), sum_setIntegral_disjointed hB hmono (hf₁ n)]

/-! ### Limits in `L²` -/

/-- **Almost sure limits of compensated Poisson integrals are limits in `L²`.** Let `g n` be
integrable and square integrable against the intensity `Λ` of a Poisson random measure `N`, and
converge to `f` in `L²(Λ)`. If `∫ g n dN - ∫ g n dΛ` converges to `Y` almost surely, then it
converges to `Y` in `L²(P)`. -/
theorem IsPoissonRandomMeasure.tendsto_eLpNorm_integral_sub_integral_sub
    (h : IsPoissonRandomMeasure P N Λ) {g : ℕ → X → ℝ} {f : X → ℝ} {Y : Ω → ℝ}
    (hg₁ : ∀ n, Integrable (g n) Λ) (hg₂ : ∀ n, MemLp (g n) 2 Λ)
    (hgf : Tendsto (fun n ↦ eLpNorm (g n - f) 2 Λ) atTop (𝓝 0))
    (hY : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∫ x, g n x ∂N ω - ∫ x, g n x ∂Λ) atTop (𝓝 (Y ω))) :
    Tendsto (fun n ↦ eLpNorm ((fun ω ↦ ∫ x, g n x ∂N ω - ∫ x, g n x ∂Λ) - Y) 2 P) atTop
      (𝓝 0) := by
  have := h.isProbabilityMeasure
  set C : ℕ → Ω → ℝ := fun n ω ↦ ∫ x, g n x ∂N ω - ∫ x, g n x ∂Λ with hC
  have hC₂ (n : ℕ) : MemLp (C n) 2 P := (h.memLp_two_integral (hg₁ n) (hg₂ n)).sub (memLp_const _)
  -- The compensated integral of `g n - g m` has variance `∫ (g n - g m)² dΛ`.
  have hdist (n m : ℕ) : eLpNorm (C n - C m) 2 P = eLpNorm (g n - g m) 2 Λ := by
    have hd₁ := (hg₁ n).sub (hg₁ m)
    have hd₂ := (hg₂ n).sub (hg₂ m)
    have hae : C n - C m =ᵐ[P]
        fun ω ↦ ∫ x, (g n - g m) x ∂N ω - P[fun ω ↦ ∫ x, (g n - g m) x ∂N ω] := by
      filter_upwards [h.ae_integrable (hg₁ n), h.ae_integrable (hg₁ m)] with ω hn hm
      rw [h.integral_integral hd₁, integral_sub' hn hm, integral_sub' (hg₁ n) (hg₁ m)]
      simp only [hC, Pi.sub_apply]
      ring
    rw [((hC₂ n).sub (hC₂ m)).eLpNorm_two_eq_ofReal_sqrt_integral,
      hd₂.eLpNorm_two_eq_ofReal_sqrt_integral]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [← h.variance_integral hd₁ hd₂,
      variance_eq_integral (h.memLp_two_integral hd₁ hd₂).aestronglyMeasurable.aemeasurable]
    exact congrArg (fun a ↦ ENNReal.ofReal √a) (integral_congr_ae (hae.mono fun ω hω ↦ by
      simp only [hω]))
  -- Fatou's lemma in `m` bounds the distance to the limit by the distance in `L²(Λ)`.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgf (fun _ ↦ zero_le)
    fun n ↦ ?_
  have hYm : AEStronglyMeasurable Y P := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (hC₂ n).aestronglyMeasurable) hY
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun m ↦ C n - C m)
    (fun m ↦ ((hC₂ n).sub (hC₂ m)).aestronglyMeasurable) _
    ((hC₂ n).aestronglyMeasurable.sub hYm)
    (hY.mono fun ω hω ↦ tendsto_const_nhds.sub hω)).trans ?_
  have hle (m : ℕ) : eLpNorm (C n - C m) 2 P ≤
      eLpNorm (g n - f) 2 Λ + eLpNorm (g m - f) 2 Λ := by
    rw [hdist, ← sub_sub_sub_cancel_right (g n) (g m) f]
    exact eLpNorm_sub_le one_le_two
  refine (liminf_le_liminf (.of_forall hle)).trans_eq ?_
  simpa using (hgf.const_add (eLpNorm (g n - f) 2 Λ)).liminf_eq

section Moments

variable {ι : Type*} {l : Filter ι} [l.NeBot] {g g' : ι → X → ℝ} {f f' : X → ℝ} {Y Y' : Ω → ℝ}

/-- **Limits in `L²` of compensated Poisson integrals are centred.** -/
theorem IsPoissonRandomMeasure.integral_eq_zero_of_tendsto_eLpNorm
    (h : IsPoissonRandomMeasure P N Λ) (hg₁ : ∀ i, Integrable (g i) Λ)
    (hg₂ : ∀ i, MemLp (g i) 2 Λ)
    (hY : Tendsto (fun i ↦ eLpNorm ((fun ω ↦ ∫ x, g i x ∂N ω - ∫ x, g i x ∂Λ) - Y) 2 P) l
      (𝓝 0)) : ∫ ω, Y ω ∂P = 0 := by
  have := h.isProbabilityMeasure
  have hC (i : ι) : MemLp (fun ω ↦ ∫ x, g i x ∂N ω - ∫ x, g i x ∂Λ) 2 P :=
    (h.memLp_two_integral (hg₁ i) (hg₂ i)).sub (memLp_const _)
  have hone : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const _
  have hlim := tendsto_integral_inner_of_tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (𝕜 := ℝ)
    (F := fun _ ↦ 1) (fun _ ↦ hone) hC (by simp) hY
  simp only [Real.inner_apply, one_mul] at hlim
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun i ↦ ?_)
  rw [integral_sub (h.integrable_integral (hg₁ i)) (integrable_const _),
    h.integral_integral (hg₁ i)]
  simp

/-- **The covariance of limits of compensated Poisson integrals.** Let `g i → f` and `g' i → f'` in
`L²(Λ)`, with `g i` and `g' i` integrable, and let `Y` and `Y'` be the limits in `L²(P)` of the
compensated integrals of `g i` and `g' i` against a Poisson random measure of intensity `Λ`. Then
`𝔼[Y Y'] = ∫ f f' dΛ`. -/
theorem IsPoissonRandomMeasure.integral_mul_eq_of_tendsto_eLpNorm
    (h : IsPoissonRandomMeasure P N Λ) (hg₁ : ∀ i, Integrable (g i) Λ)
    (hg₂ : ∀ i, MemLp (g i) 2 Λ) (hg₁' : ∀ i, Integrable (g' i) Λ) (hg₂' : ∀ i, MemLp (g' i) 2 Λ)
    (hgf : Tendsto (fun i ↦ eLpNorm (g i - f) 2 Λ) l (𝓝 0))
    (hgf' : Tendsto (fun i ↦ eLpNorm (g' i - f') 2 Λ) l (𝓝 0))
    (hY : Tendsto (fun i ↦ eLpNorm ((fun ω ↦ ∫ x, g i x ∂N ω - ∫ x, g i x ∂Λ) - Y) 2 P) l
      (𝓝 0))
    (hY' : Tendsto (fun i ↦ eLpNorm ((fun ω ↦ ∫ x, g' i x ∂N ω - ∫ x, g' i x ∂Λ) - Y') 2 P) l
      (𝓝 0)) :
    ∫ ω, Y ω * Y' ω ∂P = ∫ x, f x * f' x ∂Λ := by
  have := h.isProbabilityMeasure
  have hC (i : ι) : MemLp (fun ω ↦ ∫ x, g i x ∂N ω - ∫ x, g i x ∂Λ) 2 P :=
    (h.memLp_two_integral (hg₁ i) (hg₂ i)).sub (memLp_const _)
  have hC' (i : ι) : MemLp (fun ω ↦ ∫ x, g' i x ∂N ω - ∫ x, g' i x ∂Λ) 2 P :=
    (h.memLp_two_integral (hg₁' i) (hg₂' i)).sub (memLp_const _)
  have hlim := tendsto_integral_inner_of_tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (𝕜 := ℝ)
    hC hC' hY hY'
  have hlimΛ := tendsto_integral_inner_of_tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (𝕜 := ℝ)
    hg₂ hg₂' hgf hgf'
  simp only [Real.inner_apply] at hlim hlimΛ
  refine tendsto_nhds_unique hlim (hlimΛ.congr fun i ↦ ?_)
  rw [← h.covariance_integral (hg₁ i) (hg₂ i) (hg₁' i) (hg₂' i), covariance,
    h.integral_integral (hg₁ i), h.integral_integral (hg₁' i)]

end Moments

end TauCeti.Probability
