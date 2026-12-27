/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CentralLimitTheorem
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.StrongLaw

/-!
# Central limit theorem for a ratio of sample sums

The Gaussian fluctuation of a ratio is the centered numerator fluctuation divided by the
limiting average weight. Its variance is the variance of the centered numerator divided by the
square of that average weight. Only the centered numerator requires a second moment. Sample
denominators may vanish at finite sample sizes. This includes self-normalized importance
sampling with an unnormalized target measure.

With unit weights the ratio is the sample mean, and the theorem is the central limit theorem for
the mean of a square-integrable statistic
(`MeasureTheory.MemLp.tendstoInDistribution_sqrt_mul_mean_sub`).

## References

* Art B. Owen, *Monte Carlo theory, methods and examples*, Chapter 9, equation (9.8).
-/

public section

open MeasureTheory Measure ProbabilityTheory Filter Real
open scoped Topology Function

namespace TauCeti

variable {α Ω Ω' : Type*} [MeasurableSpace α] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {q : Measure α} {P : Measure Ω} {P' : Measure Ω'} {X : ℕ → Ω → α} {Y : Ω' → ℝ}

private theorem sqrt_mul_div_sub_eq_of_ne_zero (n : ℕ) {μ A B : ℝ} (hB : B ≠ 0) :
    √n * (A / B - μ) = (√n)⁻¹ * (A - μ * B) * (B / n)⁻¹ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : 0 < (n : ℝ) := by positivity
  have hs := Real.sq_sqrt hn'.le
  field_simp [Real.sqrt_ne_zero'.2 hn', hB]
  linear_combination (A - μ * B) * hs

/-- If `B n / n` converges in probability to a nonzero constant `m` and
`(√n)⁻¹ * (A n - μ * B n)` converges in distribution to `Y`, then
`√n * (A n / B n - μ)` converges in distribution to `Y / m`.
The denominator may vanish at finite sample sizes. For positive indices, measurability
of the centered fluctuation and the denominator suffices to recover that of the numerator. -/
theorem tendstoInDistribution_sqrt_mul_div_sub_of_tendsto
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {A B : ℕ → Ω → ℝ} {μ m : ℝ} (hmass : m ≠ 0)
    (hB : ∀ n ≠ 0, AEMeasurable (B n) P)
    (hden : TendstoInMeasure P (fun (n : ℕ) ω ↦ B n ω / n) atTop (fun _ ↦ m))
    (hnum : TendstoInDistribution (fun (n : ℕ) ω ↦ (√n)⁻¹ * (A n ω - μ * B n ω))
      atTop Y (fun _ ↦ P) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √n * (A n ω / B n ω - μ)) atTop
      (fun ω ↦ Y ω / m) (fun _ ↦ P) P' := by
  let D := fun (n : ℕ) ω ↦ (B n ω / n)⁻¹
  have hmD (n) : AEMeasurable (D n) P := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [D]
    exact ((hB n hn).div_const _).inv
  have hD : TendstoInMeasure P D atTop (fun _ ↦ m⁻¹) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n ↦ (hmD n).aestronglyMeasurable)).2
    intro ns hns
    obtain ⟨ks, hks, h⟩ := (hden.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ks, hks, ?_⟩
    filter_upwards [h] with ω hω
    exact hω.inv₀ hmass
  have hprod := hnum.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun z : ℝ × ℝ ↦ z.1 * z.2) (by fun_prop) hD hmD
  simp only [← div_eq_mul_inv] at hprod
  have hm (n : ℕ) : AEMeasurable (fun ω ↦ √n * (A n ω / B n ω - μ)) P := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have hs : √(n : ℝ) ≠ 0 := by positivity
    have hA : AEMeasurable (A n) P := by
      simpa only [Pi.add_def, mul_inv_cancel_left₀ hs, sub_add_cancel] using
        ((hnum.forall_aemeasurable n).const_mul (√(n : ℝ))).add ((hB n hn).const_mul μ)
    exact ((hA.div (hB n hn)).sub_const _).const_mul _
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hprod ?_ hm
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n ↦ ((hm n).sub (hprod.forall_aemeasurable n)).aestronglyMeasurable)).2
  intro ns hns
  obtain ⟨ks, hks, h⟩ := (hden.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ks, hks, ?_⟩
  filter_upwards [h] with ω hω
  apply tendsto_const_nhds.congr'
  filter_upwards [hω.eventually_ne hmass] with i hne
  have hb : B (ns (ks i)) ω ≠ 0 := fun h ↦ hne (by simp [Function.comp_apply, h])
  exact (sub_eq_zero.mpr (sqrt_mul_div_sub_eq_of_ne_zero _ (μ := μ) (A := A _ ω) hb)).symm

/-- For i.i.d. inputs, assume `b` has nonzero mean and `a - μb` has mean
zero and a finite second moment. Then `√n * (Σa / Σb - μ)` converges in distribution to
`Y / E[b]`, where `Y` is centered Gaussian with variance `Var(a - μb)`. -/
theorem tendstoInDistribution_sqrt_mul_sum_div_sum_sub
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {a b : α → ℝ} {μ : ℝ} (hb0 : (∫ x, b x ∂q) ≠ 0)
    (hg : MemLp (fun x ↦ a x - μ * b x) 2 q) (hc : (∫ x, a x - μ * b x ∂q) = 0)
    (hX : ∀ i, HasLaw (X i) q P) (hind : iIndepFun X P)
    (hY : HasLaw Y (gaussianReal 0 (variance (fun x ↦ a x - μ * b x) q).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √n *
      ((∑ i ∈ Finset.range n, a (X i ω)) / (∑ i ∈ Finset.range n, b (X i ω)) - μ))
      atTop (fun ω ↦ Y ω / (∫ x, b x ∂q)) (fun _ ↦ P) P' := by
  have hb : Integrable b q := of_not_not fun h ↦ hb0 (integral_undef h)
  let g := fun x ↦ a x - μ * b x
  let A := fun (n : ℕ) ω ↦ ∑ i ∈ Finset.range n, a (X i ω)
  let B := fun (n : ℕ) ω ↦ ∑ i ∈ Finset.range n, b (X i ω)
  have he (n : ℕ) (ω : Ω) : A n ω - μ * B n ω = ∑ i ∈ Finset.range n, g (X i ω) := by
    simp [A, B, g, Finset.mul_sum, Finset.sum_sub_distrib]
  have hgm (i : ℕ) : AEMeasurable g (P.map (X i)) := by
    rw [(hX i).map_eq]
    exact hg.aemeasurable
  have hB (n : ℕ) : AEMeasurable (B n) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ ((hX i).integrable_comp hb).aemeasurable
  have hy : HasLaw Y (gaussianReal 0 (variance (g ∘ X 0) P).toNNReal) P' := by
    rwa [← variance_map (hgm 0) (hX 0).aemeasurable, (hX 0).map_eq]
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun i ↦ g ∘ X i) hy
    ((hX 0).memLp_comp hg) (hind.comp₀ (fun _ ↦ g) (fun i ↦ (hX i).aemeasurable) hgm)
    (fun i ↦ ((hX i).identDistrib (hX 0)).comp_of_aemeasurable (hgm i))
  have hm : (∫ ω, g (X 0 ω) ∂P) = 0 := ((hX 0).integral_comp hg.aestronglyMeasurable).trans hc
  have hd : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ B n ω / n) atTop (𝓝 (∫ x, b x ∂q)) := by
    simpa only [B, smul_eq_mul, div_eq_inv_mul] using
      ae_tendsto_sampleMean_of_hasLaw hX (fun _ _ hij ↦ hind.indepFun hij) hb
  apply tendstoInDistribution_sqrt_mul_div_sub_of_tendsto (A := A) hb0 (fun n _ ↦ hB n)
    (tendstoInMeasure_of_tendsto_ae (fun n ↦ ((hB n).div_const _).aestronglyMeasurable) hd)
  simpa only [he, Function.comp_apply, hm, mul_zero, sub_zero] using h

/-- **The central limit theorem for a sample mean**: for a square-integrable statistic `g` of
independent samples of law `q`, the error of the sample mean, multiplied by `√n`, converges in
distribution to the centered Gaussian of variance `Var g`. This is the case of unit weights of
`TauCeti.tendstoInDistribution_sqrt_mul_sum_div_sum_sub`. -/
theorem _root_.MeasureTheory.MemLp.tendstoInDistribution_sqrt_mul_mean_sub
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {g : α → ℝ} (hg : MemLp g 2 q)
    (hX : ∀ i, HasLaw (X i) q P) (hind : iIndepFun X P)
    (hY : HasLaw Y (gaussianReal 0 (variance g q).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω) - ∫ x, g x ∂q)) atTop Y
      (fun _ ↦ P) P' := by
  have : IsProbabilityMeasure q := (hX 0).isProbabilityMeasure_iff.1 inferInstance
  have h := tendstoInDistribution_sqrt_mul_sum_div_sum_sub (a := g) (b := fun _ ↦ 1)
    (μ := ∫ x, g x ∂q) (Y := Y) (P' := P') (by simp)
    (by simpa only [mul_one] using hg.sub_integral)
    (by simpa only [mul_one, average_eq_integral] using integral_sub_average q g) hX hind
    (by simpa only [mul_one, variance_sub_const hg.aestronglyMeasurable] using hY)
  simpa [div_eq_inv_mul] using h

end TauCeti
