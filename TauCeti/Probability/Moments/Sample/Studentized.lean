/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CentralLimitTheorem
public import TauCeti.Probability.Moments.Sample.Variance
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# The studentized mean: asymptotic normality and the confidence interval

Let `Z 0, Z 1, …` be independent, identically distributed real random variables with mean `m` and
variance `σ²`. Write `M_R` for the sample mean of the first `R` terms (`TauCeti.finiteMean`) and
`s²_R` for their sample variance (`TauCeti.sampleVariance`, divisor `R - 1`).

The central limit theorem says that `√R (M_R - m)` converges in distribution to the normal law
with mean `0` and variance `σ²`, and the sample variance is consistent. By Slutsky's lemma the pair
`(√R (M_R - m), s²_R)` converges in distribution to `(Y, σ²)` with `Y` normal of variance `σ²`.
For `σ² > 0` this gives the asymptotic normality of the studentized mean `√R (M_R - m) / s_R` and
the asymptotic coverage of the confidence interval `|M_R - m| ≤ q s_R / √R`.

## Main statements

* `TauCeti.tendstoInDistribution_sqrt_mul_finiteMean_sub`: the central limit theorem for the
  sample mean, `√R (M_R - m) → N(0, σ²)` in distribution.
* `TauCeti.tendstoInDistribution_prodMk_sqrt_mul_finiteMean_sub_sampleVariance`: the joint
  convergence in distribution of `(√R (M_R - m), s²_R)` to `(Y, σ²)`.
* `TauCeti.tendstoInDistribution_studentizedMean`: for `σ² > 0` the studentized mean
  `√R (M_R - m) / s_R` converges in distribution to the standard normal law.
* `TauCeti.tendsto_measure_studentizedInterval`: for `σ² > 0` and every real `q`, the probability
  of `|M_R - m| ≤ q s_R / √R` tends to the standard normal mass of `[-q, q]`.

## References

* R. E. Caflisch, Monte Carlo and quasi-Monte Carlo methods, *Acta Numerica* 7 (1998),
  Theorem 2.1 and (2.9)–(2.11), p. 5.
* S. Asmussen and P. W. Glynn, *Stochastic Simulation: Algorithms and Analysis*, Springer, 2007,
  §III.1, (1.1)–(1.2), p. 68, (1.4), p. 69, and Remark 1.1, p. 70.

The coverage proof is adapted from `NASC/MonteCarlo/Sampling.lean`
(`sampleVariance_tendsto_and_coverage` and its helpers `tendstoInDistribution_sampleMean` and
`tendsto_sampleMean_coverage_of_distribution`) of B. Braams, `lean-NASC`,
<https://github.com/bjbraams/lean-NASC>.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped Topology

namespace TauCeti

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {μ : Measure Ω} {μ' : Measure Ω'}

/-- **The central limit theorem for the sample mean.** For an independent, identically
distributed, square-integrable sequence `Z` of real random variables with mean `m`, and `Y` normal
with mean `0` and the variance of `Z 0`, the scaled errors `√R (M_R - m)` of the sample means
`M_R` of the first `R` terms converge in distribution to `Y`. This is Mathlib's
`ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub` in the notation of
`TauCeti.finiteMean`. -/
theorem tendstoInDistribution_sqrt_mul_finiteMean_sub [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] {Y : Ω' → ℝ} {Z : ℕ → Ω → ℝ}
    (hY : HasLaw Y (gaussianReal 0 Var[Z 0; μ].toNNReal) μ') (hZ : MemLp (Z 0) 2 μ)
    (hind : iIndepFun Z μ) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) :
    TendstoInDistribution
      (fun (R : ℕ) ω ↦ √(R : ℝ) * (finiteMean ℝ (fun r : Fin R ↦ Z r ω) - μ[Z 0]))
      atTop Y (fun _ ↦ μ) μ' := by
  refine (tendstoInDistribution_inv_sqrt_mul_sum_sub hY hZ hind hident).congr
    (fun R ↦ .of_forall fun ω ↦ ?_) .rfl
  dsimp only
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hs : √(R : ℝ) ≠ 0 := (Real.sqrt_pos.2 hR').ne'
  rw [finiteMean_eq_inv_smul_sum, Fintype.card_fin, Fin.sum_univ_eq_sum_range fun i ↦ Z i ω,
    smul_eq_mul]
  field_simp
  rw [Real.sq_sqrt hR'.le]

/-- **Joint convergence of the sample mean and the sample variance.** For an independent,
identically distributed, square-integrable sequence `Z` of real random variables with mean `m` and
variance `v`, and `Y` normal with mean `0` and variance `v`, the pairs `(√R (M_R - m), s²_R)` of
the scaled error of the sample mean `M_R` and the sample variance `s²_R` of the first `R` terms
converge in distribution to `(Y, v)`. -/
theorem tendstoInDistribution_prodMk_sqrt_mul_finiteMean_sub_sampleVariance
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {Y : Ω' → ℝ} {Z : ℕ → Ω → ℝ}
    (hY : HasLaw Y (gaussianReal 0 Var[Z 0; μ].toNNReal) μ') (hZ : MemLp (Z 0) 2 μ)
    (hind : iIndepFun Z μ) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) :
    TendstoInDistribution
      (fun (R : ℕ) ω ↦ (√(R : ℝ) * (finiteMean ℝ (fun r : Fin R ↦ Z r ω) - μ[Z 0]),
        sampleVariance (fun r : Fin R ↦ Z r ω)))
      atTop (fun ω' ↦ (Y ω', Var[Z 0; μ])) (fun _ ↦ μ) μ' := by
  have hSm (R : ℕ) : AEMeasurable (fun ω ↦ sampleVariance (fun r : Fin R ↦ Z r ω)) μ :=
    continuous_sampleVariance.measurable.comp_aemeasurable
      (.of_eval fun r ↦ (hident r).aemeasurable_fst)
  exact (tendstoInDistribution_sqrt_mul_finiteMean_sub hY hZ hind hident
    ).prodMk_of_tendstoInMeasure_const _ _ _ (tendstoInMeasure_of_tendsto_ae
      (fun R ↦ (hSm R).aestronglyMeasurable)
      (tendsto_sampleVariance_ae Z hZ (fun _ _ h ↦ hind.indepFun h) hident)) hSm

/-- **Joint convergence with a standard normal limit variable.** For an independent, identically
distributed sequence `Z` with positive variance `v`, and a standard normal variable `Y`, the pairs
`(√R (M_R - m), s²_R)` converge in distribution to `(√v * Y, v)`. Positive variance supplies
square integrability, so no separate moment hypothesis is needed. -/
theorem tendstoInDistribution_prodMk_sqrt_mul_finiteMean_sub_sampleVariance_of_variance_pos
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 1) μ') (Z : ℕ → Ω → ℝ) (hind : iIndepFun Z μ)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) (hσ : 0 < Var[Z 0; μ]) :
    TendstoInDistribution
      (fun (R : ℕ) ω ↦ (√(R : ℝ) * (finiteMean ℝ (fun r : Fin R ↦ Z r ω) - μ[Z 0]),
        sampleVariance (fun r : Fin R ↦ Z r ω)))
      atTop (fun ω' ↦ (√Var[Z 0; μ] * Y ω', Var[Z 0; μ])) (fun _ ↦ μ) μ' := by
  have hZ : MemLp (Z 0) 2 μ :=
    memLp_two_of_variance_ne_zero (hident 0).aemeasurable_fst.aestronglyMeasurable hσ.ne'
  have hc : √Var[Z 0; μ] ^ 2 = Var[Z 0; μ].toNNReal := by
    rw [Real.sq_sqrt hσ.le, Real.coe_toNNReal _ hσ.le]
  exact tendstoInDistribution_prodMk_sqrt_mul_finiteMean_sub_sampleVariance
    (HasLaw.comp ⟨by fun_prop, gaussianReal_zero_one_map_const_mul _ hc⟩ hY) hZ hind hident

/-- **Asymptotic normality of the studentized mean.** For an independent, identically distributed
sequence `Z` of real random variables with mean `m` and positive variance, the studentized means
`√R (M_R - m) / s_R` of the first `R` terms, with `M_R` the sample mean and `s²_R` the sample
variance, converge in distribution to a standard normal variable `Y`. Where `s_R = 0` the
studentized mean is `0`. -/
theorem tendstoInDistribution_studentizedMean [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 1) μ') (Z : ℕ → Ω → ℝ) (hind : iIndepFun Z μ)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) (hσ : 0 < Var[Z 0; μ]) :
    TendstoInDistribution
      (fun (R : ℕ) ω ↦ √(R : ℝ) * (finiteMean ℝ (fun r : Fin R ↦ Z r ω) - μ[Z 0]) /
        √(sampleVariance (fun r : Fin R ↦ Z r ω)))
      atTop Y (fun _ ↦ μ) μ' := by
  have hjoint :=
    tendstoInDistribution_prodMk_sqrt_mul_finiteMean_sub_sampleVariance_of_variance_pos
      hY Z hind hident hσ
  have hs : √Var[Z 0; μ] ≠ 0 := (Real.sqrt_pos.2 hσ).ne'
  have hvar : ∀ᵐ p ∂μ'.map (fun ω' ↦ (√Var[Z 0; μ] * Y ω', Var[Z 0; μ])),
      p.2 = Var[Z 0; μ] :=
    (ae_map_iff hjoint.aemeasurable_limit
      (measurableSet_eq_fun measurable_snd measurable_const)).2 (.of_forall fun _ ↦ rfl)
  -- The ratio is continuous wherever the limiting variance is positive.
  have hcont : ∀ᵐ p ∂μ'.map (fun ω' ↦ (√Var[Z 0; μ] * Y ω', Var[Z 0; μ])),
      ContinuousAt (fun p : ℝ × ℝ ↦ p.1 / √p.2) p := by
    filter_upwards [hvar] with p hp
    exact continuousAt_fst.div continuousAt_snd.sqrt (by simpa only [hp] using hs)
  refine (hjoint.comp_of_ae_continuousAt
    (fun _ ↦ (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 / √p.2).aemeasurable)
    hcont).congr (T := Y) (fun _ ↦ .rfl) (.of_forall fun ω' ↦ ?_)
  simp [hs]

/-- **Asymptotic coverage of the studentized confidence interval.** For an independent,
identically distributed sequence `Z` of real random variables with mean `m` and positive variance,
and every real `q`, the probability that `|M_R - m| ≤ q s_R / √R`, with `M_R` the sample mean and
`s²_R` the sample variance of the first `R` terms, tends to the standard normal mass of `[-q, q]`.
For `q < 0` the limit is `0`. -/
theorem tendsto_measure_studentizedInterval (Z : ℕ → Ω → ℝ) (hind : iIndepFun Z μ)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) (hσ : 0 < Var[Z 0; μ]) (q : ℝ) :
    Tendsto (fun R : ℕ ↦ μ {ω | |finiteMean ℝ (fun r : Fin R ↦ Z r ω) - μ[Z 0]| ≤
        q * √(sampleVariance (fun r : Fin R ↦ Z r ω) / R)})
      atTop (𝓝 (gaussianReal 0 1 (Icc (-q) q))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hs : 0 < √Var[Z 0; μ] := Real.sqrt_pos.2 hσ
  have hjoint :=
    tendstoInDistribution_prodMk_sqrt_mul_finiteMean_sub_sampleVariance_of_variance_pos
      (μ' := gaussianReal 0 1) HasLaw.id Z hind hident hσ
  -- Slutsky's lemma for `(x, y) ↦ |x| - q √y`, whose limit is `√v |Y| - √v q`.
  have hF := (hjoint.continuous_comp (g := fun p : ℝ × ℝ ↦ |p.1| - q * √p.2) (by fun_prop)).congr
    (T := fun x : ℝ ↦ √Var[Z 0; μ] * |x| - √Var[Z 0; μ] * q) (fun _ ↦ .rfl) (.of_forall fun x ↦ by
      simp only [Function.comp_apply, id_eq, abs_mul, abs_of_pos hs, mul_comm q])
  have hnull : gaussianReal 0 1 ((fun x : ℝ ↦ √Var[Z 0; μ] * |x| - √Var[Z 0; μ] * q) ⁻¹'
      frontier (Iic 0)) = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    refine measure_mono_null (fun x hx ↦ ?_) ((Set.toFinite {-q, q}).measure_zero _)
    rw [frontier_Iic, mem_preimage, mem_singleton_iff, sub_eq_zero] at hx
    have hx' : |x| = q := mul_left_cancel₀ hs.ne' hx
    rcases abs_eq_abs.1 (hx'.trans (abs_of_nonneg ((abs_nonneg x).trans hx'.le)).symm) with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hlim := hF.tendsto_measure_preimage_of_null_frontier hnull
  have hset : (fun x : ℝ ↦ √Var[Z 0; μ] * |x| - √Var[Z 0; μ] * q) ⁻¹' Iic 0 = Icc (-q) q := by
    ext x
    simp [mul_le_mul_iff_right₀ hs, abs_le]
  rw [hset] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hR' : 0 < √(R : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hR)
  congr 1
  ext ω
  simp only [mem_preimage, Function.comp_apply, mem_Iic, sub_nonpos, abs_mul, abs_of_pos hR',
    mem_ofPred_eq]
  rw [Real.sqrt_div' _ (Nat.cast_nonneg R), ← mul_div_assoc, le_div_iff₀' hR']

end TauCeti
