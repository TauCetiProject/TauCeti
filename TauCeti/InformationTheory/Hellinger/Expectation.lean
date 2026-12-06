/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Hellinger.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv

/-!
# Expectations under Hellinger-close probability measures

For probability measures `μ`, `μ'` and a function `f` with values in a real normed space that is
square-integrable under both,

`‖E^μ f - E^{μ'} f‖ ≤ √(2 (E^μ ‖f‖² + E^{μ'} ‖f‖²) · sqHellinger μ μ')`,

so that expectations of square-integrable functions depend continuously on the measure in the
Hellinger distance. With densities `p`, `q` relative to `μ + μ'`, the difference of the
expectations is `∫ (p - q) f`, and `p - q = (√p - √q)(√p + √q)`; the Cauchy–Schwarz inequality
and `(√p + √q)² ≤ 2 (p + q)` give the bound. The squared Hellinger distance is Tau Ceti's
`TauCeti.sqHellinger`, which is not halved.

## Main results

* `TauCeti.norm_integral_sub_integral_le`: the bound above.
* `TauCeti.memLp_sqrt_rnDeriv_add_mul_norm_and_integral_sq_le`: the weight `(√p + √q) ‖f‖` of
  the proof is square-integrable, with `∫ ((√p + √q) ‖f‖)² ≤ 2 (E^μ ‖f‖² + E^{μ'} ‖f‖²)`.

## References

* A. M. Stuart, *Inverse problems: a Bayesian perspective*, Acta Numerica 19 (2010), 451–559,
  Lemma 6.37, p. 546.
* T. J. Sullivan, *Introduction to Uncertainty Quantification*, Springer, 2015,
  Proposition 5.12, p. 85.
* K. Law, A. Stuart and K. Zygalakis, *Data Assimilation*, Springer, 2015, Lemma 1.30, p. 17.
-/

public section

open MeasureTheory

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- For σ-finite `μ`, `μ'` with densities `p`, `q` relative to `μ + μ'` and `f` square-integrable
under both, `(√p + √q) ‖f‖` is square-integrable under `μ + μ'`, with
`∫ ((√p + √q) ‖f‖)² d(μ + μ') ≤ 2 (∫ ‖f‖² dμ + ∫ ‖f‖² dμ')`, since `(√p + √q)² ≤ 2 (p + q)`. -/
theorem memLp_sqrt_rnDeriv_add_mul_norm_and_integral_sq_le {W : Type*} [NormedAddCommGroup W]
    {μ μ' : Measure X} [SigmaFinite μ] [SigmaFinite μ'] {f : X → W} (hf : MemLp f 2 μ)
    (hf' : MemLp f 2 μ') :
    MemLp (fun x ↦ (√(μ.rnDeriv (μ + μ') x).toReal + √(μ'.rnDeriv (μ + μ') x).toReal) * ‖f x‖)
        2 (μ + μ') ∧
      ∫ x, ((√(μ.rnDeriv (μ + μ') x).toReal + √(μ'.rnDeriv (μ + μ') x).toReal) * ‖f x‖) ^ 2
          ∂(μ + μ') ≤ 2 * (∫ x, ‖f x‖ ^ 2 ∂μ + ∫ x, ‖f x‖ ^ 2 ∂μ') := by
  have hμ := Measure.absolutelyContinuous_self_add μ μ'
  have hμ' := Measure.absolutelyContinuous_add_self μ μ'
  set p : X → ℝ := fun x ↦ (μ.rnDeriv (μ + μ') x).toReal
  set q : X → ℝ := fun x ↦ (μ'.rnDeriv (μ + μ') x).toReal
  -- the squared norm of `f`, weighted by either density, is integrable
  have hpf : Integrable (fun x ↦ p x * ‖f x‖ ^ 2) (μ + μ') :=
    (integrable_toReal_rnDeriv_mul_iff hμ).2 hf.norm.integrable_sq
  have hqf : Integrable (fun x ↦ q x * ‖f x‖ ^ 2) (μ + μ') :=
    (integrable_toReal_rnDeriv_mul_iff hμ').2 hf'.norm.integrable_sq
  have hb2 (x : X) :
      ((√(p x) + √(q x)) * ‖f x‖) ^ 2 ≤ 2 * (p x * ‖f x‖ ^ 2 + q x * ‖f x‖ ^ 2) := by
    have hpq : (√(p x) + √(q x)) ^ 2 ≤ 2 * (p x + q x) := by
      have hp : 0 ≤ p x := ENNReal.toReal_nonneg
      have hq : 0 ≤ q x := ENNReal.toReal_nonneg
      nlinarith [sq_nonneg (√(p x) - √(q x)), Real.sq_sqrt hp, Real.sq_sqrt hq]
    calc ((√(p x) + √(q x)) * ‖f x‖) ^ 2 = (√(p x) + √(q x)) ^ 2 * ‖f x‖ ^ 2 := mul_pow _ _ _
      _ ≤ 2 * (p x + q x) * ‖f x‖ ^ 2 := by gcongr
      _ = _ := by ring
  have hbm : AEStronglyMeasurable (fun x ↦ (√(p x) + √(q x)) * ‖f x‖) (μ + μ') :=
    ((μ.measurable_rnDeriv _).ennreal_toReal.sqrt.add
      (μ'.measurable_rnDeriv _).ennreal_toReal.sqrt).aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.add_measure hf'.aestronglyMeasurable).norm
  have hbint : Integrable (fun x ↦ ((√(p x) + √(q x)) * ‖f x‖) ^ 2) (μ + μ') :=
    ((hpf.add hqf).const_mul 2).mono' (hbm.pow 2) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hb2 x)
  refine ⟨(memLp_two_iff_integrable_sq hbm).2 hbint, ?_⟩
  refine (integral_mono hbint ((hpf.add hqf).const_mul 2) hb2).trans_eq ?_
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add hpf hqf, integral_toReal_rnDeriv_mul hμ, integral_toReal_rnDeriv_mul hμ']

/-- **Expectations under Hellinger-close measures.** For probability measures `μ`, `μ'` and `f`
square-integrable under both, `‖E^μ f - E^{μ'} f‖ ≤ √(2 (E^μ ‖f‖² + E^{μ'} ‖f‖²) · H²(μ, μ'))`,
with `H² = sqHellinger μ μ'`. -/
theorem norm_integral_sub_integral_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ μ' : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (f : X → W) (hf : MemLp f 2 μ) (hf' : MemLp f 2 μ') :
    ‖∫ x, f x ∂μ - ∫ x, f x ∂μ'‖ ≤
      √(2 * (∫ x, ‖f x‖ ^ 2 ∂μ + ∫ x, ‖f x‖ ^ 2 ∂μ') * sqHellinger μ μ') := by
  by_cases hW : CompleteSpace W
  swap
  · simp [integral_of_not_completeSpace hW]
  have hμ := Measure.absolutelyContinuous_self_add μ μ'
  have hμ' := Measure.absolutelyContinuous_add_self μ μ'
  obtain ⟨hb, hB⟩ := memLp_sqrt_rnDeriv_add_mul_norm_and_integral_sq_le hf hf'
  set p : X → ℝ := fun x ↦ (μ.rnDeriv (μ + μ') x).toReal
  set q : X → ℝ := fun x ↦ (μ'.rnDeriv (μ + μ') x).toReal
  have ha : MemLp (fun x ↦ |√(p x) - √(q x)|) 2 (μ + μ') :=
    ((Measure.memLp_two_sqrt_toReal_rnDeriv μ _).sub
      (Measure.memLp_two_sqrt_toReal_rnDeriv μ' _)).abs
  -- the difference of the expectations is `∫ (p - q) f d(μ + μ')`
  have hdiff : ∫ x, f x ∂μ - ∫ x, f x ∂μ' = ∫ x, (p x - q x) • f x ∂(μ + μ') := by
    simp only [sub_smul]
    rw [integral_sub ((integrable_rnDeriv_smul_iff hμ).2 (hf.integrable one_le_two))
      ((integrable_rnDeriv_smul_iff hμ').2 (hf'.integrable one_le_two)),
      integral_rnDeriv_smul hμ, integral_rnDeriv_smul hμ']
  -- `|p - q| ‖f‖ = |√p - √q| (√p + √q) ‖f‖`
  have hab : ∫ x, ‖(p x - q x) • f x‖ ∂(μ + μ') =
      ∫ x, |√(p x) - √(q x)| * ((√(p x) + √(q x)) * ‖f x‖) ∂(μ + μ') := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    beta_reduce
    have hpq : p x - q x = (√(p x) - √(q x)) * (√(p x) + √(q x)) := by
      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt ENNReal.toReal_nonneg,
        Real.sq_sqrt ENNReal.toReal_nonneg]
    rw [norm_smul, Real.norm_eq_abs, hpq, abs_mul,
      abs_of_nonneg (add_nonneg (Real.sqrt_nonneg (p x)) (Real.sqrt_nonneg (q x))), mul_assoc]
  have hH : ∫ x, |√(p x) - √(q x)| ^ 2 ∂(μ + μ') = sqHellinger μ μ' := by
    simp only [sq_abs]
    exact (sqHellinger_eq_integral hμ hμ').symm
  rw [hdiff]
  refine Real.le_sqrt_of_sq_le ?_
  calc ‖∫ x, (p x - q x) • f x ∂(μ + μ')‖ ^ 2
      ≤ (∫ x, |√(p x) - √(q x)| * ((√(p x) + √(q x)) * ‖f x‖) ∂(μ + μ')) ^ 2 := by
        rw [← hab]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
    _ ≤ (∫ x, |√(p x) - √(q x)| ^ 2 ∂(μ + μ')) *
          ∫ x, ((√(p x) + √(q x)) * ‖f x‖) ^ 2 ∂(μ + μ') :=
        sq_integral_mul_le_integral_sq_mul_integral_sq ha hb
    _ ≤ sqHellinger μ μ' * (2 * (∫ x, ‖f x‖ ^ 2 ∂μ + ∫ x, ‖f x‖ ^ 2 ∂μ')) := by
        rw [hH]
        exact mul_le_mul_of_nonneg_left hB (sqHellinger_nonneg μ μ')
    _ = _ := mul_comm _ _

end TauCeti
