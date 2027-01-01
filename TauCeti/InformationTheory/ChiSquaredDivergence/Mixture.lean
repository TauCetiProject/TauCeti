/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.InformationTheory.ChiSquaredDivergence.Basic
public import TauCeti.Probability.Distributions.Gaussian.Location
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Mixture.Basic

/-!
# Chi-squared divergence of a mixture

For a mixture of alternatives to a simple null law, the second moment of the likelihood ratio
controls how well a test can distinguish the null from the mixture. The identity
`TauCeti.one_add_chiSqDiv_comp` expresses this second moment as an average over two independent
draws from the mixing law. It uses `MeasureTheory.Measure.rnDeriv_bind_withDensity` and holds
also for infinite second moments.

For Gaussian shifts with common noise level `σ`, the contribution of a pair of means `θ, θ'` is
`exp (⟪θ, θ'⟫ / σ²)`. Thus `TauCeti.one_add_chiSqDiv_gaussianMixture` reduces the divergence
calculation to the geometry of the prior on the means. For independent random signs, the
moment factors into a product of hyperbolic cosines by
`TauCeti.Probability.mgf_id_rademacherMeasure`. The resulting exponential bound is used in
the lower bound for detection in Gaussian noise.

## Reference

* Yu. I. Ingster and I. A. Suslina, *Nonparametric Goodness-of-Fit Testing under Gaussian
  Models*, Springer, 2003, §1.4.3 (the detection boundary).
-/

public section

open MeasureTheory ProbabilityTheory
open Real (exp exp_nonneg exp_add)
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

/-- The chi-squared divergence of a mixture from a common reference law, plus one, is the
average of the likelihood ratio of one component under an independently chosen component.
The densities need only be jointly almost everywhere measurable. -/
theorem one_add_chiSqDiv_comp {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {π : Measure Θ} [IsProbabilityMeasure π] {Q : Measure X} [IsProbabilityMeasure Q]
    {κ : Kernel Θ X} [IsMarkovKernel κ] {f : Θ → X → ℝ≥0∞}
    (hf : AEMeasurable f.uncurry (π.prod Q))
    (hκ : ∀ᵐ θ ∂π, κ θ = Q.withDensity (f θ)) :
    1 + chiSqDiv (κ ∘ₘ π) Q = ∫⁻ θ, ∫⁻ θ', ∫⁻ y, f θ' y ∂κ θ ∂π ∂π := by
  have hac : κ ∘ₘ π ≪ Q := by
    rw [Measure.bind_eq_withDensity_of_ae_eq π Q hf hκ]
    exact withDensity_absolutelyContinuous _ _
  have hr := Measure.rnDeriv_bind_withDensity (K := κ) hf hκ
  have hm := (κ ∘ₘ π).measurable_rnDeriv Q
  rw [one_add_chiSqDiv_of_absolutelyContinuous hac]
  simp_rw [sq]
  rw [lintegral_rnDeriv_mul hac hm.aemeasurable,
    Measure.lintegral_bind κ.aemeasurable hm.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hκ] with θ hθ
  have hθQ : κ θ ≪ Q := hθ ▸ withDensity_absolutelyContinuous _ _
  rw [lintegral_congr_ae (hθQ.ae_eq hr)]
  exact (lintegral_lintegral_swap (hf.mono_ac (.prod .rfl hθQ))).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Gaussian mixture identity.** For any probability law on the means, the chi-squared
divergence of the resulting Gaussian location mixture from the centered noise law, plus one,
is the exponential moment of the inner product of two independent means divided by the noise
variance. No moment condition on the mixing law is required. -/
theorem one_add_chiSqDiv_gaussianMixture {σ : ℝ} (hσ : σ ≠ 0) (π : Measure E)
    [IsProbabilityMeasure π] :
    1 + chiSqDiv (gaussianLocationKernel E σ ∘ₘ π) (gaussianLocationKernel E σ 0) =
      ∫⁻ θ, ∫⁻ θ', ENNReal.ofReal (exp (⟪θ, θ'⟫ / σ ^ 2)) ∂π ∂π := by
  let L (θ y : E) := ENNReal.ofReal (exp ((⟪y, θ⟫ - ‖θ‖ ^ 2 / 2) / σ ^ 2))
  have hm : Measurable L.uncurry := by unfold L Function.uncurry; fun_prop
  rw [one_add_chiSqDiv_comp hm.aemeasurable
    (.of_forall (gaussianLocationKernel_eq_withDensity hσ))]
  refine lintegral_congr fun θ ↦ lintegral_congr fun θ' ↦ ?_
  have hnorm : ∫⁻ y, L θ' y ∂gaussianLocationKernel E σ 0 = 1 := by
    have h : gaussianLocationKernel E σ θ' Set.univ = 1 := measure_univ
    rw [gaussianLocationKernel_eq_withDensity hσ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h
    exact h
  -- Translating the observation by θ multiplies the likelihood ratio by a constant.
  calc
    _ = ENNReal.ofReal (exp (⟪θ, θ'⟫ / σ ^ 2)) *
          ∫⁻ y, L θ' y ∂gaussianLocationKernel E σ 0 := by
      have hm' : Measurable (L θ') := hm.of_uncurry_left
      rw [gaussianLocationKernel_apply, gaussianLocationKernel_apply,
        lintegral_map hm' (by fun_prop), lintegral_map hm' (by fun_prop),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun z ↦ ?_
      simp only [L, zero_add, inner_add_left]
      rw [← ENNReal.ofReal_mul (exp_nonneg _), ← exp_add]
      congr 2
      ring
    _ = _ := by rw [hnorm, mul_one]

open Probability

/-- For a Gaussian mixture with independent equiprobable means `±a i` in each coordinate,
one plus the chi-squared divergence from pure noise is a product of hyperbolic cosines. -/
theorem one_add_chiSqDiv_gaussianMixture_map_pi_rademacherMeasure {ι : Type*} [Fintype ι]
    {σ : ℝ} (hσ : σ ≠ 0) (a : ι → ℝ) :
    1 + chiSqDiv (gaussianLocationKernel (EuclideanSpace ℝ ι) σ ∘ₘ
        (Measure.pi fun _ : ι ↦ rademacherMeasure).map
          (fun z ↦ WithLp.toLp 2 fun i ↦ a i * z i))
        (gaussianLocationKernel (EuclideanSpace ℝ ι) σ 0) =
      ENNReal.ofReal (∏ i, Real.cosh (a i ^ 2 / σ ^ 2)) := by
  let μ := Measure.pi fun _ : ι ↦ rademacherMeasure
  let T (z : ι → ℝ) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ a i * z i
  have hT : Measurable T := (WithLp.measurable_toLp 2 _).comp (by fun_prop)
  rw [one_add_chiSqDiv_gaussianMixture hσ (μ.map T),
    lintegral_map (by apply Measurable.lintegral_prod_right; unfold Function.uncurry; fun_prop) hT]
  -- For any fixed sign vector the inner average is the same product.
  have hs : ∀ᵐ z ∂μ, ∀ i, z i = 1 ∨ z i = -1 := by
    refine ae_all_iff.mpr fun i ↦ ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure ?_
    exact (measurePreserving_eval (fun _ : ι ↦ rademacherMeasure) i).map_eq
  refine lintegral_eq_const (hs.mono fun z hz ↦ ?_)
  rw [lintegral_map (by fun_prop) hT]
  let t (i : ι) := z i * (a i ^ 2 / σ ^ 2)
  have hinner (w : ι → ℝ) : ⟪T z, T w⟫ / σ ^ 2 = ∑ i, t i * w i := by
    simp only [T, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [t]; ring
  simp_rw [hinner, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ exp_nonneg _)]
  rw [lintegral_fintype_prod_eq_prod (fun _ : ι ↦ rademacherMeasure)
    (f := fun i x ↦ ENNReal.ofReal (exp (t i * x))) (fun i ↦ by fun_prop),
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.cosh_pos _).le)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  refine (ofReal_mgf_eq_lintegral (X := id)
    (integrable_exp_mul_id_rademacherMeasure (t i))).symm.trans ?_
  rw [mgf_id_rademacherMeasure]
  rcases hz i with hi | hi <;> simp [t, hi]

/-- For independent random signs scaled by `ρ / √m` in `m` dimensions, the second moment of
the Gaussian mixture likelihood ratio is at most `exp (ρ⁴ / (2 m σ⁴))`. In dimension zero both
sides are one. -/
theorem one_add_chiSqDiv_gaussianMixture_map_pi_rademacherMeasure_le {ι : Type*} [Fintype ι]
    {σ : ℝ} (hσ : σ ≠ 0) (ρ : ℝ) :
    1 + chiSqDiv (gaussianLocationKernel (EuclideanSpace ℝ ι) σ ∘ₘ
        (Measure.pi fun _ : ι ↦ rademacherMeasure).map
          (fun z ↦ WithLp.toLp 2 fun i ↦ ρ / Real.sqrt (Fintype.card ι) * z i))
        (gaussianLocationKernel (EuclideanSpace ℝ ι) σ 0) ≤
      ENNReal.ofReal (exp (ρ ^ 4 / (2 * Fintype.card ι * σ ^ 4))) := by
  set m := Fintype.card ι
  rw [one_add_chiSqDiv_gaussianMixture_map_pi_rademacherMeasure hσ
    (fun _ : ι ↦ ρ / Real.sqrt m), Finset.prod_const, Finset.card_univ]
  apply ENNReal.ofReal_le_ofReal
  refine (pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) m).trans_eq ?_
  rw [← Real.exp_natCast_mul, div_pow ρ, Real.sq_sqrt (Nat.cast_nonneg m)]
  by_cases hm : m = 0
  · simp [hm]
  congr 1
  field_simp

end TauCeti
