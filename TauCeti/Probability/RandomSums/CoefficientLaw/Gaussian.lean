/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.RCLike.Extend
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Standard Gaussian coefficients as Gaussian measures, and their linear combinations

Over either real or complex scalars, a linear combination of independent standard Gaussian
coefficients has the law of a single coefficient scaled by the Euclidean norm of its weights.
This law identity allows Gaussian arrays to be summed along either coordinate before taking
random norms. The proof uses the real Gaussian linear-form law
`TauCeti.Probability.map_dotProduct_pi_gaussianReal` and the real-projection characterization
of `MeasureTheory.Measure.IsStandardGaussianLaw` to compute the law of the real part
(`MeasureTheory.Measure.IsStandardGaussianLaw.map_re_sum_mul_pi`). For vector-valued sums,
`MeasureTheory.Measure.IsStandardGaussianLaw.map_dual_sum_smul` gives the Gaussian law of
each real projection. These two results hold for every σ-algebra on the scalars that contains
the open sets, for instance a completion of the Borel σ-algebra.

A standard Gaussian law on either scalar field is also a Gaussian measure on that field regarded as
a real Banach space (`MeasureTheory.Measure.IsStandardGaussianLaw.isGaussian`), and a finite family
of independent standard Gaussian coefficients is centred
(`MeasureTheory.Measure.IsStandardGaussianLaw.integral_id_pi_eq_zero`), so results on centred
Gaussian measures apply to real and circular coefficients alike.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.6.a, proof of Proposition 8.6.3, pp. 236–237.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

omit [BorelSpace 𝕜] in
/-- The real part of a linear combination of independent standard Gaussian coefficients is
centered Gaussian. Its variance is the sum of the squared moduli of the weights, divided by
`1 + ‖I‖`, which is two over the complex field and one over the reals. The σ-algebra need only
contain the open sets. -/
theorem IsStandardGaussianLaw.map_re_sum_mul_pi [OpensMeasurableSpace 𝕜] {κ : Type*} [Fintype κ]
    {ν : Measure 𝕜} (hν : IsStandardGaussianLaw ν) (a : κ → 𝕜) :
    (Measure.pi fun _ : κ ↦ ν).map (fun z ↦ RCLike.re (∑ j, a j * z j)) =
      gaussianReal 0 ((∑ j, ‖a j‖₊ ^ 2) / (1 + ‖(RCLike.I : 𝕜)‖₊)) := by
  have := hν.isProbabilityMeasure
  have hm (j : κ) : Measurable fun w : 𝕜 ↦ RCLike.re (a j * w) :=
    (RCLike.continuous_re.comp (continuous_const_mul (a j))).measurable
  have hmp : Measurable fun (z : κ → 𝕜) j ↦ RCLike.re (a j * z j) :=
    Measurable.of_eval fun j ↦ (hm j).comp (measurable_pi_apply j)
  -- The real parts of the terms are independent real Gaussians.
  have hcoord : (Measure.pi fun _ : κ ↦ ν).map (fun z j ↦ RCLike.re (a j * z j)) =
      Measure.pi fun j ↦ gaussianReal 0 (‖a j‖₊ ^ 2 / (1 + ‖(RCLike.I : 𝕜)‖₊)) := by
    rw [Measure.pi_map_pi (f := fun j w ↦ RCLike.re (a j * w)) fun j ↦ (hm j).aemeasurable]
    exact congrArg Measure.pi (funext fun j ↦ isStandardGaussianLaw_iff.1 hν (a j))
  have hsum : (fun z : κ → 𝕜 ↦ RCLike.re (∑ j, a j * z j)) =
      (fun w : κ → ℝ ↦ (fun _ ↦ (1 : ℝ)) ⬝ᵥ w) ∘ fun z j ↦ RCLike.re (a j * z j) := by
    funext z
    simp [dotProduct]
  rw [hsum, ← Measure.map_map (by fun_prop) hmp, hcoord, map_dotProduct_pi_gaussianReal]
  congr 1
  · simp
  · simp only [nnNorm_one, one_pow, mul_one]
    rw [← Finset.sum_div]

/-- A linear combination of independent standard Gaussian coefficients has the law of one
coefficient multiplied by the Euclidean norm of its weights, including zero weights and
empty index types. -/
theorem IsStandardGaussianLaw.map_sum_mul_pi {κ : Type*} [Fintype κ]
    {ν : Measure 𝕜} (hν : IsStandardGaussianLaw ν) (a : κ → 𝕜) :
    (Measure.pi fun _ : κ ↦ ν).map (fun z ↦ ∑ j, a j * z j) =
      ν.map (fun w ↦ (‖WithLp.toLp 2 a‖ : 𝕜) * w) := by
  have := hν.isProbabilityMeasure
  -- It suffices to compare the real projections along every `b`.
  refine ext_of_map_re_mul fun b ↦ ?_
  set c : 𝕜 := (‖WithLp.toLp 2 a‖ : 𝕜)
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  have hR : ν.map ((fun z ↦ RCLike.re (b * z)) ∘ fun w ↦ c * w) =
      gaussianReal 0 (‖b * c‖₊ ^ 2 / (1 + ‖(RCLike.I : 𝕜)‖₊)) := by
    simpa [Function.comp_def, mul_assoc] using isStandardGaussianLaw_iff.1 hν (b * c)
  -- The real projection of the sum is the real part of the sum with weights `b * a j`.
  have hsum : (fun z : κ → 𝕜 ↦ RCLike.re (b * ∑ j, a j * z j)) =
      fun z ↦ RCLike.re (∑ j, b * a j * z j) := by
    funext z
    simp only [Finset.mul_sum, mul_assoc]
  rw [Function.comp_def, hsum, hν.map_re_sum_mul_pi fun j ↦ b * a j, hR]
  -- The variances add up to the squared Euclidean norm of `b • a`.
  congr 2
  ext
  have hc : ‖c‖ = ‖WithLp.toLp 2 a‖ := by simp [c]
  push_cast
  rw [norm_mul, mul_pow, hc, EuclideanSpace.norm_sq_eq]
  simp [norm_mul, mul_pow, Finset.mul_sum]

omit [BorelSpace 𝕜] in
/-- Each real projection of a standard Gaussian sum is centered Gaussian. Its variance is
the sum of `‖f.extendRCLike (x i)‖ ^ 2` over the vectors `x i`, divided by `1 + ‖I‖`, which
is two over the complex field and one over the reals. The target may be any topological vector
space, and the σ-algebra on the scalars need only contain the open sets. -/
theorem IsStandardGaussianLaw.map_dual_sum_smul [OpensMeasurableSpace 𝕜] {ι E : Type*}
    [Fintype ι] {g : Measure 𝕜}
    [TopologicalSpace E] [AddCommGroup E] [Module 𝕜 E]
    [ContinuousConstSMul 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (hg : IsStandardGaussianLaw g) (x : ι → E) (f : StrongDual ℝ E) :
    (Measure.pi fun _ : ι ↦ g).map (fun z ↦ f (∑ i, z i • x i)) =
      gaussianReal 0 ((∑ i, ‖(f.extendRCLike : StrongDual 𝕜 E) (x i)‖₊ ^ 2) /
        (1 + ‖(RCLike.I : 𝕜)‖₊)) := by
  have he : (fun z : ι → 𝕜 ↦ f (∑ i, z i • x i)) =
      fun z ↦ RCLike.re (∑ i, (f.extendRCLike : StrongDual 𝕜 E) (x i) * z i) := by
    funext z
    rw [← f.re_extendRCLike_apply (𝕜 := 𝕜)]
    simp only [_root_.map_sum, map_smul, smul_eq_mul, mul_comm]
  rw [he, hg.map_re_sum_mul_pi]

omit [BorelSpace 𝕜] in
/-- A standard Gaussian law is a Gaussian measure on the scalar field, regarded as a real Banach
space. The σ-algebra need only contain the open sets. -/
theorem IsStandardGaussianLaw.isGaussian [OpensMeasurableSpace 𝕜] {ν : Measure 𝕜}
    (hν : IsStandardGaussianLaw ν) : IsGaussian ν := by
  refine isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
  -- Every real functional on `𝕜` is `z ↦ re (a * z)` for some scalar `a`.
  rw [← funext (StrongDual.re_extendRCLike_one_mul L)]
  exact ⟨0, _, isStandardGaussianLaw_iff.1 hν _⟩

/-- A finite family of independent standard Gaussian coefficients is centred: the product law has
mean zero. -/
theorem IsStandardGaussianLaw.integral_id_pi_eq_zero {ι : Type*} [Fintype ι] {ν : Measure 𝕜}
    (hν : IsStandardGaussianLaw ν) : (Measure.pi fun _ : ι ↦ ν)[id] = 0 := by
  have := hν.isProbabilityMeasure
  have := hν.symmetricLaw.isNegInvariant
  exact integral_eq_zero_of_odd (.of_forall fun _ ↦ rfl)

end MeasureTheory.Measure
