/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.Basic
public import TauCeti.Analysis.Normed.Module.GaussianSum.WeakTwo
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import TauCeti.Analysis.Normed.Module.GaussianSum.Distribution

/-!
# The real covariance of circular Gaussian sums

The normalized `circularRealFamily` represents a finite circular Gaussian sum as a real one. This
is the complex case of
`MeasureTheory.Measure.IsStandardGaussianLaw.identDistrib_sum_smul_gaussianSumCLM`. The largest
variance of `f S`, where `S` is the real sum and `f` ranges over the real continuous linear
functionals of norm at most one, is the square of the real weak `L²` norm of its family. By
`weakLpNorm_circularRealFamily_sq` it is half the square of the complex weak `L²` norm of the
original family. The circular coefficients have second absolute moment one. The ambient complex
normed space may be incomplete and need not be separable.

The comparisons of circular Gaussian sums under covariance domination are the complex cases of
`MeasureTheory.Measure.IsStandardGaussianLaw.measure_preimage_sum_smul_le_of_forall_dual` for
symmetric convex sets, `measure_lt_norm_sum_smul_le_of_forall_dual` in the same namespace for norm
tails, and `mul_lawNorm_le_mul_lawNorm_of_forall_dual` for moments. The real-part hypothesis of
`TauCeti.sum_norm_sq_le_of_forall_sum_re_sq_le` in `GaussianSum.WeakTwo` also supplies their
covariance hypothesis.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 14–16.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {ι : Type*} [Fintype ι]

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

/-- The real coefficient family representing a standard circular Gaussian sum: each vector
and its imaginary rotation are scaled by `1 / √2`. -/
def circularRealFamily (x : ι → E) : ι ⊕ ι → E :=
  Sum.elim (fun i ↦ (Real.sqrt 2)⁻¹ • x i)
    (fun i ↦ (Real.sqrt 2)⁻¹ • (Complex.I • x i))

omit [Fintype ι] in
@[simp]
theorem circularRealFamily_apply_inl (x : ι → E) (i : ι) :
    circularRealFamily x (.inl i) = (Real.sqrt 2)⁻¹ • x i := (rfl)

omit [Fintype ι] in
@[simp]
theorem circularRealFamily_apply_inr (x : ι → E) (i : ι) :
    circularRealFamily x (.inr i) = (Real.sqrt 2)⁻¹ • (Complex.I • x i) := (rfl)

/-- The squared real weak `L²` norm of the circular real coefficient family is half the
squared complex weak `L²` norm of the original family. -/
theorem weakLpNorm_circularRealFamily_sq (x : ι → E) :
    weakLpNorm (𝕜 := ℝ) 2 (circularRealFamily x) ^ 2 =
      weakLpNorm (𝕜 := ℂ) 2 x ^ 2 / 2 := by
  have heval (f : StrongDual ℝ E) :
      ‖WithLp.toLp 2 (fun i ↦ f (circularRealFamily x i))‖ ^ 2 =
        ‖WithLp.toLp 2 (fun i ↦ (f.extendRCLike : StrongDual ℂ E) (x i))‖ ^ 2 / 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, circularRealFamily, ← RCLike.I_to_complex,
      StrongDual.sum_sq_apply_sum_elim_smul (𝕜 := ℂ), inv_pow, Real.sq_sqrt zero_le_two]
    ring
  apply le_antisymm
  · obtain ⟨f, hf, heq⟩ := exists_norm_le_one_norm_eval_eq_weakLpNorm
      (𝕜 := ℝ) 2 (circularRealFamily x)
    have hb := (norm_eval_le_weakLpNorm 2 x (f.extendRCLike : StrongDual ℂ E)).trans
      (mul_le_of_le_one_right (by positivity) (by simpa using hf))
    rw [← heq, heval]
    gcongr
  · obtain ⟨g, hg, heq⟩ := exists_norm_le_one_norm_eval_eq_weakLpNorm (𝕜 := ℂ) 2 x
    obtain ⟨f, rfl⟩ := (StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ) (F := E)).surjective g
    simp only [StrongDual.extendRCLikeₗᵢ_apply] at hg heq
    have hb := (norm_eval_le_weakLpNorm 2 (circularRealFamily x) f).trans
      (mul_le_of_le_one_right (by positivity) (by simpa using hg))
    rw [← heq, ← heval]
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2

end Seminormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A circular Gaussian sum has the same law as the real Gaussian sum of its normalized
real coefficient family. -/
theorem identDistrib_complexGaussianSum_real [MeasurableSpace E] [BorelSpace E]
    (x : ι → E) :
    IdentDistrib (fun z : ι → ℂ ↦ ∑ i, z i • x i)
      (gaussianSumCLM (circularRealFamily x))
      (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar)
      (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))) := by
  simpa only [circularRealFamily, RCLike.I_to_complex, Complex.norm_I, one_add_one_eq_two] using
    Measure.isStandardGaussianLaw_properComplexGaussianScalar.identDistrib_sum_smul_gaussianSumCLM x

end TauCeti
