/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Concentration.Poincare.LogSobolev
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Basic
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Sharpness
import TauCeti.Probability.Concentration.Poincare.Herbst
import TauCeti.Probability.Concentration.Poincare.Tensorization
import TauCeti.Probability.Concentration.Poincare.Transport

/-!
# The Gaussian logarithmic Sobolev inequality in finite dimension

The standard Gaussian `ProbabilityTheory.stdGaussian E` on a finite-dimensional real inner
product space `E` satisfies the logarithmic Sobolev inequality
`Ent(f²) ≤ 2 ∫ ‖∇f‖² d(stdGaussian E)` for the full smooth test class, with a constant that does
not depend on the dimension. On a nontrivial space the admissible constants are exactly those at
least `1`. As a consequence, every `K`-Lipschitz function `f` satisfies the Gaussian
concentration inequality `P(|f - E f| ≥ t) ≤ 2 exp (-t² / (2 K²))` for every `t ≥ 0`, and the
one-sided bound `P(f - E f ≥ t) ≤ exp (-t² / (2 K²))`.

The one-dimensional inequality is `TauCeti.Probability.logSobolevInequality_gaussianReal_zero_one`.
Tensorization (`MeasureTheory.Measure.LogSobolevInequality.piLp`) gives the product of standard
Gaussians on `EuclideanSpace ℝ (Fin d)`, and transport along the linear isometry given by an
orthonormal basis (`MeasureTheory.Measure.LogSobolevInequality.map_linearIsometryEquiv`) gives
`stdGaussian E`. Conversely, a constant for `stdGaussian E` is a constant for each coordinate
marginal, which is the one-dimensional standard Gaussian, so it is at least `1` by
`TauCeti.Probability.one_le_of_logSobolevInequality_gaussianReal`.

## Main results

* `TauCeti.Probability.logSobolevInequality_stdGaussian`: the log-Sobolev inequality with
  constant `1`, in every dimension including zero.
* `TauCeti.Probability.logSobolevInequality_stdGaussian_iff`: on a nontrivial space, the
  constant `C` is admissible iff `1 ≤ C`.
* `TauCeti.Probability.measureReal_abs_sub_integral_ge_le_of_lipschitzWith_stdGaussian`:
  Gaussian concentration of Lipschitz functions about their mean.
* `TauCeti.Probability.measureReal_sub_integral_ge_le_of_lipschitzWith_stdGaussian` and
  `TauCeti.Probability.measureReal_integral_sub_ge_le_of_lipschitzWith_stdGaussian`: the one-sided
  bounds `P(f - E f ≥ t) ≤ exp (-t² / (2 K²))` and `P(E f - f ≥ t) ≤ exp (-t² / (2 K²))`.
* `ProbabilityTheory.HasLaw.toLp_stdGaussian`: an array with independent standard Gaussian
  coordinates, viewed in Euclidean space, has the standard Gaussian law.
* `ProbabilityTheory.HasLaw.measureReal_abs_sub_integral_ge_le_of_lipschitzWith_pi`:
  the same concentration for a Lipschitz function of an array with independent standard Gaussian
  coordinates (a `HasLaw` to `Measure.pi fun _ ↦ gaussianReal 0 1`), transported along
  `map_pi_eq_stdGaussian`.
* `TauCeti.Probability.logSobolevInequality_multivariateGaussian`: the Gaussian with covariance
  matrix `S` satisfies the inequality with constant the `L²` operator norm of `S`, by
  `MeasureTheory.Measure.LogSobolevInequality.map_continuousLinearMap`: the law is the image of
  the standard Gaussian under `x ↦ m + √S x`, and `‖√S‖² ≤ ‖S‖`. When `S` is positive
  semidefinite this is the equality `‖√S‖² = ‖S‖` given by the C⋆-identity; otherwise `√S = 0`,
  the law is the Dirac mass at `m`, and `‖√S‖² = 0`.
* `TauCeti.Probability.logSobolevInequality_multivariateGaussian_smul_one`: in particular the
  isotropic Gaussian with covariance `v I`, `v ≥ 0`, satisfies the inequality with constant `v`.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, §2.3 and
  §4.4.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorems 5.4 and 5.6.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The Gaussian logarithmic Sobolev inequality.** The standard Gaussian on a
finite-dimensional real inner product space satisfies the full smooth-test log-Sobolev
inequality with constant `1`. This includes dimension zero. -/
theorem logSobolevInequality_stdGaussian : (stdGaussian E).LogSobolevInequality 1 := by
  have hpi :
      (stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).LogSobolevInequality 1 := by
    rw [← map_pi_eq_stdGaussian]
    exact Measure.LogSobolevInequality.piLp (fun _ ↦ gaussianReal 0 1) 1
      (fun _ ↦ logSobolevInequality_gaussianReal_zero_one)
  simpa only [stdGaussian_map] using
    hpi.map_linearIsometryEquiv (stdOrthonormalBasis ℝ E).repr.symm

/-- On a nontrivial finite-dimensional real inner product space, the standard Gaussian has
log-Sobolev constant `C` exactly when `1 ≤ C`. -/
theorem logSobolevInequality_stdGaussian_iff [Nontrivial E] {C : ℝ} :
    (stdGaussian E).LogSobolevInequality C ↔ 1 ≤ C := by
  refine ⟨fun h ↦ ?_, fun h ↦ (logSobolevInequality_stdGaussian E).mono h⟩
  have hpi := h.map_linearIsometryEquiv (stdOrthonormalBasis ℝ E).repr
  rw [stdGaussian_map, ← map_pi_eq_stdGaussian] at hpi
  exact one_le_of_logSobolevInequality_gaussianReal (hpi.of_piLp ⟨0, Module.finrank_pos⟩)

/-- **Gaussian concentration of Lipschitz functions.** Under the standard Gaussian on a
finite-dimensional real inner product space, a `K`-Lipschitz function deviates from its mean by
at least `t ≥ 0` with probability at most `2 exp (-t² / (2 K²))`, whatever the dimension. -/
theorem measureReal_abs_sub_integral_ge_le_of_lipschitzWith_stdGaussian {f : E → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian E).real {x | t ≤ |f x - ∫ y, f y ∂stdGaussian E|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (K : ℝ) ^ 2)) := by
  simpa only [one_mul] using
    (logSobolevInequality_stdGaussian E).measureReal_abs_sub_integral_ge_le_of_lipschitzWith hf ht

/-- **One-sided Gaussian concentration of Lipschitz functions.** Under the standard Gaussian on a
finite-dimensional real inner product space, a `K`-Lipschitz function exceeds its mean by at
least `t ≥ 0` with probability at most `exp (-t² / (2 K²))`, whatever the dimension. For `K = 0`
the right side is `1`. -/
theorem measureReal_sub_integral_ge_le_of_lipschitzWith_stdGaussian {f : E → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian E).real {x | t ≤ f x - ∫ y, f y ∂stdGaussian E} ≤
      Real.exp (-t ^ 2 / (2 * (K : ℝ) ^ 2)) := by
  simpa only [one_mul] using
    (logSobolevInequality_stdGaussian E).measureReal_sub_integral_ge_le_of_lipschitzWith hf ht

/-- **One-sided Gaussian concentration of Lipschitz functions below the mean.** Under the
standard Gaussian on a finite-dimensional real inner product space, a `K`-Lipschitz function
falls below its mean by at least `t ≥ 0` with probability at most `exp (-t² / (2 K²))`, whatever
the dimension. -/
theorem measureReal_integral_sub_ge_le_of_lipschitzWith_stdGaussian {f : E → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian E).real {x | t ≤ (∫ y, f y ∂stdGaussian E) - f x} ≤
      Real.exp (-t ^ 2 / (2 * (K : ℝ) ^ 2)) := by
  simpa only [one_mul] using
    (logSobolevInequality_stdGaussian E).measureReal_integral_sub_ge_le_of_lipschitzWith hf ht

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

/-- An array `G` of independent standard Gaussian coordinates, viewed in the Euclidean space of
its index type, has the standard Gaussian law. -/
theorem toLp_stdGaussian {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ι → ℝ} (hG : HasLaw G (Measure.pi fun _ ↦ gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (G ω)) (stdGaussian (EuclideanSpace ℝ ι)) P :=
  HasLaw.comp ⟨by fun_prop, map_pi_eq_stdGaussian⟩ hG

/-- **Gaussian concentration for an array of independent standard Gaussians.** If `G` has
independent standard Gaussian coordinates indexed by a finite type `ι`, then a function `F` that
is `K`-Lipschitz for the Euclidean norm, evaluated at `G`, deviates from its mean by at least
`t ≥ 0` with probability at most `2 exp (-t² / (2 K²))`, whatever the number of coordinates. -/
theorem measureReal_abs_sub_integral_ge_le_of_lipschitzWith_pi {ι Ω : Type*}
    [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → ι → ℝ}
    (hG : HasLaw G (Measure.pi fun _ ↦ gaussianReal 0 1) P) {F : EuclideanSpace ℝ ι → ℝ}
    {K : ℝ≥0} (hF : LipschitzWith K F) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |F (WithLp.toLp 2 (G ω)) - ∫ ω', F (WithLp.toLp 2 (G ω')) ∂P|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (K : ℝ) ^ 2)) := by
  have hY := hG.toLp_stdGaussian
  have hmean : ∫ ω, F (WithLp.toLp 2 (G ω)) ∂P = ∫ x, F x ∂stdGaussian (EuclideanSpace ℝ ι) :=
    hY.integral_comp hF.continuous.aestronglyMeasurable
  have hS : MeasurableSet
      {x : EuclideanSpace ℝ ι | t ≤ |F x - ∫ y, F y ∂stdGaussian (EuclideanSpace ℝ ι)|} :=
    measurableSet_le measurable_const (hF.continuous.sub continuous_const).abs.measurable
  rw [hmean]
  exact (hY.measureReal_eq hS).le.trans
    (measureReal_abs_sub_integral_ge_le_of_lipschitzWith_stdGaussian _ hF ht)

end ProbabilityTheory.HasLaw

namespace TauCeti.Probability

section multivariateGaussian

open scoped MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The log-Sobolev inequality for a Gaussian with covariance `S`.** The multivariate Gaussian
with mean `m` and covariance matrix `S` satisfies the logarithmic Sobolev inequality with
constant the `L²` operator norm `‖S‖`, which is the largest eigenvalue of `S` when `S` is
positive semidefinite. When `S` is not positive semidefinite the law is the Dirac mass at `m`,
and the bound still holds. -/
theorem logSobolevInequality_multivariateGaussian (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) : (multivariateGaussian m S).LogSobolevInequality ‖S‖ := by
  let L := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt S)
  have hL : ‖L‖ ^ 2 ≤ ‖S‖ := by
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    by_cases hS : 0 ≤ S
    · have hsa : (CFC.sqrt S).conjTranspose = CFC.sqrt S :=
        (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg S)).star_eq
      rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hsa, CFC.sqrt_mul_sqrt_self S hS]
    · rw [CFC.sqrt_of_not_nonneg hS, norm_zero, sq, zero_mul]
      exact norm_nonneg S
  have h := ((logSobolevInequality_stdGaussian (EuclideanSpace ℝ ι)).map_continuousLinearMap
    zero_le_one L).map_add_right m
  have hmap :
      ((stdGaussian (EuclideanSpace ℝ ι)).map L).map (· + m) = multivariateGaussian m S := by
    rw [Measure.map_map (measurable_add_const m) L.continuous.measurable, multivariateGaussian]
    congr 1
    funext x
    exact add_comm _ _
  rw [hmap, mul_one] at h
  exact h.mono hL

/-- **The log-Sobolev inequality for an isotropic Gaussian.** For `v ≥ 0`, the Gaussian with mean
`m` and covariance `v I` satisfies the logarithmic Sobolev inequality with constant `v`. -/
theorem logSobolevInequality_multivariateGaussian_smul_one (m : EuclideanSpace ℝ ι) {v : ℝ}
    (hv : 0 ≤ v) : (multivariateGaussian m (v • 1)).LogSobolevInequality v := by
  refine (logSobolevInequality_multivariateGaussian m _).mono ?_
  rw [Matrix.smul_one_eq_diagonal, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_const_le v).trans_eq (Real.norm_of_nonneg hv)

end multivariateGaussian

end TauCeti.Probability
