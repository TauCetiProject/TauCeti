/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Analysis.Matrix.MatrixFunction.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# The Cauchy integral formula for matrix functions

Let `f` be holomorphic on an open disc and continuous on its closure, and let the spectrum of the
complex matrix `A` lie in the disc. Then the matrix function `f(A)` is the Cauchy integral
`(2πi)⁻¹ ∮ f(ζ) (ζ I - A)⁻¹ dζ` over the boundary circle, taken entrywise
(`TauCeti.matrixFunction_eq_circleIntegral`). This is Higham's Cauchy integral definition of
`f(A)`, for a circle, and it expresses `f(A)` through the resolvent of `A`, the form in which
matrix functions are differentiated and in which contour solutions of matrix equations are
written.

## Main results

* `TauCeti.matrixFunction_eq_circleIntegral`: the Cauchy integral formula on a circle.

## Implementation notes

The resolvent `(ζ I - A)⁻¹` is the primary function of the jet of `z ↦ (ζ - z)⁻¹`
(`TauCeti.inv_smul_one_sub_eq_primaryFunction`). Expanding it and `f(A)` in the primary functions
of the jets with a single nonzero value (`TauCeti.primaryFunction_eq_sum_smul`) reduces the
formula to the scalar Cauchy formula for derivatives,
`∮ f(ζ) / (ζ - μ)^(j + 1) dζ = 2πi f⁽ʲ⁾(μ) / j!`, at each eigenvalue `μ` and each order `j`
below its index.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008, Def. 1.11 and
  Thm. 1.12, p. 8.
* W. Hackbusch, *Hierarchical Matrices: Algorithms and Analysis*, Springer, 2015, Lemma 14.8,
  p. 358.
-/

public section

open Matrix Complex Metric
open scoped Real

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The Cauchy integral formula for matrix functions.** Let `f` be holomorphic on the open disc
of centre `c` and radius `R` and continuous on its closure, and let the spectrum of `A` lie in the
disc. Then `f(A) = (2πi)⁻¹ ∮ f(ζ) (ζ I - A)⁻¹ dζ`, the contour integral over the boundary circle
being taken entrywise. -/
theorem matrixFunction_eq_circleIntegral (A : Matrix n n ℂ) {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : DiffContOnCl ℂ f (ball c R)) (hA : spectrum ℂ A ⊆ ball c R) :
    matrixFunction f A = (2 * π * I)⁻¹ •
      Matrix.of fun i j ↦ ∮ z in C(c, R), f z * (z • (1 : Matrix n n ℂ) - A)⁻¹ i j := by
  classical
  set s := (Matrix.finite_spectrum A).toFinset
  have hs : spectrum ℂ A ⊆ s := by simp [s]
  -- At an eigenvalue `μ`, the Cauchy kernel `(z - μ)^-(j + 1) f(z)` is integrable on the circle,
  -- with integral `2πi f⁽ʲ⁾(μ) / j!`.
  have hg (μ : ℂ) (hμ : μ ∈ s) (j : ℕ) :
      CircleIntegrable (fun z ↦ (1 / (z - μ) ^ (j + 1)) • f z) c R ∧
        ∮ z in C(c, R), (1 / (z - μ) ^ (j + 1)) • f z =
          (2 * π * I / j.factorial) • iteratedDeriv j f μ := by
    have hμ' : μ ∈ ball c R := hA (by simpa [s] using hμ)
    have hR : 0 < R := pos_of_mem_ball hμ'
    refine ⟨ContinuousOn.circleIntegrable hR.le ?_, hf.circleIntegral_one_div_sub_pow_smul j hμ'⟩
    refine ContinuousOn.smul (continuousOn_const.div
      ((continuous_id.sub continuous_const).pow (j + 1)).continuousOn fun z hz ↦
        pow_ne_zero (j + 1) (sub_ne_zero.2 ?_)) (hf.continuousOn.mono ?_)
    · rintro rfl
      exact (mem_sphere.1 hz).not_lt (mem_ball.1 hμ') |>.elim
    · rw [closure_ball c hR.ne']
      exact sphere_subset_closedBall
  ext i k
  -- The matrix is nonempty, so it has an eigenvalue in the disc and the radius is positive.
  have : Nonempty n := ⟨i⟩
  obtain ⟨μ₀, hμ₀⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ A
  have hR : 0 ≤ R := (pos_of_mem_ball (hA hμ₀)).le
  rw [matrixFunction_def, primaryFunction_eq_sum_smul A _ hs, Matrix.smul_apply, of_apply]
  -- On the circle, the integrand is a combination of Cauchy kernels at the eigenvalues.
  have hint : (∮ z in C(c, R), f z * (z • (1 : Matrix n n ℂ) - A)⁻¹ i k) =
      ∮ z in C(c, R), ∑ μ ∈ s, ∑ j ∈ Finset.range (jordanIndex A μ),
        ((j.factorial : ℂ) * primaryFunction A (Pi.single μ (Pi.single j 1)) i k) •
          ((1 / (z - μ) ^ (j + 1)) • f z) := by
    refine circleIntegral.integral_congr hR fun z hz ↦ ?_
    rw [inv_smul_one_sub_eq_primaryFunction A fun h ↦ (mem_ball.1 (hA h)).ne (mem_sphere.1 hz),
      primaryFunction_eq_sum_smul A _ hs]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hint, circleIntegral.integral_fun_sum fun μ hμ ↦
      CircleIntegrable.fun_sum _ fun j _ ↦ (hg μ hμ j).1.const_fun_smul,
    Finset.smul_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [circleIntegral.integral_fun_sum fun j _ ↦ (hg μ hμ j).1.const_fun_smul, Finset.smul_sum,
    Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [circleIntegral.integral_smul, (hg μ hμ j).2, Matrix.smul_apply]
  simp only [smul_eq_mul]
  field_simp

end TauCeti
