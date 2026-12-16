/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.MatrixFunction.CircleIntegral
public import TauCeti.Analysis.Normed.Ring.StableSequence
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Normal
import TauCeti.MeasureTheory.Integral.Circle.Integral

/-!
# Approximation bounds for matrix functions

If a scalar function `f` is replaced by an approximation `g`, such as a polynomial or a rational
function, how far is `g(A)` from `f(A)`? This file bounds `‖f(A) - g(A)‖` in the spectral norm of
matrices by `f - g` in three ways.

* On a circle around the spectrum of `A`, by the integral of `|f - g|` times the norm of the
  resolvent `(z I - A)⁻¹`. This needs `f` and `g` holomorphic inside the circle.
* For a diagonalizable matrix `A = Z diag(d) Z⁻¹`, by the condition number `‖Z‖ ‖Z⁻¹‖` times the
  largest `|f - g|` at the diagonal entries `d i`.
* For a normal matrix `‖f(A) - g(A)‖` is equal to the largest `|f - g|` on the spectrum.

The last two are statements on primary matrix functions (`TauCeti.primaryFunction`), where `f` and
`g` are given by jets on the spectrum; only their values enter. Suprema over an empty index type or
an empty spectrum are `0`, which is right for matrices without entries.

## Main results

* `TauCeti.matrixFunction_eq_smul_circleIntegral`: the Cauchy integral formula for `f(A)` as an
  integral of matrices.
* `TauCeti.norm_matrixFunction_sub_le`: the resolvent bound on a circle.
* `TauCeti.norm_primaryFunction_sub_le_of_diagonal`: the bound for diagonalizable matrices.
* `TauCeti.norm_primaryFunction_sub_eq_of_isStarNormal`,
  `TauCeti.norm_primaryFunction_sub_le_of_isStarNormal`: the case of normal matrices.

## References

* W. Hackbusch, *Hierarchical Matrices: Algorithms and Analysis*, Springer, 2015, Theorem 14.10,
  p. 359, and Theorem 14.13, p. 361.
-/

public section

open Matrix Complex Metric
open scoped Real Matrix.Norms.L2Operator

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The resolvent bound on a circle -/

/-- The integrand `f(z) (z I - A)⁻¹` of the Cauchy integral for `f(A)` is integrable, as a function
with values in matrices, on a circle around the spectrum of `A`. -/
private theorem circleIntegrable_smul_inv_smul_one_sub (A : Matrix n n ℂ) {f : ℂ → ℂ} {c : ℂ}
    {R : ℝ} (hf : DiffContOnCl ℂ f (ball c R)) (hA : spectrum ℂ A ⊆ ball c R) :
    CircleIntegrable (fun z ↦ f z • (z • (1 : Matrix n n ℂ) - A)⁻¹) c R := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact (circleIntegrable_const (0 : Matrix n n ℂ) c R).congr fun _ _ ↦ Subsingleton.elim _ _
  obtain ⟨μ, hμ⟩ := spectrum.nonempty A
  have hR := pos_of_mem_ball (hA hμ)
  have hres : ContinuousOn (fun z : ℂ ↦ (z • (1 : Matrix n n ℂ) - A)⁻¹) (sphere c R) := by
    have hfun : (fun z : ℂ ↦ (z • (1 : Matrix n n ℂ) - A)⁻¹) = resolvent A := funext fun z ↦ by
      rw [resolvent, nonsing_inv_eq_ringInverse, Algebra.algebraMap_eq_smul_one]
    rw [hfun]
    intro z hz
    have hz' : z ∈ resolventSet ℂ A := spectrum.notMem_iff.1 fun h ↦
      (mem_ball.1 (hA h)).ne (mem_sphere.1 hz)
    exact (spectrum.hasDerivAt_resolvent_const_left hz').continuousAt.continuousWithinAt
  have hcont : ContinuousOn f (sphere c R) := hf.continuousOn.mono <| by
    rw [closure_ball c hR.ne']
    exact sphere_subset_closedBall
  exact (hcont.smul hres).circleIntegrable hR.le

/-- **The Cauchy integral formula for matrix functions**, as an integral of matrices. Let `f` be
holomorphic on a disc and continuous on its closure, and let the spectrum of `A` lie in the disc.
Then `f(A) = (2πi)⁻¹ ∮ f(z) (z I - A)⁻¹ dz` over the boundary circle. -/
theorem matrixFunction_eq_smul_circleIntegral (A : Matrix n n ℂ) {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : DiffContOnCl ℂ f (ball c R)) (hA : spectrum ℂ A ⊆ ball c R) :
    matrixFunction f A =
      (2 * π * I)⁻¹ • ∮ z in C(c, R), f z • (z • (1 : Matrix n n ℂ) - A)⁻¹ := by
  rw [matrixFunction_eq_circleIntegral A hf hA]
  congr 1
  ext i j
  simpa using (LinearMap.toContinuousLinearMap
    (entryLinearMap ℂ ℂ i j : Matrix n n ℂ →ₗ[ℂ] ℂ)).circleIntegral_comp_comm
      (circleIntegrable_smul_inv_smul_one_sub A hf hA)

/-- **The resolvent bound on a circle.** Let `f` and `g` be holomorphic on a disc and continuous on
its closure, and let the spectrum of `A` lie in the disc. Then `‖f(A) - g(A)‖` is at most `(2π)⁻¹`
times the integral of `|f - g| ‖(z I - A)⁻¹‖` over the boundary circle with respect to arc length,
in the spectral norm. -/
theorem norm_matrixFunction_sub_le (A : Matrix n n ℂ) {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : DiffContOnCl ℂ f (ball c R)) (hg : DiffContOnCl ℂ g (ball c R))
    (hA : spectrum ℂ A ⊆ ball c R) :
    ‖matrixFunction f A - matrixFunction g A‖ ≤ (2 * π)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * π), ‖f (circleMap c R θ) - g (circleMap c R θ)‖ *
        ‖(circleMap c R θ • (1 : Matrix n n ℂ) - A)⁻¹‖ * |R| := by
  have hnorm : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by simp [abs_of_pos Real.pi_pos]
  rw [matrixFunction_eq_smul_circleIntegral A hf hA, matrixFunction_eq_smul_circleIntegral A hg hA,
    ← smul_sub, ← circleIntegral.integral_sub (circleIntegrable_smul_inv_smul_one_sub A hf hA)
      (circleIntegrable_smul_inv_smul_one_sub A hg hA), norm_smul, hnorm]
  gcongr
  rw [circleIntegral]
  refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans_eq
    (intervalIntegral.integral_congr fun θ _ ↦ ?_)
  simp only [← sub_smul, norm_smul, deriv_circleMap, norm_mul, norm_circleMap_zero, norm_I, mul_one]
  ring

/-! ### Diagonalizable and normal matrices -/

/-- The difference of two primary functions of `A = Z diag(d) Z⁻¹` is `Z D Z⁻¹`, where `D` is the
diagonal matrix of the differences of the two functions at the `d i`. -/
private theorem primaryFunction_sub_eq_conj_diagonal {K : Type*} [Field K] {A Z : Matrix n n K}
    {d : n → K} (hZ : IsUnit Z) (hA : A = Z * diagonal d * Z⁻¹) (jet jet' : K → ℕ → K) :
    primaryFunction A jet - primaryFunction A jet' =
      Z * diagonal (fun i ↦ jet (d i) 0 - jet' (d i) 0) * Z⁻¹ := by
  rw [hA, primaryFunction_conj _ _ hZ, primaryFunction_conj _ _ hZ, primaryFunction_diagonal,
    primaryFunction_diagonal, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]

/-- **The bound for diagonalizable matrices.** If `A = Z diag(d) Z⁻¹`, then `‖f(A) - g(A)‖` is at
most the condition number of `Z` times the largest `|f(d i) - g(d i)|`, in the spectral norm. Here
`f` and `g` are given by the jets `jet` and `jet'`, of which only the values enter. -/
theorem norm_primaryFunction_sub_le_of_diagonal {𝕜 : Type*} [RCLike 𝕜] {A Z : Matrix n n 𝕜}
    {d : n → 𝕜} (hZ : IsUnit Z) (hA : A = Z * diagonal d * Z⁻¹) (jet jet' : 𝕜 → ℕ → 𝕜) :
    ‖primaryFunction A jet - primaryFunction A jet'‖ ≤
      conditionNumber Z * ⨆ i, ‖jet (d i) 0 - jet' (d i) 0‖ := by
  rw [primaryFunction_sub_eq_conj_diagonal hZ hA, conditionNumber_def,
    ← nonsing_inv_eq_ringInverse, mul_right_comm]
  refine (norm_mul_le _ _).trans ?_
  gcongr
  refine (norm_mul_le _ _).trans ?_
  gcongr
  exact l2_opNorm_diagonal_le (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
    (le_ciSup (Set.finite_range _).bddAbove)

/-- **Normal matrices.** For a normal matrix `A`, `‖f(A) - g(A)‖` in the spectral norm is the
largest `|f(μ) - g(μ)|` over the eigenvalues `μ` of `A`. Here `f` and `g` are given by the jets
`jet` and `jet'`, of which only the values enter. -/
theorem norm_primaryFunction_sub_eq_of_isStarNormal {A : Matrix n n ℂ} (hA : IsStarNormal A)
    (jet jet' : ℂ → ℕ → ℂ) :
    ‖primaryFunction A jet - primaryFunction A jet'‖ =
      ⨆ μ : spectrum ℂ A, ‖jet μ 0 - jet' μ 0‖ := by
  obtain ⟨U, hU, d, hd⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_diagonal A
  have hUinv : U⁻¹ = star U := inv_eq_left_inv (mem_unitaryGroup_iff'.1 hU)
  have hUunit : IsUnit U := (Unitary.toUnits ⟨U, hU⟩).isUnit
  have hdet := (isUnit_iff_isUnit_det U).1 hUunit
  have hAd : A = U * diagonal d * U⁻¹ := by
    rw [← hd, ← hUinv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet,
      Matrix.one_mul, mul_nonsing_inv_cancel_right _ _ hdet]
  have hspec : spectrum ℂ A = Set.range d := by
    rw [← spectrum_diagonal d, ← hd]
    exact (Unitary.spectrum_star_left_conjugate (U := ⟨U, hU⟩)).symm
  rw [primaryFunction_sub_eq_conj_diagonal hUunit hAd, hUinv,
    CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hU), CStarRing.norm_mem_unitary_mul _ hU]
  have hfin : Finite (spectrum ℂ A) := A.finite_spectrum.to_subtype
  refine le_antisymm (l2_opNorm_diagonal_le (Real.iSup_nonneg fun _ ↦ norm_nonneg _) fun i ↦ ?_)
    (Real.iSup_le (fun μ ↦ ?_) (norm_nonneg _))
  · exact le_ciSup (f := fun μ : spectrum ℂ A ↦ ‖jet μ 0 - jet' μ 0‖)
      (Set.finite_range _).bddAbove ⟨d i, hspec ▸ Set.mem_range_self i⟩
  · obtain ⟨i, hi⟩ : (μ : ℂ) ∈ Set.range d := hspec ▸ μ.property
    rw [← hi, l2_opNorm_diagonal]
    exact norm_le_pi_norm (fun i ↦ jet (d i) 0 - jet' (d i) 0) i

/-- For a normal matrix `A`, `‖f(A) - g(A)‖` is at most the largest `|f(μ) - g(μ)|` over the
eigenvalues `μ` of `A`: the bound for diagonalizable matrices without the condition number. -/
theorem norm_primaryFunction_sub_le_of_isStarNormal {A : Matrix n n ℂ} (hA : IsStarNormal A)
    (jet jet' : ℂ → ℕ → ℂ) :
    ‖primaryFunction A jet - primaryFunction A jet'‖ ≤
      ⨆ μ : spectrum ℂ A, ‖jet μ 0 - jet' μ 0‖ :=
  (norm_primaryFunction_sub_eq_of_isStarNormal hA jet jet').le

end TauCeti
