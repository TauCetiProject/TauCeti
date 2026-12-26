/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import TauCeti.Analysis.Calculus.FDeriv.EuclideanMatrix
public import TauCeti.Analysis.Matrix.DesignCol

import TauCeti.Analysis.Calculus.ContDiff.FDeriv.Apply
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.DeterminantBound.Hadamard

/-!
# Cofactor rows of the Jacobian matrix and the Piola identity

For `u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`, this file defines the `i`-th
cofactor row `TauCeti.fderivCofactorRow u i x` of `TauCeti.derivMatrix u x` (column `i` of
`Matrix.adjugate`). Laplace expansion along row `i` holds for every `u` and `x`, with no
hypotheses. Two results need regularity: the cofactor rows are `C^k` on an open set on which `u` is
`C^m` with `k + 1 ≤ m`, and the pointwise Piola identity at `x` asks for `u` differentiable in a
neighborhood of `x` and `fderiv ℝ u` differentiable at `x`.

The Piola identity says each cofactor row is divergence free, so the Jacobian determinant is in
divergence form, `det Du = div (uᵢ · cofᵢ Du)`. This is what makes integration by parts and
estimates for Jacobians possible.

By Hadamard's inequality the norm of the cofactor row is at most the product of the norms of the
gradients of the other components of `u`, and hence at most `‖fderiv ℝ u x‖ ^ (n - 1)`. Both bounds
hold for every `u` and `x`, with no hypotheses. Coifman, Lions, Meyer and Semmes use them
to show that `det ∇u` is in the Hardy space. The cofactor rows of every `u` are Borel
measurable, so
the second bound also gives a bound of their `L^p` seminorms.

## Main declarations

* `TauCeti.fderivCofactorRow`: the `i`-th cofactor row of `derivMatrix u x`.
* `ContDiffOn.fderivCofactorRow_of_isOpen`: if `u` is `C^m` on an open set and `k + 1 ≤ m`, then
  each cofactor row is `C^k` on that set.
* `TauCeti.det_fderiv_eq_inner_fderivCofactorRow_gradient`: Laplace expansion along row `i`.
* `TauCeti.norm_fderivCofactorRow_le_prod_norm_gradient`: the norm of row `i` is at
  most the product of the norms of the gradients of the components `u k`, `k ≠ i`, for every `u`
  and `x`.
* `TauCeti.norm_fderivCofactorRow_le_norm_fderiv_pow`: it is at most
  `‖fderiv ℝ u x‖ ^ (n - 1)`, for every `u` and `x`.
* `TauCeti.measurable_fderivCofactorRow`: the cofactor rows of every map are Borel measurable.
* `TauCeti.eLpNorm_fderivCofactorRow_le`:
  `‖fderivCofactorRow u i‖_{q/(n-1)} ≤ ‖fderiv ℝ u‖_q ^ (n - 1)`, for every map `u`,
  every measure and every exponent `q`.
* `TauCeti.sum_fderiv_fderivCofactorRow_eq_zero`: the pointwise Piola identity for any row `i`.

## References

* R. Coifman, P.-L. Lions, Y. Meyer and S. Semmes, *Compensated compactness and Hardy spaces*,
  J. Math. Pures Appl. (9) **72** (1993), 247–286.
-/

public section

open MeasureTheory

namespace TauCeti

open scoped ENNReal Gradient Matrix RealInnerProductSpace Topology

section CofactorRow

variable {n : ℕ}

/-- The `i`-th cofactor row of the Jacobian matrix of `u : ℝⁿ → ℝⁿ`:
its `j`-th entry is `(Matrix.of (derivMatrix u x)).adjugate j i`. -/
noncomputable def fderivCofactorRow
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (Matrix.of (derivMatrix u x)).adjugate.designCol i

/-- Componentwise unfolding lemma for `TauCeti.fderivCofactorRow`. -/
@[simp]
theorem fderivCofactorRow_apply
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    fderivCofactorRow u i x j = (Matrix.of (derivMatrix u x)).adjugate j i :=
  Matrix.designCol_apply _ i j

/-- If `u : ℝⁿ → ℝⁿ` is `C^m` on an open set and `k + 1 ≤ m`, then each cofactor row
`fderivCofactorRow u i` is `C^k` on that set. -/
theorem _root_.ContDiffOn.fderivCofactorRow_of_isOpen {k m : WithTop ℕ∞}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hu : ContDiffOn ℝ m u s) (hs : IsOpen s) (hkm : k + 1 ≤ m) (i : Fin n) :
    ContDiffOn ℝ k (fderivCofactorRow u i) s := by
  refine contDiffOn_euclidean.2 fun j => ?_
  simp only [fderivCofactorRow_apply]
  refine ContDiffOn.matrix_adjugate (fun p q => ?_) j i
  simp only [Matrix.of_apply, derivMatrix_apply]
  exact contDiffOn_euclidean.1 (hu.fderiv_apply_of_isOpen hs hkm _) p

/-- **Laplace expansion of the Jacobian determinant along row `i`.** For any map `u` and row `i`,
`(fderiv ℝ u x).det = ⟪fderivCofactorRow u i x, ∇ (fun y => u y i) x⟫`. -/
theorem det_fderiv_eq_inner_fderivCofactorRow_gradient
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ u x).det = ⟪fderivCofactorRow u i x, ∇ (fun y => u y i) x⟫ := by
  by_cases hu : DifferentiableAt ℝ u x
  · rw [← det_derivMatrix, Matrix.det_eq_sum_mul_adjugate_row _ i,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, fderivCofactorRow_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hu.toLp_derivMatrix_apply_eq_gradient]
  · have hdm0 : Matrix.of (derivMatrix u x) = 0 := by
      rw [derivMatrix_zero_of_not_differentiableAt hu, Matrix.of_zero]
    have : Nonempty (Fin n) := ⟨i⟩
    rw [← det_derivMatrix, hdm0, Matrix.det_zero]
    rcases subsingleton_or_nontrivial (Fin n) with _ | _
    · have hnd : ¬ DifferentiableAt ℝ (fun y => u y i) x := fun hdiff =>
        hu <| differentiableAt_euclidean.mpr fun k => Subsingleton.elim k i ▸ hdiff
      rw [gradient_eq_zero_of_not_differentiableAt hnd, inner_zero_right]
    · have hrow0 : fderivCofactorRow u i x = 0 := by
        ext j; simp [fderivCofactorRow_apply, hdm0, Matrix.adjugate_zero]
      rw [hrow0, inner_zero_left]

/-- **Pointwise bound of the cofactor rows.** For every map `u : ℝⁿ → ℝⁿ` and every point `x`, the
norm of the `i`-th cofactor row is at most the product of the norms of the gradients at `x` of the
components of `u` other than the `i`-th. -/
theorem norm_fderivCofactorRow_le_prod_norm_gradient
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderivCofactorRow u i x‖ ≤ ∏ k ∈ Finset.univ.erase i, ‖∇ (fun y => u y k) x‖ := by
  rw [fderivCofactorRow, Matrix.designCol_def]
  refine (Matrix.norm_toLp_col_adjugate_le_prod_norm_toLp _ i).trans
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => ?_)
  have hrow : Matrix.of (derivMatrix u x) k = derivMatrix u x k := by ext j; rw [Matrix.of_apply]
  rw [hrow]
  by_cases hu : DifferentiableAt ℝ u x
  · rw [hu.toLp_derivMatrix_apply_eq_gradient]
  · rw [derivMatrix_zero_of_not_differentiableAt hu]
    simp

/-- For every map `u : ℝⁿ → ℝⁿ` and every point `x`, the norm of each cofactor row is at most the
`(n - 1)`-st power of the operator norm of `fderiv ℝ u x`. -/
theorem norm_fderivCofactorRow_le_norm_fderiv_pow
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderivCofactorRow u i x‖ ≤ ‖fderiv ℝ u x‖ ^ (n - 1) := by
  -- The cofactor row depends only on `fderiv ℝ u x`, so `u` may be replaced by this linear map.
  calc ‖fderivCofactorRow u i x‖
      = ‖fderivCofactorRow (fderiv ℝ u x) i x‖ := by
        simp only [fderivCofactorRow, of_derivMatrix_eq_toMatrix, ContinuousLinearMap.fderiv]
    _ ≤ ∏ k ∈ Finset.univ.erase i, ‖∇ (fun y => fderiv ℝ u x y k) x‖ :=
        norm_fderivCofactorRow_le_prod_norm_gradient _ i x
    _ ≤ ∏ _k ∈ Finset.univ.erase i, ‖fderiv ℝ u x‖ :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => by
          simpa using norm_gradient_piLp_apply_le_norm_fderiv (fderiv ℝ u x).differentiableAt k
    _ = ‖fderiv ℝ u x‖ ^ (n - 1) := by simp

/-- The cofactor rows of every map `u : ℝⁿ → ℝⁿ` are Borel measurable, with no regularity
of `u`. -/
@[fun_prop]
theorem measurable_fderivCofactorRow (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (i : Fin n) : Measurable (fderivCofactorRow u i) := by
  -- The cofactor row is a continuous function of the derivative, which is measurable.
  have hcont : Continuous fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
      WithLp.toLp 2 fun j =>
        (Matrix.of fun k l => L (EuclideanSpace.single l 1) k).adjugate j i := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    exact (Continuous.matrix_adjugate (by fun_prop)).matrix_elem j i
  convert hcont.measurable.comp (measurable_fderiv ℝ u) using 1
  ext x j
  have hmat : Matrix.of (derivMatrix u x) =
      Matrix.of fun k l => fderiv ℝ u x (EuclideanSpace.single l 1) k := by
    ext k l
    simp
  simp only [fderivCofactorRow_apply, hmat, Function.comp_apply, PiLp.toLp_apply]

/-- **Integrability of the cofactor rows.** For every map `u : ℝⁿ → ℝⁿ`, every measure and
every exponent `q`, `‖fderivCofactorRow u i‖_{q/(n-1)} ≤ ‖fderiv ℝ u‖_q ^ (n - 1)`. For
`q = n ≥ 2` the
exponent on the left is `n / (n - 1)`, the one conjugate to `n`; in dimension `n = 1` it is `∞`
unless `q = 0`. -/
theorem eLpNorm_fderivCofactorRow_le (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (q : ℝ≥0∞) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    eLpNorm (fderivCofactorRow u i) (q / (n - 1 : ℕ)) μ ≤
      eLpNorm (fderiv ℝ u) q μ ^ (n - 1) := by
  have hσ : AEStronglyMeasurable (fderivCofactorRow u i) μ :=
    (measurable_fderivCofactorRow u i).aestronglyMeasurable
  have hle := norm_fderivCofactorRow_le_norm_fderiv_pow u i
  rcases Nat.eq_zero_or_pos (n - 1) with h | h
  · rcases eq_or_ne q 0 with rfl | hq
    · simp [eLpNorm_exponent_zero hσ]
    · rw [h, Nat.cast_zero, ENNReal.div_zero hq, eLpNorm_exponent_top hσ, pow_zero]
      simpa using eLpNormEssSup_le_of_ae_bound (μ := μ) (C := 1)
        (.of_forall fun x => by simpa [h] using hle x)
  · calc eLpNorm (fderivCofactorRow u i) (q / (n - 1 : ℕ)) μ
        ≤ eLpNorm (fun x => ‖fderiv ℝ u x‖ ^ ((n - 1 : ℕ) : ℝ))
            (q / (n - 1 : ℕ)) μ :=
          eLpNorm_mono_real hσ fun x => by simpa only [Real.rpow_natCast] using hle x
      _ = eLpNorm (fderiv ℝ u) q μ ^ (n - 1) := by
          rw [eLpNorm_norm_rpow _ (measurable_fderiv ℝ u).aestronglyMeasurable
              (by exact_mod_cast h), ENNReal.ofReal_natCast,
            ENNReal.div_mul_cancel (by exact_mod_cast h.ne') (ENNReal.natCast_ne_top _),
            ENNReal.rpow_natCast]

/-- **The classical Piola identity.** At any point `x` where `u : ℝⁿ → ℝⁿ` is differentiable in a
neighborhood and `fderiv ℝ u` is differentiable at `x`, every cofactor row `fderivCofactorRow u i`
is pointwise divergence-free: `∑ j, ∂_j (fderivCofactorRow u i · j)(x) = 0`. -/
theorem sum_fderiv_fderivCofactorRow_eq_zero
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y)
    (hdu : DifferentiableAt ℝ (fderiv ℝ u) x) (i : Fin n) :
    ∑ j : Fin n,
        fderiv ℝ (fun y => fderivCofactorRow u i y j) x (EuclideanSpace.single j 1) = 0 := by
  have hdiff : ∀ k l : Fin n,
      DifferentiableAt ℝ (fun y => (Matrix.of (derivMatrix u y))ᵀ k l) x := fun k l => by
    simpa only [Matrix.transpose_apply, Matrix.of_apply, derivMatrix_apply] using
      differentiableAt_euclidean.mp
        (hdu.clm_apply (differentiableAt_const (EuclideanSpace.single k (1 : ℝ)))) l
  have hcomm : ∀ j k l : Fin n,
      fderiv ℝ (fun y => (Matrix.of (derivMatrix u y))ᵀ k l) x (EuclideanSpace.single j 1) =
        fderiv ℝ (fun y => (Matrix.of (derivMatrix u y))ᵀ j l) x (EuclideanSpace.single k 1) :=
    fun j k l => by
      simpa [Matrix.transpose_apply, Matrix.of_apply] using fderiv_derivMatrix_symm hu hdu l k j
  have hpiola := Matrix.sum_fderiv_adjugate_eq_zero_of_comm
    (A := fun y => (Matrix.of (derivMatrix u y))ᵀ)
    (e := fun j : Fin n => EuclideanSpace.single j (1 : ℝ)) x hdiff hcomm i
  have heq_fn : ∀ j : Fin n, (fun y => fderivCofactorRow u i y j) =
      fun y => (Matrix.of (derivMatrix u y))ᵀ.adjugate i j := fun j => funext fun y => by
    rw [fderivCofactorRow_apply, ← Matrix.adjugate_transpose, Matrix.transpose_apply]
  simpa only [heq_fn] using hpiola

end CofactorRow

end TauCeti
