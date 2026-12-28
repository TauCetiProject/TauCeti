/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Normed.Ring.StableSequence
public import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Normed.Group.RelativeApproximation
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic

/-!
# The spectral condition number of a matrix

For the scoped `ℓ²` operator norm (`Matrix.Norms.L2Operator`), the condition number
`κ(A) = ‖A‖ ‖A⁻¹‖` (`TauCeti.conditionNumber`) of a square matrix of order `N` is the ratio
`σ₀ / σ_(N-1)` of its largest and smallest singular values, the singular values of
`Matrix.toEuclideanLin A` being indexed from zero in decreasing order
(`Matrix.conditionNumber_eq_singularValues_div`). This is how the sensitivity of a linear system
`A x = b` to perturbations is read off the singular value decomposition.

The identity needs no invertibility hypothesis. At a singular matrix both sides are `0`: the
condition number of a non-unit is `0`, and so is the least singular value. For the empty matrix
both sides are `0` as well.

For a rectangular matrix, `Matrix.condTwo` divides the operator norm by the minimal
stretch. This ratio is zero for dependent columns or an empty column type and at least one
otherwise. It measures how a relative perturbation of the matrix affects its action on
each vector.

## Main results

* `Matrix.l2_opNorm_inv_eq_inv_minimalStretch`: the `ℓ²` operator norm of the inverse is the
  reciprocal of the least singular value, `‖A⁻¹‖ = ℓ(A)⁻¹`, for every square matrix.
* `Matrix.conditionNumber_eq_singularValues_div`: `κ(A) = σ₀ / σ_(N-1)`.
* `Matrix.condTwo_eq_conditionNumber`: the rectangular and square definitions agree.
* `Matrix.norm_toEuclideanLin_le_condTwo_mul`: relative error in the image of a vector.
* `Matrix.le_norm_toEuclideanLin_add_of_norm_le`: lower bound on the perturbed norm.
* `Matrix.rank_add_eq_card_of_condTwo_mul_lt_one`: preservation of full column rank.
* `Matrix.l2_opNorm_inv_le_inv_of_forall_mul_norm_le`: a matrix with `c ‖v‖ ≤ ‖A v‖` for all
  `v`, `c > 0`, has `‖A⁻¹‖ ≤ c⁻¹`.

* `Matrix.l2_opNorm_aeval_le_conditionNumber_mul`: `‖p(A)‖ ≤ κ(V) M` if `A = V diag(d) V⁻¹` and
  `|p(d i)| ≤ M` for every `i`.

## References

* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Lecture 12, (12.16).
-/

public section

namespace Matrix

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator

/-- The Euclidean operator norm of the matrix inverse is the reciprocal of the minimal
stretch, the least singular value. This also holds for singular matrices, whose nonsingular
inverse is defined to be zero and whose minimal stretch is zero, and for empty matrices, where
both sides are zero. -/
theorem l2_opNorm_inv_eq_inv_minimalStretch (A : Matrix n n 𝕜) :
    ‖A⁻¹‖ = A.toEuclideanLin.minimalStretch⁻¹ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [norm_of_subsingleton A⁻¹, A.toEuclideanLin.minimalStretch_of_subsingleton, _root_.inv_zero]
  by_cases hdet : IsUnit A.det
  · let e : EuclideanSpace 𝕜 n ≃ₗ[𝕜] EuclideanSpace 𝕜 n :=
      LinearEquiv.ofLinearMap A.toEuclideanLin (A⁻¹).toEuclideanLin
        (by rw [← toLpLin_mul_same 2, A.mul_nonsing_inv hdet, toLpLin_one])
        (by rw [← toLpLin_mul_same 2, A.nonsing_inv_mul hdet, toLpLin_one])
    have he : (e : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) = A.toEuclideanLin := by
      simp only [e, LinearEquiv.toLinearMap_ofLinearMap]
    have hinv : LinearMap.toContinuousLinearMap (e.symm : EuclideanSpace 𝕜 n →ₗ[𝕜] _) =
        toEuclideanCLM (n := n) (𝕜 := 𝕜) A⁻¹ := by
      apply ContinuousLinearMap.coe_injective
      rw [LinearMap.coe_toContinuousLinearMap, coe_toEuclideanCLM_eq_toEuclideanLin]
      simp only [e, LinearEquiv.symm_ofLinearMap, LinearEquiv.toLinearMap_ofLinearMap]
    have h := LinearMap.minimalStretch_mul_norm_symm e
    rw [he, hinv, l2_opNorm_toEuclideanCLM] at h
    exact eq_inv_of_mul_eq_one_right h
  · have hinj : ¬Function.Injective A.toEuclideanLin := by
      rw [injective_toEuclideanLin_iff, mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det]
      exact hdet
    rw [A.nonsing_inv_apply_not_isUnit hdet, norm_zero,
      A.toEuclideanLin.minimalStretch_eq_zero_of_not_injective hinj, _root_.inv_zero]

/-- The spectral condition number `‖A‖ ‖A⁻¹‖` of a square matrix of order `N` is the ratio
`σ₀ / σ_(N-1)` of its largest and smallest singular values. For a singular matrix both sides are
`0`. -/
theorem conditionNumber_eq_singularValues_div (A : Matrix n n 𝕜) :
    TauCeti.conditionNumber A =
      A.toEuclideanLin.singularValues 0 /
        A.toEuclideanLin.singularValues (Fintype.card n - 1) := by
  rw [TauCeti.conditionNumber_def, ← nonsing_inv_eq_ringInverse, l2_opNorm_eq_singularValues_zero,
    l2_opNorm_inv_eq_inv_minimalStretch, LinearMap.minimalStretch_def, finrank_euclideanSpace,
    div_eq_mul_inv]

section Rectangular

variable {m : Type*} [Fintype m]

/-- Spectral condition number of a rectangular matrix: the largest singular value divided
by the smallest of the singular values indexed by the columns. The quotient is zero when
the columns are dependent. -/
noncomputable def condTwo (A : Matrix m n 𝕜) : ℝ :=
  A.toEuclideanLin.singularValues 0 / A.toEuclideanLin.singularValues (Fintype.card n - 1)

/-- The spectral condition number as a ratio of singular values. -/
theorem condTwo_def (A : Matrix m n 𝕜) :
    A.condTwo = A.toEuclideanLin.singularValues 0 /
      A.toEuclideanLin.singularValues (Fintype.card n - 1) := (rfl)

/-- The spectral condition number is the ratio of the greatest to the least stretch. -/
theorem condTwo_eq_norm_div_minimalStretch (A : Matrix m n 𝕜) :
    A.condTwo = ‖A‖ / A.toEuclideanLin.minimalStretch := by
  rw [condTwo_def, l2_opNorm_eq_singularValues_zero, LinearMap.minimalStretch_def,
    finrank_euclideanSpace]

/-- On square matrices the singular-value ratio gives the usual spectral condition number. -/
theorem condTwo_eq_conditionNumber (A : Matrix n n 𝕜) :
    A.condTwo = TauCeti.conditionNumber A := by
  rw [condTwo_def, conditionNumber_eq_singularValues_div]

/-- The zero matrix has spectral condition number zero. -/
@[simp]
theorem condTwo_zero : (0 : Matrix m n 𝕜).condTwo = 0 := by
  rw [condTwo_eq_norm_div_minimalStretch, norm_zero, zero_div]

/-- A matrix with no columns has spectral condition number zero. -/
@[simp]
theorem condTwo_of_isEmpty [IsEmpty n] (A : Matrix m n 𝕜) : A.condTwo = 0 := by
  rw [condTwo_eq_norm_div_minimalStretch, norm_of_subsingleton A, zero_div]

/-- The identity matrix of positive order has spectral condition number one. -/
@[simp]
theorem condTwo_one [Nonempty n] : (1 : Matrix n n 𝕜).condTwo = 1 := by
  rw [condTwo_eq_conditionNumber, TauCeti.conditionNumber_one]

/-- The spectral condition number is nonnegative, including for deficient rank. -/
theorem condTwo_nonneg (A : Matrix m n 𝕜) : 0 ≤ A.condTwo := by
  rw [condTwo_eq_norm_div_minimalStretch]
  exact div_nonneg (norm_nonneg _) A.toEuclideanLin.minimalStretch_nonneg

/-- The singular-value ratio vanishes when the columns are linearly dependent. -/
@[simp]
theorem condTwo_eq_zero_of_rank_lt {A : Matrix m n 𝕜} (h : A.rank < Fintype.card n) :
    A.condTwo = 0 := by
  have hn : ¬ Function.Injective A.toEuclideanLin := by
    rw [injective_toEuclideanLin_iff, ← rank_eq_card_iff_mulVec_injective]
    exact h.ne
  rw [condTwo_eq_norm_div_minimalStretch,
    A.toEuclideanLin.minimalStretch_eq_zero_of_not_injective hn, div_zero]

/-- A matrix with a nonempty linearly independent family of columns has spectral
condition number at least one. -/
theorem one_le_condTwo [Nonempty n] {A : Matrix m n 𝕜} (hA : A.rank = Fintype.card n) :
    1 ≤ A.condTwo := by
  rw [rank_eq_card_iff_mulVec_injective, ← injective_toEuclideanLin_iff] at hA
  rw [condTwo_eq_norm_div_minimalStretch,
    one_le_div (A.toEuclideanLin.minimalStretch_pos_iff.mpr hA)]
  simpa only [norm_toContinuousLinearMap_toEuclideanLin] using
    A.toEuclideanLin.minimalStretch_le_norm

/-- For a full-column-rank matrix `A`, a relative perturbation of size `ε` changes the image
of each vector by at most `A.condTwo * ε` times its original norm. -/
theorem norm_toEuclideanLin_le_condTwo_mul {A D : Matrix m n 𝕜} {ε : ℝ}
    (hA : A.rank = Fintype.card n) (hD : ‖D‖ ≤ ε * ‖A‖)
    (z : EuclideanSpace 𝕜 n) :
    ‖D.toEuclideanLin z‖ ≤ A.condTwo * ε * ‖A.toEuclideanLin z‖ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp only [show z = 0 from Subsingleton.elim _ _, map_zero, norm_zero, mul_zero, le_refl]
  rw [rank_eq_card_iff_mulVec_injective, ← injective_toEuclideanLin_iff] at hA
  have hμ := A.toEuclideanLin.minimalStretch_pos_iff.mpr hA
  calc
    _ ≤ ‖D‖ * ‖z‖ := by
      simpa only [Matrix.toLpLin_apply, WithLp.toLp_ofLp] using D.l2_opNorm_mulVec z.ofLp
    _ = ‖D‖ / A.toEuclideanLin.minimalStretch *
        (A.toEuclideanLin.minimalStretch * ‖z‖) := by field_simp
    _ ≤ (ε * ‖A‖) / A.toEuclideanLin.minimalStretch * ‖A.toEuclideanLin z‖ := by
      apply mul_le_mul (div_le_div_of_nonneg_right hD hμ.le)
        (A.toEuclideanLin.minimalStretch_mul_norm_le_norm_apply z) (by positivity)
      exact div_nonneg ((norm_nonneg _).trans hD) hμ.le
    _ = _ := by rw [condTwo_eq_norm_div_minimalStretch]; ring

/-- A relative perturbation of size `ε` reduces the lower stretch bound by at most a
factor of `A.condTwo * ε`. The estimate is useful when that factor is below one. -/
theorem le_norm_toEuclideanLin_add_of_norm_le {A D : Matrix m n 𝕜} {ε : ℝ}
    (hD : ‖D‖ ≤ ε * ‖A‖) (z : EuclideanSpace 𝕜 n) :
    (1 - A.condTwo * ε) * A.toEuclideanLin.minimalStretch * ‖z‖ ≤
      ‖(A + D).toEuclideanLin z‖ := by
  rcases le_or_gt ((1 - A.condTwo * ε) * A.toEuclideanLin.minimalStretch) 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg z)).trans (norm_nonneg _)
  have hδ := pos_of_mul_pos_left h A.toEuclideanLin.minimalStretch_nonneg
  have hμ := pos_of_mul_pos_right h hδ.le
  have hA : A.rank = Fintype.card n := by
    rw [rank_eq_card_iff_mulVec_injective, ← injective_toEuclideanLin_iff]
    by_contra hn
    exact hμ.ne' (A.toEuclideanLin.minimalStretch_eq_zero_of_not_injective hn)
  rw [mul_assoc, map_add, LinearMap.add_apply]
  refine (mul_le_mul_of_nonneg_left (A.toEuclideanLin.minimalStretch_mul_norm_le_norm_apply z)
    hδ.le).trans ?_
  have hrel : ‖A.toEuclideanLin z + D.toEuclideanLin z - A.toEuclideanLin z‖ ≤
      A.condTwo * ε * ‖A.toEuclideanLin z‖ := by
    rw [add_sub_cancel_left]
    exact norm_toEuclideanLin_le_condTwo_mul hA hD z
  exact (TauCeti.one_sub_mul_norm_le_and_norm_le_one_add_mul_norm hrel).1

/-- A perturbation within the reciprocal condition number preserves full column rank. -/
theorem rank_add_eq_card_of_condTwo_mul_lt_one {A D : Matrix m n 𝕜} {ε : ℝ}
    (hA : A.rank = Fintype.card n) (hD : ‖D‖ ≤ ε * ‖A‖) (hκ : A.condTwo * ε < 1) :
    (A + D).rank = Fintype.card n := by
  rw [rank_eq_card_iff_mulVec_injective, ← injective_toEuclideanLin_iff] at hA ⊢
  by_cases h : Nontrivial (EuclideanSpace 𝕜 n)
  · have hμ := A.toEuclideanLin.minimalStretch_pos_iff.mpr hA
    exact (A + D).toEuclideanLin.minimalStretch_pos_iff.mp
      ((mul_pos (sub_pos.mpr hκ) hμ).trans_le
        ((A + D).toEuclideanLin.le_minimalStretch_iff.mpr
          (le_norm_toEuclideanLin_add_of_norm_le hD)))
  · let := not_nontrivial_iff_subsingleton.mp h
    exact Function.injective_of_subsingleton _

end Rectangular

/-- A square matrix that stretches every vector by at least `c > 0` has an inverse of Euclidean
operator norm at most `c⁻¹`. -/
theorem l2_opNorm_inv_le_inv_of_forall_mul_norm_le (A : Matrix n n 𝕜) {c : ℝ} (hc : 0 < c)
    (h : ∀ v : EuclideanSpace 𝕜 n, c * ‖v‖ ≤ ‖A.toEuclideanLin v‖) : ‖A⁻¹‖ ≤ c⁻¹ := by
  rw [l2_opNorm_inv_eq_inv_minimalStretch]
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [A.toEuclideanLin.minimalStretch_of_subsingleton, _root_.inv_zero]
    exact inv_nonneg.2 hc.le
  · exact inv_anti₀ hc ((A.toEuclideanLin.le_minimalStretch_iff).2 h)

open Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜}

/-- If `A = V diag(d) V⁻¹` with `V` invertible and `|p(d i)| ≤ M` for every `i`, then the spectral
norm of `p(A)` is at most `κ(V) M`. -/
theorem l2_opNorm_aeval_le_conditionNumber_mul {V : Matrix ι ι 𝕜} (hV : IsUnit V) {d : ι → 𝕜}
    (hA : A = V * diagonal d * V⁻¹) {p : 𝕜[X]} {M : ℝ} (hM : ∀ i, ‖p.eval (d i)‖ ≤ M) :
    ‖aeval A p‖ ≤ TauCeti.conditionNumber V * M := by
  have hp : aeval A p = V * diagonal (fun i ↦ p.eval (d i)) * V⁻¹ := by
    rw [hA]
    simpa only [coe_units_inv, IsUnit.unit_spec] using Matrix.aeval_conj_diagonal (c := d) hV.unit p
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [TauCeti.conditionNumber_def, norm_of_subsingleton]
  have hdiag : ‖(diagonal fun i ↦ p.eval (d i) : Matrix ι ι 𝕜)‖ ≤ M := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonempty _).2 hM
  rw [hp, TauCeti.conditionNumber_def, ← nonsing_inv_eq_ringInverse]
  calc ‖V * diagonal (fun i ↦ p.eval (d i)) * V⁻¹‖
      ≤ ‖V‖ * ‖(diagonal fun i ↦ p.eval (d i) : Matrix ι ι 𝕜)‖ * ‖V⁻¹‖ := norm_mul₃_le
    _ ≤ ‖V‖ * M * ‖V⁻¹‖ := by gcongr
    _ = ‖V‖ * ‖V⁻¹‖ * M := mul_right_comm _ _ _

end Matrix
