/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Orthogonal sums of quadratic maps on coordinate spaces

For quadratic maps `Q` on `ι → M` and `Q'` on `ι' → M`, their orthogonal sum is the quadratic map
`x ↦ Q (x ∘ inl) + Q' (x ∘ inr)` on `ι ⊕ ι' → M` (`QuadraticMap.orthogonalSum`): Mathlib's
`QuadraticMap.prod` transported along `LinearEquiv.sumArrowLequivProdArrow`. Its polar form is the
sum of the two polar forms (`QuadraticMap.polar_orthogonalSum`). For quadratic forms on `ι → R`,
the Gram matrix of the polar form of the sum is the block diagonal matrix of the two Gram matrices
(`QuadraticMap.toMatrix'_polarBilin_orthogonalSum`). Over a domain, a bilinear form on `ι → R` is
nondegenerate exactly when the determinant of its Gram matrix is nonzero
(`LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero`), so the polar form of the sum is
nondegenerate exactly when both polar forms are
(`QuadraticMap.nondegenerate_polarBilin_orthogonalSum_iff`).

## Main definitions

* `QuadraticMap.orthogonalSum Q Q'`: the orthogonal sum of `Q` and `Q'` on `ι ⊕ ι' → M`.

## Main results

* `QuadraticMap.toMatrix'_polarBilin_orthogonalSum`: the polar Gram matrix of `Q.orthogonalSum Q'`
  is `fromBlocks A 0 0 A'`.
* `QuadraticMap.nondegenerate_polarBilin_orthogonalSum_iff`: the polar form of `Q.orthogonalSum Q'`
  is nondegenerate if and only if those of `Q` and `Q'` are.
-/

public section

namespace LinearMap.BilinForm

variable {R ι : Type*} [CommRing R] [IsDomain R] [Fintype ι] [DecidableEq ι]

/-- A bilinear form on `ι → R` over a domain is nondegenerate if and only if the determinant of its
Gram matrix is nonzero. -/
theorem nondegenerate_iff_det_toMatrix'_ne_zero {B : LinearMap.BilinForm R (ι → R)} :
    B.Nondegenerate ↔ (toMatrix' B).det ≠ 0 := by
  rw [← Matrix.nondegenerate_iff_det_ne_zero, nondegenerate_toMatrix'_iff]

end LinearMap.BilinForm

namespace QuadraticMap

variable {R M N ι ι' : Type*}

section Semiring

variable [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]

/-- The orthogonal sum `x ↦ Q (x ∘ inl) + Q' (x ∘ inr)` of quadratic maps on `ι → M` and `ι' → M`,
as a quadratic map on `ι ⊕ ι' → M`. -/
noncomputable def orthogonalSum (Q : QuadraticMap R (ι → M) N) (Q' : QuadraticMap R (ι' → M) N) :
    QuadraticMap R (ι ⊕ ι' → M) N :=
  (Q.prod Q').comp (LinearEquiv.sumArrowLequivProdArrow ι ι' R M).toLinearMap

/-- The value of an orthogonal sum is the sum of the values of its two halves. -/
@[simp]
theorem orthogonalSum_apply (Q : QuadraticMap R (ι → M) N) (Q' : QuadraticMap R (ι' → M) N)
    (x : ι ⊕ ι' → M) :
    Q.orthogonalSum Q' x = Q (fun i ↦ x (.inl i)) + Q' (fun i ↦ x (.inr i)) :=
  (rfl)

end Semiring

section Ring

variable [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

/-- The polar form of an orthogonal sum is the sum of the polar forms of its two halves. -/
theorem polar_orthogonalSum (Q : QuadraticMap R (ι → M) N) (Q' : QuadraticMap R (ι' → M) N)
    (x y : ι ⊕ ι' → M) :
    polar (Q.orthogonalSum Q') x y =
      polar Q (fun i ↦ x (.inl i)) (fun i ↦ y (.inl i)) +
        polar Q' (fun i ↦ x (.inr i)) (fun i ↦ y (.inr i)) := by
  have h := LinearMap.congr_fun₂ (polarBilin_comp (Q.prod Q')
    (LinearEquiv.sumArrowLequivProdArrow ι ι' R M).toLinearMap) x y
  simp only [polarBilin_apply_apply, LinearMap.compl₁₂_apply, polar_prod] at h
  exact h

section Matrix

variable [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

/-- The Gram matrix of the polar form of an orthogonal sum is block diagonal. -/
theorem toMatrix'_polarBilin_orthogonalSum (Q : QuadraticForm R (ι → R))
    (Q' : QuadraticForm R (ι' → R)) :
    LinearMap.BilinForm.toMatrix' (polarBilin (Q.orthogonalSum Q')) =
      Matrix.fromBlocks (LinearMap.BilinForm.toMatrix' (polarBilin Q)) 0 0
        (LinearMap.BilinForm.toMatrix' (polarBilin Q')) := by
  have hl : ∀ i : ι, (fun i' ↦ (Pi.single (.inl i) (1 : R) : ι ⊕ ι' → R) (.inl i')) =
      Pi.single i 1 := fun i ↦ by
    ext i'
    simp [Pi.single_apply]
  have hl0 : ∀ i : ι', (fun i' ↦ (Pi.single (.inr i) (1 : R) : ι ⊕ ι' → R) (.inl i')) = 0 :=
    fun i ↦ by
      ext i'
      simp
  have hr : ∀ i : ι', (fun i' ↦ (Pi.single (.inr i) (1 : R) : ι ⊕ ι' → R) (.inr i')) =
      Pi.single i 1 := fun i ↦ by
    ext i'
    simp [Pi.single_apply]
  have hr0 : ∀ i : ι, (fun i' ↦ (Pi.single (.inl i) (1 : R) : ι ⊕ ι' → R) (.inr i')) = 0 :=
    fun i ↦ by
      ext i'
      simp
  ext (i | i) (j | j) <;>
    simp only [LinearMap.BilinForm.toMatrix'_apply, polar_orthogonalSum, hl, hl0, hr, hr0,
      polarBilin_apply_apply, polar_zero_left, polar_zero_right, add_zero, zero_add,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]

/-- The polar determinant of an orthogonal sum is the product of the two polar determinants. -/
theorem det_toMatrix'_polarBilin_orthogonalSum (Q : QuadraticForm R (ι → R))
    (Q' : QuadraticForm R (ι' → R)) :
    (LinearMap.BilinForm.toMatrix' (polarBilin (Q.orthogonalSum Q'))).det =
      (LinearMap.BilinForm.toMatrix' (polarBilin Q)).det *
        (LinearMap.BilinForm.toMatrix' (polarBilin Q')).det := by
  rw [toMatrix'_polarBilin_orthogonalSum, Matrix.det_fromBlocks_zero₂₁]

end Matrix

/-- Over a domain, the polar form of an orthogonal sum of forms in finitely many variables is
nondegenerate if and only if the polar forms of both halves are. -/
theorem nondegenerate_polarBilin_orthogonalSum_iff [IsDomain R] [Finite ι] [Finite ι']
    {Q : QuadraticForm R (ι → R)} {Q' : QuadraticForm R (ι' → R)} :
    (polarBilin (Q.orthogonalSum Q')).Nondegenerate ↔
      (polarBilin Q).Nondegenerate ∧ (polarBilin Q').Nondegenerate := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite ι'
  simp only [LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero,
    det_toMatrix'_polarBilin_orthogonalSum, ne_eq, mul_eq_zero, not_or]

end Ring

end QuadraticMap
