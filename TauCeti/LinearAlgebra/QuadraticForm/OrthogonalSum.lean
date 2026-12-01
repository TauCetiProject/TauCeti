/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Basic

/-!
# Orthogonal sums of quadratic maps on coordinate spaces

For quadratic maps `Q` on `ι → M` and `Q'` on `ι' → M`, their orthogonal sum is the quadratic map
`x ↦ Q (x ∘ inl) + Q' (x ∘ inr)` on `ι ⊕ ι' → M` (`QuadraticMap.orthogonalSum`): Mathlib's
`QuadraticMap.prod` transported along `LinearEquiv.sumArrowLequivProdArrow`
(`QuadraticMap.orthogonalSum_eq_comp`). Its polar form is the sum of the two polar forms
(`QuadraticMap.polar_orthogonalSum`), so it is nondegenerate exactly when both polar forms are
(`QuadraticMap.nondegenerate_polarBilin_orthogonalSum_iff`). For quadratic forms on `ι → R`, the
Gram matrix of the polar form of the sum is the block diagonal matrix of the two Gram matrices
(`QuadraticMap.toMatrix'_polarBilin_orthogonalSum`).

## Main definitions

* `QuadraticMap.orthogonalSum Q Q'`: the orthogonal sum of `Q` and `Q'` on `ι ⊕ ι' → M`.

## Main results

* `QuadraticMap.toMatrix'_polarBilin_orthogonalSum`: the polar Gram matrix of `Q.orthogonalSum Q'`
  is `fromBlocks A 0 0 A'`.
* `QuadraticMap.nondegenerate_polarBilin_orthogonalSum_iff`: the polar form of `Q.orthogonalSum Q'`
  is nondegenerate if and only if those of `Q` and `Q'` are.
-/

public section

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

/-- An orthogonal sum is `QuadraticMap.prod` pulled back along
`LinearEquiv.sumArrowLequivProdArrow`. -/
theorem orthogonalSum_eq_comp (Q : QuadraticMap R (ι → M) N) (Q' : QuadraticMap R (ι' → M) N) :
    Q.orthogonalSum Q' =
      (Q.prod Q').comp (LinearEquiv.sumArrowLequivProdArrow ι ι' R M).toLinearMap :=
  (rfl)

end Semiring

section Ring

variable [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

/-- The polar form of an orthogonal sum is the sum of the polar forms of its two halves. -/
@[simp]
theorem polar_orthogonalSum (Q : QuadraticMap R (ι → M) N) (Q' : QuadraticMap R (ι' → M) N)
    (x y : ι ⊕ ι' → M) :
    polar (Q.orthogonalSum Q') x y =
      polar Q (fun i ↦ x (.inl i)) (fun i ↦ y (.inl i)) +
        polar Q' (fun i ↦ x (.inr i)) (fun i ↦ y (.inr i)) := by
  have h := LinearMap.congr_fun₂ (polarBilin_comp (Q.prod Q')
    (LinearEquiv.sumArrowLequivProdArrow ι ι' R M).toLinearMap) x y
  simp only [polarBilin_apply_apply, LinearMap.compl₁₂_apply, polar_prod] at h
  exact h

/-- The polar form of an orthogonal sum on vectors given by their two halves.

This is not `@[simp]`, since `simp` proves it from `polar_orthogonalSum`; rewriting with it first
keeps a zero half as `0` rather than `fun _ ↦ 0`, so that `polar_zero_left` and `polar_zero_right`
apply. -/
theorem polar_orthogonalSum_elim (Q : QuadraticMap R (ι → M) N) (Q' : QuadraticMap R (ι' → M) N)
    (x y : ι → M) (x' y' : ι' → M) :
    polar (Q.orthogonalSum Q') (Sum.elim x x') (Sum.elim y y') = polar Q x y + polar Q' x' y' :=
  polar_orthogonalSum Q Q' _ _

/-- The polar form of an orthogonal sum is nondegenerate if and only if the polar forms of both
halves are. -/
theorem nondegenerate_polarBilin_orthogonalSum_iff {Q : QuadraticMap R (ι → M) N}
    {Q' : QuadraticMap R (ι' → M) N} :
    (polarBilin (Q.orthogonalSum Q')).Nondegenerate ↔
      (polarBilin Q).Nondegenerate ∧ (polarBilin Q').Nondegenerate := by
  simp only [(isRefl_polarBilin _).nondegenerate_iff_separatingLeft]
  refine ⟨fun h ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun ⟨h, h'⟩ x hx ↦ ?_⟩
  · have := h (Sum.elim x 0) fun y ↦ by
      rw [← Sum.elim_comp_inl_inr y]
      simpa only [polarBilin_apply_apply, polar_orthogonalSum_elim, polar_zero_left, add_zero]
        using hx _
    exact funext fun i ↦ congrFun this (.inl i)
  · have := h (Sum.elim 0 x) fun y ↦ by
      rw [← Sum.elim_comp_inl_inr y]
      simpa only [polarBilin_apply_apply, polar_orthogonalSum_elim, polar_zero_left, zero_add]
        using hx _
    exact funext fun i ↦ congrFun this (.inr i)
  · rw [← Sum.elim_comp_inl_inr x] at hx ⊢
    have hl := h _ fun y ↦ by
      simpa only [polarBilin_apply_apply, polar_orthogonalSum_elim, polar_zero_right, add_zero]
        using hx (Sum.elim y 0)
    have hr := h' _ fun y ↦ by
      simpa only [polarBilin_apply_apply, polar_orthogonalSum_elim, polar_zero_right, zero_add]
        using hx (Sum.elim 0 y)
    rw [hl, hr, Sum.elim_zero_zero]

section Matrix

variable [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

/-- The Gram matrix of the polar form of an orthogonal sum is block diagonal. -/
theorem toMatrix'_polarBilin_orthogonalSum (Q : QuadraticForm R (ι → R))
    (Q' : QuadraticForm R (ι' → R)) :
    LinearMap.BilinForm.toMatrix' (polarBilin (Q.orthogonalSum Q')) =
      Matrix.fromBlocks (LinearMap.BilinForm.toMatrix' (polarBilin Q)) 0 0
        (LinearMap.BilinForm.toMatrix' (polarBilin Q')) := by
  ext (i | i) (j | j) <;>
    simp [LinearMap.BilinForm.toMatrix'_apply, ← Sum.elim_single_zero, ← Sum.elim_zero_single,
      -polar_orthogonalSum, polar_orthogonalSum_elim]

/-- The polar determinant of an orthogonal sum is the product of the two polar determinants. -/
theorem det_toMatrix'_polarBilin_orthogonalSum (Q : QuadraticForm R (ι → R))
    (Q' : QuadraticForm R (ι' → R)) :
    (LinearMap.BilinForm.toMatrix' (polarBilin (Q.orthogonalSum Q'))).det =
      (LinearMap.BilinForm.toMatrix' (polarBilin Q)).det *
        (LinearMap.BilinForm.toMatrix' (polarBilin Q')).det := by
  rw [toMatrix'_polarBilin_orthogonalSum, Matrix.det_fromBlocks_zero₂₁]

end Matrix

end Ring

end QuadraticMap
