/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
public import TauCeti.LinearAlgebra.CliffordAlgebra.BaseChange.Form.Basic
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.QuadraticForm.ExtendScalars

/-!
# The Clifford algebra of `q_A` is the scalar extension of the Clifford algebra of `q`

Let `q` be a quadratic form on `R^n`, let `A` be a commutative `R`-algebra, and let
`q_A = QuadraticForm.baseChangeForm q A` be the form on `A^n` with the same coefficients. The
morphism `CliffordAlgebra.baseChangeHom q A : C(q) → C(q_A)` extends to an isomorphism of
`A`-algebras `A ⊗[R] C(q) ≃ C(q_A)` (`CliffordAlgebra.baseChangeFormEquiv`). Nothing assumes `2`
invertible, in contrast to Mathlib's `CliffordAlgebra.equivBaseChange`, which is stated for
Mathlib's `QuadraticForm.baseChange`.

Under this isomorphism the grade involution, the reversal and the projections onto the even and odd
parts of `C(q_A)` are the scalar extensions of those of `C(q)`, and the vectors `ι(A^n)` are the
image of the scalar extension of `ι`.

## Main declarations

* `CliffordAlgebra.baseChangeFormEquiv`: the isomorphism `A ⊗[R] C(q) ≃ₐ[A] C(q_A)`.
* `CliffordAlgebra.baseChangeFormEquiv_symm_ι`: the inverse on vectors.
* `CliffordAlgebra.baseChangeFormEquiv_baseChange_involute`,
  `CliffordAlgebra.baseChangeFormEquiv_baseChange_reverse`: compatibility with the involutions.
* `CliffordAlgebra.proj_evenOdd_baseChangeFormEquiv`: compatibility with the `ℤ/2`-grading.
* `CliffordAlgebra.baseChangeFormEquiv_mem_range_ι_iff`: compatibility with the vectors.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §C.2, for Clifford algebras of quadratic
  spaces over a ring.
-/

public section

open scoped TensorProduct

namespace CliffordAlgebra

open QuadraticForm (baseChangeForm baseChangeForm_algebraMap_comp)

variable {R n : Type*} [CommRing R] [Fintype n] [LinearOrder n] (q : QuadraticForm R (n → R))
  (A : Type*) [CommRing A] [Algebra R A]

/-- The vector `Σ mᵢ ⊗ ι(eᵢ)` of `A ⊗ C(q)` attached to `m ∈ A^n`. -/
private noncomputable def tensorVector : (n → A) →ₗ[A] A ⊗[R] CliffordAlgebra q :=
  ∑ i, (LinearMap.proj i).smulRight (1 ⊗ₜ[R] ι q (Pi.single i 1))

private theorem tensorVector_apply (m : n → A) :
    tensorVector q A m = ∑ i, m i • (1 ⊗ₜ[R] ι q (Pi.single i 1)) := by
  simp [tensorVector]

private theorem tensorVector_algebraMap_comp (x : n → R) :
    tensorVector q A (algebraMap R A ∘ x) = 1 ⊗ₜ[R] ι q x := by
  conv_rhs => rw [pi_eq_sum_univ' x]
  simp only [tensorVector_apply, Function.comp_apply, map_sum, map_smul, TensorProduct.tmul_sum,
    TensorProduct.tmul_smul, algebraMap_smul]

/-- The square of `Σ mᵢ ⊗ ι(eᵢ)` is `q_A(m)`. Both sides are quadratic maps on `A^n`, so it is
enough to compare them on vectors with coordinates in `R`, where this is `ι(x)² = q(x)`. -/
private theorem tensorVector_mul_self (m : n → A) :
    tensorVector q A m * tensorVector q A m =
      algebraMap A (A ⊗[R] CliffordAlgebra q) (baseChangeForm q A m) := by
  have h : LinearMap.BilinMap.toQuadraticMap
        ((LinearMap.mul A (A ⊗[R] CliffordAlgebra q)).compl₁₂ (tensorVector q A)
          (tensorVector q A)) =
      (Algebra.linearMap A (A ⊗[R] CliffordAlgebra q)).compQuadraticMap (baseChangeForm q A) :=
    QuadraticMap.ext_algebraMap_comp fun x : n → R ↦ by
      rw [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
        tensorVector_algebraMap_comp, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ι_sq_scalar,
        LinearMap.compQuadraticMap_apply, baseChangeForm_algebraMap_comp, Algebra.linearMap_apply,
        ← IsScalarTower.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']
  simpa only [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.compl₁₂_apply,
    LinearMap.mul_apply', LinearMap.compQuadraticMap_apply, Algebra.linearMap_apply] using
    DFunLike.congr_fun h m

/-- **The Clifford algebra of `q_A` is the scalar extension of that of `q`**: the isomorphism of
`A`-algebras `A ⊗[R] C(q) ≃ C(q_A)` extending `CliffordAlgebra.baseChangeHom`, with no assumption
on `2`. -/
noncomputable def baseChangeFormEquiv :
    A ⊗[R] CliffordAlgebra q ≃ₐ[A] CliffordAlgebra (baseChangeForm q A) :=
  AlgEquiv.ofAlgHom
    (AlgHom.liftEquiv R A _ _ (baseChangeHom q A))
    (lift (baseChangeForm q A) ⟨tensorVector q A, tensorVector_mul_self q A⟩)
    (by
      refine CliffordAlgebra.hom_ext (LinearMap.ext fun m ↦ ?_)
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, lift_ι_apply,
        tensorVector_apply, map_sum, map_smul, AlgHom.liftEquiv_tmul, one_smul, AlgHom.id_apply]
      rw [← ι_eq_sum_smul_baseChangeHom])
    (by
      refine Algebra.TensorProduct.ext (by ext) (CliffordAlgebra.hom_ext (LinearMap.ext fun x ↦ ?_))
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
        AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply,
        AlgHom.liftEquiv_tmul, one_smul, baseChangeHom_ι, lift_ι_apply,
        tensorVector_algebraMap_comp, AlgHom.id_apply])

variable {q A}

/-- On pure tensors, `baseChangeFormEquiv` is `a ⊗ x ↦ a • x_A`. -/
@[simp]
theorem baseChangeFormEquiv_tmul (a : A) (x : CliffordAlgebra q) :
    baseChangeFormEquiv q A (a ⊗ₜ[R] x) = a • baseChangeHom q A x := by
  rw [baseChangeFormEquiv, AlgEquiv.ofAlgHom_apply, AlgHom.liftEquiv_tmul]

/-- The inverse isomorphism sends the image of `x ∈ C(q)` to `1 ⊗ x`. -/
@[simp]
theorem baseChangeFormEquiv_symm_baseChangeHom (x : CliffordAlgebra q) :
    (baseChangeFormEquiv q A).symm (baseChangeHom q A x) = 1 ⊗ₜ[R] x := by
  rw [AlgEquiv.symm_apply_eq, baseChangeFormEquiv_tmul, one_smul]

/-- The inverse isomorphism sends a vector `ι(m)` with `m ∈ A^n` to `∑ᵢ mᵢ ⊗ ι(eᵢ)`. -/
@[simp]
theorem baseChangeFormEquiv_symm_ι (m : n → A) :
    (baseChangeFormEquiv q A).symm (ι (baseChangeForm q A) m) =
      ∑ i, m i ⊗ₜ[R] ι q (Pi.single i 1) := by
  rw [AlgEquiv.symm_apply_eq, ι_eq_sum_smul_baseChangeHom, map_sum]
  simp only [baseChangeFormEquiv_tmul]

/-- `baseChangeFormEquiv` carries the scalar extension of the grade involution of `C(q)` to the
grade involution of `C(q_A)`. -/
@[simp]
theorem baseChangeFormEquiv_baseChange_involute (x : A ⊗[R] CliffordAlgebra q) :
    baseChangeFormEquiv q A ((involute (Q := q)).toLinearMap.baseChange A x) =
      involute (baseChangeFormEquiv q A x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => simp [baseChangeHom_involute]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `baseChangeFormEquiv` carries the scalar extension of the reversal of `C(q)` to the reversal
of `C(q_A)`. -/
@[simp]
theorem baseChangeFormEquiv_baseChange_reverse (x : A ⊗[R] CliffordAlgebra q) :
    baseChangeFormEquiv q A ((reverse (Q := q)).baseChange A x) =
      reverse (baseChangeFormEquiv q A x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => simp [baseChangeHom_reverse]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The `ℤ/2`-grading of `C(q_A)` is the scalar extension of that of `C(q)`**:
`baseChangeFormEquiv` commutes with the projections onto the parity-`i` parts. -/
theorem proj_evenOdd_baseChangeFormEquiv (i : ZMod 2) (x : A ⊗[R] CliffordAlgebra q) :
    GradedAlgebra.proj (evenOdd (baseChangeForm q A)) i (baseChangeFormEquiv q A x) =
      baseChangeFormEquiv q A ((GradedAlgebra.proj (evenOdd q) i).baseChange A x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    have h := DirectSum.map_decompose_shift (evenOdd q) (evenOdd (baseChangeForm q A))
      (baseChangeHom q A : _ →+ _) id Function.injective_id
      (fun _ _ hx ↦ baseChangeHom_mem_evenOdd hx) i x
    simp only [AddMonoidHom.coe_ofClass, id_eq] at h
    rw [LinearMap.baseChange_tmul, baseChangeFormEquiv_tmul, baseChangeFormEquiv_tmul, map_smul,
      GradedAlgebra.proj_apply, GradedAlgebra.proj_apply, h]

/-- **The vectors of `C(q_A)` are the scalar extension of those of `C(q)`**: `baseChangeFormEquiv`
carries the range of `A ⊗ ι` onto `ι(A^n)`. -/
theorem baseChangeFormEquiv_mem_range_ι_iff (x : A ⊗[R] CliffordAlgebra q) :
    baseChangeFormEquiv q A x ∈ LinearMap.range (ι (baseChangeForm q A)) ↔
      x ∈ LinearMap.range ((ι q).baseChange A) := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨∑ i, m i ⊗ₜ[R] Pi.single i 1, (baseChangeFormEquiv q A).injective ?_⟩
    rw [← hm, ι_eq_sum_smul_baseChangeHom]
    simp only [map_sum, LinearMap.baseChange_tmul, baseChangeFormEquiv_tmul]
  · rintro ⟨y, rfl⟩
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => simpa only [map_add] using add_mem hx hy
    | tmul a m =>
      rw [LinearMap.baseChange_tmul, baseChangeFormEquiv_tmul, baseChangeHom_ι]
      exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)

end CliffordAlgebra
