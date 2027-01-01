/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.SimpleRing.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Module
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Annihilator
import TauCeti.Algebra.Coalgebra.Comodule.Schur
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.RingTheory.Semisimple.EndAlgebra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Balanced
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Subcoalgebra

/-!
# The coefficient space of a simple comodule

Over an algebraically closed field, the matrix coefficient map of a finite-dimensional
simple comodule `M` identifies `M* ⊗ M` with its coefficient subcoalgebra. In particular,
that subcoalgebra has dimension `(dim M)²`, and the entries of the coefficient matrix of any
simple comodule in any basis are linearly independent
(`TauCeti.Comodule.linearIndependent_coefficientMatrix`).

The relations among the matrix coefficients of a simple comodule over any field are the
balancing relations `φ ⊗ f m - (φ ∘ f) ⊗ m` for its comodule endomorphisms `f`
(`TauCeti.Comodule.ker_matrixCoefficientTensor`). Over an algebraically closed field the
endomorphisms are scalars by Schur's lemma, so there are no relations
(`TauCeti.Comodule.balancingSubmodule_eq_bot`). More generally, over any field the matrix
coefficient map `M* ⊗ M → C` of a simple comodule whose endomorphisms are all scalars is
injective (`TauCeti.Comodule.matrixCoefficientTensor_injective_of_forall_exists_eq_smul_id`). No
linear reductivity assumption on the coalgebra is needed. For an affine group this identifies the
individual blocks in the algebraic Peter--Weyl decomposition, including in positive
characteristic.

Over an arbitrary field the comodule endomorphisms of a simple comodule `M` form a division
algebra `E`, and the coefficient space of `M` is the tensor product of `M*` and `M` balanced over
`E`. Its dimension is `(dim M)² / dim E`
(`TauCeti.Comodule.finrank_matrixCoefficientSubmodule_mul_finrank_hom`): the convolution dual acts
on `M` through the `E`-linear endomorphisms, a matrix algebra over the opposite of `E`, and that
image is the dual of the coefficient space. For the norm-one torus of `ℂ` over `ℝ` acting on `ℝ²`
by rotations, `E = ℂ` and the coefficient space is spanned by the two coordinate functions.

## Main declarations

* `TauCeti.Comodule.finrank_matrixCoefficientSubmodule_mul_finrank_hom`: over any field, the
  dimension of the coefficient space of a simple comodule `M` times the dimension of its
  endomorphism algebra is `(dim M)²`.
* `TauCeti.Comodule.matrixCoefficientTensor_injective_of_forall_exists_eq_smul_id`: over any
  field, the map `M* ⊗ M → C` of a simple comodule with only scalar endomorphisms is injective.
* `TauCeti.Comodule.matrixCoefficientTensorEquiv`: over an algebraically closed field, the
  coefficient space of a simple comodule `M` is `M* ⊗ M`.
* `TauCeti.Comodule.linearIndependent_coefficientMatrix_of_forall_exists_eq_smul_id`: over any
  field, the matrix coefficients in a basis of a simple comodule with only scalar endomorphisms are
  linearly independent.
* `TauCeti.Comodule.linearIndependent_coefficientMatrix`: over an algebraically closed field, the
  matrix coefficients of a simple comodule in a basis are linearly independent.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2.
* J. S. Milne, *Algebraic Groups* (2017), §12, matrix coefficients.
* R. S. Pierce, *Associative Algebras*, GTM 88, Chapter 12, for the dimension of the centralizer
  of a division algebra.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

section Field

variable {k C M : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
  [AddCommGroup M] [Module k M] [Comodule k C M] [IsSimpleOrder (Subcomodule k C M)]

attribute [local instance] convolutionModule in
/-- **The dimension of the coefficient space of a simple comodule.** Over any field, the dimension
of the coefficient space of a simple comodule `M`, times the dimension of the division algebra of
comodule endomorphisms of `M`, is `(dim M)²`. Over an algebraically closed field the endomorphisms
are the scalars and the coefficient space has dimension `(dim M)²`. -/
theorem finrank_matrixCoefficientSubmodule_mul_finrank_hom :
    Module.finrank k (matrixCoefficientSubmodule (R := k) (C := C) (M := M)) *
      Module.finrank k (Hom k C M M) = Module.finrank k M ^ 2 := by
  have : Module.Finite k M := finite_of_isSimpleOrder (C := C)
  have : IsSimpleModule (WithConv (C →ₗ[k] k)) M := isSimpleModule_convolution_iff.mpr inferInstance
  have : Module.Finite (Module.End (WithConv (C →ₗ[k] k)) M) M :=
    Module.Finite.of_restrictScalars_finite k _ _
  -- By the density theorem, the convolution dual acts through exactly the endomorphisms of `M`
  -- which are linear over the division ring of comodule endomorphisms.
  have hrange : LinearMap.range (convolutionAction (R := k) (C := C) (M := M)).toLinearMap =
      LinearMap.range
        (LinearMap.restrictScalarsₗ k (Module.End (WithConv (C →ₗ[k] k)) M) M M k) := by
    ext T
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨Module.toModuleEnd (Module.End (WithConv (C →ₗ[k] k)) M) M a, rfl⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨a, rfl⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective g
      exact ⟨a, rfl⟩
  have : IsSimpleRing (Module.End (WithConv (C →ₗ[k] k)) M) :=
    DivisionRing.isSimpleRing (Module.End (WithConv (C →ₗ[k] k)) M)
  rw [← finrank_range_convolutionAction, hrange,
    LinearMap.finrank_range_of_inj (LinearMap.restrictScalars_injective k),
    Hom.convolutionLinearEquiv.finrank_eq]
  exact IsSimpleRing.finrank_end_mul_finrank_eq_sq k

/-- The comodule endomorphisms of a simple comodule over a field form a nonzero
finite-dimensional space. -/
theorem finrank_hom_self_pos : 0 < Module.finrank k (Hom k C M M) := by
  have : Module.Finite k M := finite_of_isSimpleOrder (C := C)
  have : Nontrivial M := nontrivial_of_isSimpleOrder k C M
  refine Nat.pos_of_ne_zero fun h ↦ ?_
  have hsq := finrank_matrixCoefficientSubmodule_mul_finrank_hom (k := k) (C := C) (M := M)
  rw [h, mul_zero] at hsq
  exact (pow_pos Module.finrank_pos 2).ne hsq

/-- Over any field, the coefficient space of a simple comodule `M` has dimension `(dim M)²`
divided by the dimension of the division algebra of comodule endomorphisms of `M`; the division
is exact. -/
theorem finrank_matrixCoefficientSubmodule :
    Module.finrank k (matrixCoefficientSubmodule (R := k) (C := C) (M := M)) =
      Module.finrank k M ^ 2 / Module.finrank k (Hom k C M M) :=
  Nat.eq_div_of_mul_eq_left finrank_hom_self_pos.ne'
    finrank_matrixCoefficientSubmodule_mul_finrank_hom

end Field

section ScalarEndomorphisms

variable {k C M : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
  [AddCommGroup M] [Module k M] [Comodule k C M] [IsSimpleOrder (Subcomodule k C M)]

/-- The matrix coefficient tensor map of a simple comodule over any field is injective when
every comodule endomorphism is a scalar: its kernel consists of the balancing relations, and
scalar endomorphisms give none. -/
theorem matrixCoefficientTensor_injective_of_forall_exists_eq_smul_id
    (hM : ∀ f : Hom k C M M, ∃ c : k, f = c • Hom.id k C M) :
    Function.Injective (matrixCoefficientTensor (R := k) (C := C) (M := M)) := by
  have : Module.Finite k M := finite_of_isSimpleOrder (C := C)
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  have hmem : z ∈ balancingSubmodule k C M :=
    (ker_matrixCoefficientTensor isCompletelyReducible_of_isSimpleOrder).le hz
  rwa [balancingSubmodule_eq_bot_of_forall_exists_eq_smul_id hM, Submodule.mem_bot] at hmem

end ScalarEndomorphisms

section Finite

variable {k C M : Type*} [Field k] [IsAlgClosed k]
  [AddCommGroup C] [Module k C] [Coalgebra k C]
  [AddCommGroup M] [Module k M] [Comodule k C M]
  [Module.Finite k M] [IsSimpleOrder (Subcomodule k C M)]

omit [Module.Finite k M] in
variable (k C M) in
/-- Over an algebraically closed field, a simple comodule has no balancing relations, since its
endomorphisms are scalars. -/
@[simp]
theorem balancingSubmodule_eq_bot : balancingSubmodule k C M = ⊥ :=
  balancingSubmodule_eq_bot_of_forall_exists_eq_smul_id fun f ↦ f.exists_eq_smul_id

omit [Module.Finite k M] in
/-- The matrix coefficient tensor map of a simple comodule over an algebraically closed field is
injective. -/
theorem matrixCoefficientTensor_injective :
    Function.Injective (matrixCoefficientTensor (R := k) (C := C) (M := M)) :=
  matrixCoefficientTensor_injective_of_forall_exists_eq_smul_id fun f ↦ f.exists_eq_smul_id

/-- The coefficient tensor identifies a simple comodule's tensor product `M* ⊗ M` with the
underlying module of its coefficient subcoalgebra. -/
noncomputable def matrixCoefficientTensorEquiv :
    Module.Dual k M ⊗[k] M ≃ₗ[k]
      (matrixCoefficientSubcoalgebra (R := k) (C := C) (M := M)).toSubmodule :=
  LinearEquiv.ofInjective (matrixCoefficientTensor (R := k) (C := C))
      matrixCoefficientTensor_injective ≪≫ₗ
    LinearEquiv.ofEq _ _ (by
      rw [range_matrixCoefficientTensor, matrixCoefficientSubcoalgebra_toSubmodule])

/-- The coefficient-space identification is the coefficient tensor map on underlying vectors. -/
@[simp]
theorem coe_matrixCoefficientTensorEquiv_apply (z : Module.Dual k M ⊗[k] M) :
    (matrixCoefficientTensorEquiv (C := C) z : C) =
      matrixCoefficientTensor (C := C) z := by
  simp [matrixCoefficientTensorEquiv]

/-- The inverse coefficient-space identification recovers the tensor of a coefficient. -/
@[simp]
theorem matrixCoefficientTensor_matrixCoefficientTensorEquiv_symm
    (c : (matrixCoefficientSubcoalgebra (R := k) (C := C) (M := M)).toSubmodule) :
    matrixCoefficientTensor (C := C) ((matrixCoefficientTensorEquiv (C := C)).symm c) =
      (c : C) := by
  rw [← coe_matrixCoefficientTensorEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The coefficient subcoalgebra of a finite-dimensional simple comodule has square dimension
over an algebraically closed field. -/
theorem finrank_matrixCoefficientSubcoalgebra :
    Module.finrank k (matrixCoefficientSubcoalgebra (R := k) (C := C) (M := M)).toSubmodule =
      Module.finrank k M ^ 2 := by
  rw [← (matrixCoefficientTensorEquiv (k := k) (C := C) (M := M)).finrank_eq,
    Module.finrank_tensorProduct, Subspace.dual_finrank_eq, pow_two]

end Finite

/-- **Linear independence of the matrix coefficients of a simple comodule.** Over any field, if
every comodule endomorphism of a simple comodule is a scalar, then the entries of its coefficient
matrix in any basis are linearly independent. -/
theorem linearIndependent_coefficientMatrix_of_forall_exists_eq_smul_id {k C M ι : Type*} [Field k]
    [AddCommGroup C] [Module k C] [Coalgebra k C]
    [AddCommGroup M] [Module k M] [Comodule k C M] [IsSimpleOrder (Subcomodule k C M)]
    (hM : ∀ f : Hom k C M M, ∃ c : k, f = c • Hom.id k C M) (b : Module.Basis ι k M) :
    LinearIndependent k (Function.uncurry (coefficientMatrix (C := C) b)) := by
  classical
  have : Module.Finite k M := Comodule.finite_of_isSimpleOrder (C := C)
  have : Finite ι := Module.Finite.finite_basis b
  have hcomp :
      ⇑(Finsupp.linearCombination k (Function.uncurry (coefficientMatrix (C := C) b))) =
        ⇑(matrixCoefficientTensor (R := k) (C := C) (M := M)) ∘
          ⇑(Finsupp.linearCombination k ⇑(b.dualBasis.tensorProduct b)) := by
    ext l
    simp only [Function.comp_apply, Finsupp.linearCombination_apply, map_finsuppSum, map_smul]
    refine Finsupp.sum_congr fun ⟨i, j⟩ _ ↦ ?_
    simp [Function.uncurry, coefficientMatrix_apply, Module.Basis.tensorProduct_apply,
      b.coe_dualBasis]
  rw [LinearIndependent, hcomp]
  exact (matrixCoefficientTensor_injective_of_forall_exists_eq_smul_id hM).comp
    (b.dualBasis.tensorProduct b).linearIndependent

/-- Over an algebraically closed field, the entries of the coefficient matrix of any simple
comodule in any basis are linearly independent: its endomorphisms are scalars by Schur's lemma. -/
theorem linearIndependent_coefficientMatrix {k C M ι : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup C] [Module k C] [Coalgebra k C]
    [AddCommGroup M] [Module k M] [Comodule k C M] [IsSimpleOrder (Subcomodule k C M)]
    (b : Module.Basis ι k M) :
    LinearIndependent k (Function.uncurry (coefficientMatrix (C := C) b)) :=
  linearIndependent_coefficientMatrix_of_forall_exists_eq_smul_id (fun f ↦ f.exists_eq_smul_id) b

end TauCeti.Comodule
