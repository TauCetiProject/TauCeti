/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import TauCeti.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.Algebra.Pi

/-!
# Scalar extension of matrix cokernels

Mapping the entries of a finite matrix along an algebra map presents the scalar extension
of its cokernel. No flatness is required: this is right exactness of tensor product, expressed
in the standard bases. The equivalence keeps track of the quotient generators, so it can be
used to descend module presentations to smaller coefficient rings.

The construction uses Mathlib's finite-product tensor equivalence and the cokernel
base-change equivalence in `TauCeti.LinearAlgebra.TensorProduct.Quotient`.

In the other direction, the `R`-rational solutions of a system `A x = 0` over `S`, that is the
vectors `x : n → R` with `A *ᵥ (algebraMap R S ∘ x) = 0`, form the kernel of the `R`-linear map
`A.mulVecLin.restrictScalars R ∘ₗ Pi.algebraMap n R S`
(`Matrix.mem_ker_mulVecLin_restrictScalars_comp_piAlgebraMap_iff`).

A matrix over a field with finitely many columns is injective on tuples over a nontrivial
commutative algebra exactly when it is injective on tuples over the field
(`Matrix.injective_mulVecLin_map_algebraMap_iff`).
-/

public section

open TensorProduct

namespace Matrix

section Semiring

variable {R S m n : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The standard-basis identifications intertwine scalar extension of a matrix map with
mapping its entries along the algebra map. -/
theorem piScalarRight_comp_baseChange_mulVecLin (A : Matrix m n R) :
    (piScalarRight R S S m).toLinearMap.comp (A.mulVecLin.baseChange S) =
      (A.map (algebraMap R S)).mulVecLin.comp (piScalarRight R S S n).toLinearMap := by
  apply AlgebraTensorModule.ext
  intro b x
  ext i
  simp [piScalarRight_apply, piScalarRightHom_tmul, mulVec, dotProduct,
    Algebra.smul_def, Finset.sum_mul, mul_assoc]

end Semiring

section RationalSolutions

variable {R S m n : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [Fintype n]

/-- A vector `x : n → R` lies in the kernel of
`A.mulVecLin.restrictScalars R ∘ₗ Pi.algebraMap n R S` exactly when its coordinatewise image in
`n → S` solves `A x = 0`. -/
theorem mem_ker_mulVecLin_restrictScalars_comp_piAlgebraMap_iff (A : Matrix m n S) (x : n → R) :
    x ∈ LinearMap.ker (A.mulVecLin.restrictScalars R ∘ₗ Pi.algebraMap n R S) ↔
      A *ᵥ (fun i ↦ algebraMap R S (x i)) = 0 := by
  have hx : Pi.algebraMap n R S x = fun i ↦ algebraMap R S (x i) :=
    funext (TauCeti.piAlgebraMap_apply S x)
  rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply, mulVecLin_apply,
    hx]

end RationalSolutions

/-- **Injectivity of a matrix does not depend on the field of scalars.** A matrix over a field `K`
with finitely many columns is injective on tuples over a nontrivial commutative `K`-algebra `S` if
and only if it is injective on tuples over `K`. -/
@[simp]
theorem injective_mulVecLin_map_algebraMap_iff {K S m n : Type*} [Field K] [CommSemiring S]
    [Nontrivial S] [Algebra K S] [Fintype n] {A : Matrix m n K} :
    Function.Injective (A.map (algebraMap K S)).mulVecLin ↔ Function.Injective A.mulVecLin := by
  refine ⟨fun h u v huv ↦ (algebraMap K S).injective.comp_left (h (funext fun i ↦ ?_)),
    fun h u v huv ↦ funext fun j ↦ ?_⟩
  · simpa only [mulVecLin_apply, ← RingHom.map_mulVec] using
      congrArg (algebraMap K S) (congrFun huv i)
  · -- Linear functionals `φ : S → K` separate points and commute with `A`.
    let := Module.addCommMonoidToAddCommGroup K (M := S)
    have hφ (φ : S →ₗ[K] K) : φ ∘ u = φ ∘ v := h <| funext fun i ↦ by
      simpa [mulVec, dotProduct, ← Algebra.smul_def] using congrArg φ (congrFun huv i)
    refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff K _).mp fun φ ↦ ?_)
    rw [map_sub, sub_eq_zero]
    exact congrFun (hφ φ) j

variable {R S m n : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Scalar extension of a finite matrix cokernel is the cokernel of the matrix obtained by
mapping its entries. This holds for arbitrary commutative coefficient algebras. -/
noncomputable def cokernelBaseChangeEquiv (A : Matrix m n R) :
    S ⊗[R] ((m → R) ⧸ LinearMap.range A.mulVecLin) ≃ₗ[S]
      (m → S) ⧸ LinearMap.range (A.map (algebraMap R S)).mulVecLin :=
  A.mulVecLin.cokernelBaseChangeEquiv ≪≫ₗ
    Submodule.Quotient.equiv _ _ (piScalarRight R S S m) (by
      rw [← LinearMap.range_comp, piScalarRight_comp_baseChange_mulVecLin,
        LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)])

/-- On quotient representatives the cokernel comparison maps each coordinate along the
algebra map and multiplies by the tensor's scalar. -/
@[simp]
theorem cokernelBaseChangeEquiv_tmul (A : Matrix m n R) (s : S) (x : m → R) :
    A.cokernelBaseChangeEquiv (S := S) (s ⊗ₜ[R] Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (fun i ↦ algebraMap R S (x i) * s) := by
  simp [cokernelBaseChangeEquiv, Submodule.Quotient.equiv_apply,
    piScalarRight_apply, piScalarRightHom_tmul, Algebra.smul_def]

/-- The inverse comparison carries a scalar multiple of a standard quotient generator to
the corresponding pure tensor. -/
@[simp]
theorem cokernelBaseChangeEquiv_symm_mk_single (A : Matrix m n R) (i : m) (s : S) :
    (A.cokernelBaseChangeEquiv (S := S)).symm (Submodule.Quotient.mk (Pi.single i s)) =
      s ⊗ₜ[R] Submodule.Quotient.mk (Pi.single i 1) := by
  classical
  apply (A.cokernelBaseChangeEquiv (S := S)).injective
  rw [LinearEquiv.apply_symm_apply, cokernelBaseChangeEquiv_tmul]
  congr 1
  ext j
  simp [Pi.single_apply]

end Matrix
