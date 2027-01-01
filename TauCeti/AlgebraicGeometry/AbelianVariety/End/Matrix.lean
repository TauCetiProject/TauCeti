/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Product
public import TauCeti.Algebra.Matrix.BaseChange
import Mathlib.RingTheory.TensorProduct.Pi

/-!
# Endomorphisms of a power of an abelian variety are matrices

A homomorphism between finite products of abelian varieties is given by its matrix of components
(`AbelianVariety.piHomMulEquiv`, in `TauCeti.AlgebraicGeometry.AbelianVariety.Product`), built
from the inclusions `AbelianVariety.piι` of the factors.

For a finite type `ι`, an endomorphism of the power `∏ᶜ fun _ : ι ↦ A` is in particular given by
its matrix of components `A → A`. The entry `(i, j)` is the component from the `j`-th factor to
the `i`-th one. This identifies the endomorphism ring of the power with the ring of `ι × ι`
matrices over `End A` (`AbelianVariety.endPiRingEquivMatrix`); the statement and its indexing
convention follow Mathlib's `endVecRingEquivMatrixEnd` for endomorphisms of `ι → M` for a module
`M`. Composition becomes matrix
multiplication because multiplication in `End A` is composition in the order of
`Function.comp`. Tensoring with `ℚ` gives the same description of the rational endomorphism
algebra, `End0 (∏ᶜ fun _ : ι ↦ A) ≃ₐ[ℚ] Matrix ι ι (End0 A)`
(`AbelianVariety.end0PiAlgEquivMatrix`), using `TauCeti.Algebra.matrixCoeffBaseChangeAlgEquiv`.
Block-diagonal endomorphisms (`AbelianVariety.endPiMap`, `AbelianVariety.tensorEndPiMap`) correspond
to diagonal matrices.

These identifications reduce the endomorphism algebra of an isotypic abelian variety `Aⁿ` to the
endomorphism algebra of `A`: once `End0 A` is a division algebra, `End0 (Aⁿ)` is a matrix
algebra over it.

## References

* J. S. Milne, [*Abelian Varieties*, course notes, §10](https://www.jmilne.org/math/CourseNotes/AV.pdf#page=52).
-/

public section

open CategoryTheory Limits TensorProduct

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u v

variable {K : Type u} [Field K]

noncomputable section

/-! ### The endomorphism ring of a power -/

section Matrix

variable (A : AbelianVariety K) (ι : Type v) [Fintype ι] [DecidableEq ι]

/-- The endomorphism ring of the power `∏ᶜ fun _ : ι ↦ A` of an abelian variety is the ring of
`ι × ι` matrices over `End A`. The `(i, j)` entry of an endomorphism is its component from the
`j`-th factor to the `i`-th factor. -/
def endPiRingEquivMatrix : End (∏ᶜ fun _ : ι ↦ A) ≃+* Matrix ι ι (End A) where
  toFun α := .of fun i j ↦ End.ofHom (piHomMulEquiv _ _ α.toHom i j)
  invFun M := End.ofHom ((piHomMulEquiv (fun _ : ι ↦ A) _).symm fun i j ↦ (M i j).toHom)
  left_inv α := by simp only [Matrix.of_apply, End.toHom_ofHom, MulEquiv.symm_apply_apply,
    End.ofHom_toHom]
  right_inv M := Matrix.ext fun i j ↦ by
    simp only [Matrix.of_apply, End.toHom_ofHom, MulEquiv.apply_symm_apply, End.ofHom_toHom]
  map_mul' α β := by
    ext i j : 1
    refine End.toHom_injective ?_
    simp only [Matrix.of_apply, Matrix.mul_apply, End.toHom_ofHom, End.toHom_mul, End.toHom_sum,
      piHomMulEquiv_apply, Category.assoc]
    rw [← comp_finset_prod, ← comp_finset_prod, finset_prod_π_comp_piι_comp]
  map_add' α β := Matrix.ext fun i j ↦ End.toHom_injective <| by
    simp only [Matrix.of_apply, Matrix.add_apply, End.toHom_ofHom, End.toHom_add, map_mul,
      Pi.mul_apply]

/-- The `(i, j)` entry of the matrix of an endomorphism of a power is its component from the
`j`-th factor to the `i`-th factor. -/
@[simp]
lemma toHom_endPiRingEquivMatrix_apply (α : End (∏ᶜ fun _ : ι ↦ A)) (i j : ι) :
    (endPiRingEquivMatrix A ι α i j).toHom = piι (fun _ : ι ↦ A) j ≫ α.toHom ≫ Pi.π _ i :=
  (End.toHom_ofHom _).trans (piHomMulEquiv_apply _ _ _ _ _)

/-- The endomorphism of a power with a given matrix: the product over all entries `(i, j)` of the
projection to the `j`-th factor, the entry, and the inclusion of the `i`-th factor. -/
@[simp]
lemma toHom_endPiRingEquivMatrix_symm_apply (M : Matrix ι ι (End A)) :
    ((endPiRingEquivMatrix A ι).symm M).toHom =
      ∏ i, ∏ j, Pi.π _ j ≫ (M i j).toHom ≫ piι (fun _ : ι ↦ A) i :=
  (End.toHom_ofHom _).trans (piHomMulEquiv_symm_apply _ _ _)

/-- A block-diagonal endomorphism of a power (`AbelianVariety.endPiMap`) has the diagonal matrix of
its blocks. -/
@[simp]
lemma endPiRingEquivMatrix_endPiMap (a : ι → End A) :
    endPiRingEquivMatrix A ι (endPiMap (fun _ ↦ A) a) = Matrix.diagonal a := by
  ext i j : 1
  refine End.toHom_injective ?_
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [Matrix.diagonal_apply_ne _ h, piι_π_of_ne_assoc _ h.symm]

/-- The endomorphism of a power with a diagonal matrix is block-diagonal
(`AbelianVariety.endPiMap`), with blocks the diagonal entries. -/
@[simp]
lemma endPiRingEquivMatrix_symm_diagonal (a : ι → End A) :
    (endPiRingEquivMatrix A ι).symm (Matrix.diagonal a) = endPiMap (fun _ ↦ A) a :=
  (RingEquiv.symm_apply_eq _).mpr (endPiRingEquivMatrix_endPiMap A ι a).symm

/-- The rational endomorphism algebra of the power `∏ᶜ fun _ : ι ↦ A` of an abelian variety is the
algebra of `ι × ι` matrices over the rational endomorphism algebra of `A`. It is obtained from
`AbelianVariety.endPiRingEquivMatrix` by tensoring with `ℚ`. -/
def end0PiAlgEquivMatrix : End0 (∏ᶜ fun _ : ι ↦ A) ≃ₐ[ℚ] Matrix ι ι (End0 A) :=
  (Algebra.TensorProduct.congr AlgEquiv.refl (endPiRingEquivMatrix A ι).toIntAlgEquiv).trans
    (TauCeti.Algebra.matrixCoeffBaseChangeAlgEquiv ℤ ℚ ι (End A))

/-- On a pure tensor `q ⊗ α`, each entry of the rational matrix of an endomorphism of a power is
`q` tensored with the corresponding entry of the matrix of `α`. -/
@[simp]
lemma end0PiAlgEquivMatrix_tmul_apply (q : ℚ) (α : End (∏ᶜ fun _ : ι ↦ A)) (i j : ι) :
    end0PiAlgEquivMatrix A ι (q ⊗ₜ α) i j = q ⊗ₜ endPiRingEquivMatrix A ι α i j := by
  simp [end0PiAlgEquivMatrix]

/-- A block-diagonal rational endomorphism of a power (`AbelianVariety.tensorEndPiMap`) has the
diagonal matrix of its blocks. -/
@[simp]
lemma end0PiAlgEquivMatrix_tensorEndPiMap (a : ι → End0 A) :
    end0PiAlgEquivMatrix A ι (tensorEndPiMap ℚ (fun _ ↦ A) a) = Matrix.diagonal a := by
  obtain ⟨x, rfl⟩ := (Algebra.TensorProduct.piRight ℤ ℚ ℚ fun _ : ι ↦ End A).surjective a
  induction x using TensorProduct.inductionOn with
  | tmul q b =>
    ext i j
    rw [Algebra.TensorProduct.piRight_tmul, tensorEndPiMap_tmul, end0PiAlgEquivMatrix_tmul_apply,
      endPiRingEquivMatrix_endPiMap,
      ← Matrix.diagonal_map (f := fun x : End A ↦ q ⊗ₜ[ℤ] x) (tmul_zero _ q), Matrix.map_apply]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, hx, hy]
    exact Matrix.diagonal_add _ _

/-- The rational endomorphism of a power with a diagonal matrix is block-diagonal
(`AbelianVariety.tensorEndPiMap`), with blocks the diagonal entries. -/
@[simp]
lemma end0PiAlgEquivMatrix_symm_diagonal (a : ι → End0 A) :
    (end0PiAlgEquivMatrix A ι).symm (Matrix.diagonal a) = tensorEndPiMap ℚ (fun _ ↦ A) a :=
  (AlgEquiv.symm_apply_eq _).mpr (end0PiAlgEquivMatrix_tensorEndPiMap A ι a).symm

/-- The `(i, j)` entry of the rational matrix of a rational endomorphism `α` of a power is its
component from the `j`-th factor to the `i`-th factor: the composite, with rational
coefficients, of the inclusion of the `j`-th factor, `α`, and the projection to the `i`-th
factor. -/
lemma end0PiAlgEquivMatrix_apply (α : End0 (∏ᶜ fun _ : ι ↦ A)) (i j : ι) :
    end0PiAlgEquivMatrix A ι α i j = CoefficientHom.endEquiv ℚ A
      (CoefficientHom.comp (CoefficientHom.ofHom ℚ (piι (fun _ : ι ↦ A) j))
        (CoefficientHom.comp ((CoefficientHom.endEquiv ℚ _).symm α)
          (CoefficientHom.ofHom ℚ (Pi.π (fun _ : ι ↦ A) i)))) := by
  induction α using TensorProduct.inductionOn with
  | tmul q a =>
    have ha :
        (CoefficientHom.endEquiv ℚ _).symm (q ⊗ₜ[ℤ] a) = q ⊗ₜ[ℤ] Additive.ofMul a.toHom := by
      rw [LinearEquiv.symm_apply_eq, CoefficientHom.endEquiv_tmul, End.ofHom_toHom]
    have he : endPiRingEquivMatrix A ι a i j =
        End.ofHom (piι (fun _ : ι ↦ A) j ≫ a.toHom ≫ Pi.π _ i) :=
      End.toHom_injective (by rw [toHom_endPiRingEquivMatrix_apply, End.toHom_ofHom])
    simp only [end0PiAlgEquivMatrix_tmul_apply, he, ha, CoefficientHom.ofHom_def,
      CoefficientHom.comp_tmul, CoefficientHom.endEquiv_tmul, one_mul, mul_one]
  | add α β hα hβ => simp only [map_add, Matrix.add_apply, LinearMap.add_apply, hα, hβ]

end Matrix

end

end TauCeti.AlgebraicGeometry.AbelianVariety
