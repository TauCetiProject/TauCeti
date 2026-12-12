/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Category
public import TauCeti.FieldTheory.RatFunc.Mobius

/-!
# Spatial reversal of matrix difference systems

Let `σ` be an automorphism of a semiring `R`. Reversal (`reverse σ`) sends a matrix
difference system `σ(Y) = A Y` to `σ⁻¹(Y) = σ⁻¹(A)⁻¹ Y` over `(R, σ⁻¹)` and acts identically on
horizontal matrices. Double reversal returns the original system (`reverse_reverse_obj`), reversal
commutes with gauge transformations (`reverse_gauge_matrix`, `reverse_gauge`), and for the rational
`q`-shift `RatFunc.rescale q`, reversal replaces `A(z)` by `A(q⁻¹ z)⁻¹` (`reverse_obj_rescale`).
-/

public section

noncomputable section

open CategoryTheory Matrix

universe u

namespace TauCeti.MatrixDifferenceSystem

section Semiring

variable {R : Type u} [Semiring R] (σ : R ≃+* R)

/-- The reversed coefficient matrix `σ⁻¹(A)⁻¹` of a matrix difference system `σ(Y) = A Y`. -/
def reverseMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : GL ι R) : GL ι R :=
  (Units.map (RingHom.mapMatrix (σ.symm : R →+* R)).toMonoidHom A)⁻¹

/-- Evaluation formula for `reverseMatrix`. -/
theorem reverseMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : GL ι R) :
    reverseMatrix σ A =
      (Units.map (RingHom.mapMatrix (σ.symm : R →+* R)).toMonoidHom A)⁻¹ := by
  rfl

/-- Applying spatial reversal twice to a matrix returns the original matrix. -/
theorem reverseMatrix_reverseMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : GL ι R) :
    reverseMatrix σ.symm (reverseMatrix σ A) = A := by
  rw [reverseMatrix_eq, reverseMatrix_eq]
  ext i j
  simp [map_inv, σ.symm_symm]

private theorem isHorizontal_reverse_mp {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : GL ι R) (B : GL κ R) (H : Matrix κ ι R)
    (h : H.map (σ : R →+* R) * A.val = B.val * H) :
    H.map (σ.symm : R →+* R) * (reverseMatrix σ A).val = (reverseMatrix σ B).val * H := by
  rw [reverseMatrix_eq, reverseMatrix_eq]
  have hm := congrArg (·.map (σ.symm : R →+* R)) h
  have hH : (H.map (σ : R →+* R)).map (σ.symm : R →+* R) = H := by ext i j; simp
  rw [Matrix.map_mul, Matrix.map_mul, hH] at hm
  have hB : ((Units.map (RingHom.mapMatrix (σ.symm : R →+* R)).toMonoidHom B)⁻¹ : GL κ R).val *
      B.val.map (σ.symm : R →+* R) = 1 :=
    Units.inv_mul (Units.map (RingHom.mapMatrix (σ.symm : R →+* R)).toMonoidHom B)
  have hA : A.val.map (σ.symm : R →+* R) *
      ((Units.map (RingHom.mapMatrix (σ.symm : R →+* R)).toMonoidHom A)⁻¹ : GL ι R).val = 1 :=
    Units.mul_inv (Units.map (RingHom.mapMatrix (σ.symm : R →+* R)).toMonoidHom A)
  calc H.map (σ.symm : R →+* R) *
        ((Units.map (RingHom.mapMatrix (σ.symm : R →+* R)).toMonoidHom A)⁻¹ : GL ι R).val
      = ((Units.map (RingHom.mapMatrix (σ.symm : R →+* R)).toMonoidHom B)⁻¹ : GL κ R).val *
          B.val.map (σ.symm : R →+* R) * H.map (σ.symm : R →+* R) *
          ((Units.map (RingHom.mapMatrix (σ.symm : R →+* R)).toMonoidHom A)⁻¹ : GL ι R).val := by
        rw [hB, Matrix.one_mul]
    _ = ((Units.map (RingHom.mapMatrix (σ.symm : R →+* R)).toMonoidHom B)⁻¹ : GL κ R).val *
          (H * A.val.map (σ.symm : R →+* R)) *
          ((Units.map (RingHom.mapMatrix (σ.symm : R →+* R)).toMonoidHom A)⁻¹ : GL ι R).val := by
        rw [Matrix.mul_assoc _ (B.val.map _), ← Matrix.map_mul, ← h, Matrix.map_mul, hH]
    _ = ((Units.map (RingHom.mapMatrix (σ.symm : R →+* R)).toMonoidHom B)⁻¹ : GL κ R).val * H := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hA, Matrix.mul_one]

/-- Reversing the shift replaces a horizontal matrix condition by the reversed condition. -/
theorem isHorizontal_reverse_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : GL ι R) (B : GL κ R) (H : Matrix κ ι R) :
    H.map (σ.symm : R →+* R) * (reverseMatrix σ A).val = (reverseMatrix σ B).val * H ↔
      H.map (σ : R →+* R) * A.val = B.val * H := by
  refine ⟨fun h ↦ ?_, isHorizontal_reverse_mp σ A B H⟩
  have h' := isHorizontal_reverse_mp σ.symm (reverseMatrix σ A) (reverseMatrix σ B) H h
  simpa [reverseMatrix_reverseMatrix, σ.symm_symm] using h'

/-- **Spatial reversal** of matrix difference systems: sends `A` to `σ⁻¹(A)⁻¹` and preserves
horizontal matrices. Exposed so that `((reverse σ).obj A).size` is definitionally `A.size`,
matching `gauge`. -/
@[expose] def reverse :
    MatrixDifferenceSystem (σ : R →+* R) ⥤ MatrixDifferenceSystem (σ.symm : R →+* R) where
  obj A := ⟨A.size, reverseMatrix σ A.matrix⟩
  map f := homMk f.val ((isHorizontal_reverse_iff σ _ _ f.val).mpr f.property)
  map_id _ := hom_ext (by simp)
  map_comp _ _ := hom_ext (by simp)

@[simp]
theorem reverse_obj_size (A : MatrixDifferenceSystem (σ : R →+* R)) :
    ((reverse σ).obj A).size = A.size := (rfl)

theorem reverse_obj_eq (A : MatrixDifferenceSystem (σ : R →+* R)) :
    (reverse σ).obj A = ⟨A.size, reverseMatrix σ A.matrix⟩ := (rfl)

@[simp]
theorem reverse_obj_matrix (A : MatrixDifferenceSystem (σ : R →+* R)) :
    ((reverse σ).obj A).matrix = reverseMatrix σ A.matrix := (rfl)

@[simp]
theorem reverse_map_val {A B : MatrixDifferenceSystem (σ : R →+* R)} (f : A ⟶ B) :
    ((reverse σ).map f).val = f.val := by simp [reverse]

/-- Reversing twice returns the original matrix difference system. -/
theorem reverse_reverse_obj (A : MatrixDifferenceSystem (σ : R →+* R)) :
    (reverse σ.symm).obj ((reverse σ).obj A) = A :=
  MatrixDifferenceSystem.ext rfl (heq_of_eq (reverseMatrix_reverseMatrix σ A.matrix))

/-- Matrix-level commutation of spatial reversal with a gauge transformation:
`σ⁻¹(σ(G) A G⁻¹)⁻¹ = σ⁻¹(G) σ⁻¹(A)⁻¹ G⁻¹`. -/
theorem reverse_gauge_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (G A : GL ι R) :
    reverseMatrix σ (Units.map (RingHom.mapMatrix (σ : R →+* R)).toMonoidHom G * A * G⁻¹) =
      Units.map (RingHom.mapMatrix (σ.symm : R →+* R)).toMonoidHom G *
        reverseMatrix σ A * G⁻¹ := by
  rw [reverseMatrix_eq, reverseMatrix_eq]
  have hG : Units.map (RingHom.mapMatrix (σ.symm : R →+* R)).toMonoidHom
      (Units.map (RingHom.mapMatrix (σ : R →+* R)).toMonoidHom G) = G := by
    ext r c; simp
  rw [map_mul, map_mul, hG, map_inv, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv,
    ← mul_assoc]

end Semiring

section CommRing

variable {R : Type u} [CommRing R] (σ : R ≃+* R)

/-- Reversal commutes with gauge transformations:
`((A.gauge G) reversed) = (A reversed).gauge G`. -/
theorem reverse_gauge (A : MatrixDifferenceSystem (σ : R →+* R)) (G : GL (Fin A.size) R) :
    (reverse σ).obj (A.gauge G) = ((reverse σ).obj A).gauge G :=
  MatrixDifferenceSystem.ext rfl (heq_of_eq (reverse_gauge_matrix σ G A.matrix))

end CommRing

section RatFunc

variable {K : Type u} [Field K] (q : Kˣ)

/-- Over `RatFunc K` with `q`-rescaling, spatial reversal replaces `A(z)` by `A(q⁻¹ z)⁻¹`. -/
theorem reverse_obj_rescale
    (A : MatrixDifferenceSystem
      ((TauCeti.RatFunc.rescale q).toRingEquiv : RatFunc K →+* RatFunc K)) :
    (reverse (TauCeti.RatFunc.rescale q).toRingEquiv).obj A =
      ⟨A.size, (GeneralLinearGroup.map
        ((TauCeti.RatFunc.rescale q⁻¹).toRingEquiv : RatFunc K →+* RatFunc K) A.matrix)⁻¹⟩ := by
  have hsymm : (TauCeti.RatFunc.rescale q).toRingEquiv.symm =
      (TauCeti.RatFunc.rescale q⁻¹).toRingEquiv := by
    ext x
    have hinv : (TauCeti.RatFunc.rescale q).symm = TauCeti.RatFunc.rescale q⁻¹ := by
      rw [← AlgEquiv.aut_inv, ← map_inv]
    exact congrArg (· x) hinv
  rw [reverse_obj_eq, reverseMatrix_eq, hsymm]
  rfl

end RatFunc

end TauCeti.MatrixDifferenceSystem
