/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Retract
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Comodule
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.MatrixCoefficient
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.LinearlyReductive.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Finite.LinearlyReductive

/-!
# Tensor powers of the standard representation generate the representations of `SLₙ`

Let `V` be the standard representation of `SLₙ` over a commutative ring. The matrix coefficients of
`V` are spanned by the entries of the generic matrix, which generate the coordinate algebra. So the
matrix coefficients of the tensor powers `V^⊗m` span the coordinate algebra, and over a field every
finite-dimensional representation of `SLₙ` is a quotient of a subrepresentation of a finite direct
sum of tensor powers of `V`.

Over a field of characteristic zero every representation is completely reducible, so every
finite-dimensional representation is a direct summand of such a sum. In characteristic `2` this
fails for `SL₂` and the binary forms of degree `2`: they are indecomposable of dimension `3`, and
the indecomposable direct summand of highest weight `2` of the tensor powers of `V` is `V ⊗ V`.

For `GLₙ` the powers of the determinant are needed as well, see
`TauCeti.GeneralLinear.exists_retract_tensorPowDet`.

## Main results

* `TauCeti.SpecialLinear.iSup_matrixCoefficientSubmodule_tensorPow`: the matrix coefficients of the
  tensor powers of `V` span the coordinate algebra, over every commutative ring.
* `TauCeti.SpecialLinear.exists_mono_epi_tensorPow`: over a field, every finite-dimensional
  representation is a quotient of a subrepresentation of a finite direct sum of tensor powers of
  `V`.
* `TauCeti.SpecialLinear.exists_retract_tensorPow`: in characteristic zero, it is a direct summand
  of such a sum.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §3.5.
-/

public section

open CategoryTheory MonoidalCategory Limits

namespace TauCeti.SpecialLinear

universe u

attribute [local instance] standardComodule

section CommRing

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The matrix coefficients of the standard representation of `SLₙ` generate the coordinate
algebra, over every commutative ring. -/
theorem matrixCoefficientSubalgebra_standard :
    Comodule.matrixCoefficientSubalgebra (R := R) (C := coordinateHopfAlgebra R n)
      (M := Fin n → R) = ⊤ := by
  have h (i j : Fin n) : (GeneralLinear.genericMatrix R n).map (coordinateMap R n).hom i j ∈
      Comodule.matrixCoefficientSubalgebra (R := R) (C := coordinateHopfAlgebra R n)
        (M := Fin n → R) := by
    rw [← coefficientMatrix_basisFun, Comodule.coefficientMatrix_apply]
    exact Comodule.matrixCoefficient_mem_subalgebra _ _
  rw [eq_top_iff, ← adjoin_range_map_genericMatrix R n, Algebra.adjoin_le_iff]
  rintro _ ⟨ij, rfl⟩
  exact h ij.1 ij.2

/-- **The matrix coefficients of the tensor powers of the standard representation span the
coordinate algebra of `SLₙ`**, over every commutative ring. -/
theorem iSup_matrixCoefficientSubmodule_tensorPow :
    ⨆ m : ℕ, Comodule.matrixCoefficientSubmodule (R := R) (C := coordinateHopfAlgebra R n)
      (M := ↥(tensorPow (FGComoduleCat.of (R := R) (C := coordinateHopfAlgebra R n)
        (Fin n → R)) m)) = ⊤ := by
  -- The carrier of `FGComoduleCat.of (Fin n → R)` is `Fin n → R`, by definition.
  have : Module.Projective R ↥(FGComoduleCat.of (R := R) (C := coordinateHopfAlgebra R n)
      (Fin n → R)) := inferInstanceAs (Module.Projective R (Fin n → R))
  rw [FGComoduleCat.iSup_matrixCoefficientSubmodule_tensorPow, Algebra.toSubmodule_eq_top]
  exact matrixCoefficientSubalgebra_standard R n

end CommRing

section Field

variable (K : Type u) [Field K] (n : ℕ)

/-- **Every finite-dimensional representation of `SLₙ` is a quotient of a subrepresentation of a
finite direct sum of tensor powers of the standard representation**, over every field. -/
theorem exists_mono_epi_tensorPow (M : FGComoduleCat.{u, u, u} K (coordinateHopfAlgebra K n)) :
    ∃ (ι : Type) (_ : Finite ι) (g : ι → ℕ)
      (Z : FGComoduleCat.{u, u, u} K (coordinateHopfAlgebra K n))
      (i : Z ⟶ ⨁ fun j ↦ tensorPow (FGComoduleCat.of (Fin n → K)) (g j)) (p : Z ⟶ M),
      Mono i ∧ Epi p :=
  FGComoduleCat.matrixCoefficientSubmodule_le_iSup_iff_exists_mono_epi.mp
    (le_top.trans_eq (iSup_matrixCoefficientSubmodule_tensorPow K n).symm)

/-- **In characteristic zero, every finite-dimensional representation of `SLₙ` is a direct summand
of a finite direct sum of tensor powers of the standard representation.** -/
theorem exists_retract_tensorPow [CharZero K]
    (M : FGComoduleCat.{u, u, u} K (coordinateHopfAlgebra K n)) :
    ∃ (ι : Type) (_ : Finite ι) (g : ι → ℕ),
      Nonempty (Retract M (⨁ fun j ↦ tensorPow (FGComoduleCat.of (Fin n → K)) (g j))) :=
  ((linearlyReductiveCommHopfAlgProperty_iff K _).1
      (linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra K n)
    ).matrixCoefficientSubmodule_le_iSup_iff_exists_retract.mp
      (le_top.trans_eq (iSup_matrixCoefficientSubmodule_tensorPow K n).symm)

end Field

end TauCeti.SpecialLinear
