/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Comodule
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.MatrixCoefficient
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ScalarExtension.BaseChange
public import TauCeti.CategoryTheory.Monoidal.TensorPow.RetractHull
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.LinearlyReductive.Basic
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.TensorGeneration

/-!
# Tensor powers of the standard representation generate the representations of `SLₙ`

Let `V` be the standard representation of `SLₙ` over a commutative ring. The matrix coefficients of
`V` are spanned by the entries of the generic matrix, which generate the coordinate algebra. So the
matrix coefficients of the tensor powers `V^⊗m` span the coordinate algebra, and over a field every
finite-dimensional representation of `SLₙ` is a quotient of a subrepresentation of a finite direct
sum of tensor powers of `V`.

Over a field of characteristic zero every representation is completely reducible, so every
finite-dimensional representation is a direct summand of such a sum. The same holds over every
commutative algebra `A` over the field, for the representations on finite projective `A`-modules and
the tensor powers of `A ⊗ V`. In characteristic `2` this fails for `SL₂` and the binary forms of
degree `2`: they are indecomposable of dimension `3`, and the indecomposable direct summand of
highest weight `2` of the tensor powers of `V` is `V ⊗ V`.

For `GLₙ` the powers of the determinant are needed as well, see
`TauCeti.GeneralLinear.exists_retract_tensorPowDet`.

## Main results

* `TauCeti.SpecialLinear.iSup_matrixCoefficientSubmodule_tensorPow`: the matrix coefficients of the
  tensor powers of `V` span the coordinate algebra, over every commutative ring.
* `TauCeti.SpecialLinear.exists_mono_epi_tensorPow`: over a field, every finite-dimensional
  representation is a quotient of a subrepresentation of a finite direct sum of tensor powers of
  `V`.
* `TauCeti.SpecialLinear.tensorPowRetractHull_eq_top`: in characteristic zero, every
  finite-dimensional representation is a direct summand of such a sum, that is, it lies in
  `TauCeti.tensorPowRetractHull V`.
* `TauCeti.SpecialLinear.tensorPowRetractHull_baseChange_standard`: the same over a commutative
  algebra over a field of characteristic zero, for the representations on finite projective modules.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §3.5.
-/

public section

open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct

namespace TauCeti.SpecialLinear

universe u

attribute [local instance] standardComodule

section CommRing

variable (R : Type u) [CommRing R] (n : ℕ)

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
theorem tensorPowRetractHull_eq_top [CharZero K] :
    tensorPowRetractHull (FGComoduleCat.of (R := K) (C := coordinateHopfAlgebra K n) (Fin n → K)) =
      ⊤ :=
  ((linearlyReductiveCommHopfAlgProperty_iff K _).mp
    (linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra K n)).tensorPowRetractHull_eq_top
      (matrixCoefficientSubalgebra_standard K n)

/-- **Tensor powers of the standard representation generate over every coefficient algebra.** Let
`A` be a commutative algebra over a field `K` of characteristic zero, in the universe of `K`. The
representations of `SLₙ` over `A` on finite projective modules are the retracts of finite sums of
tensor powers of `A ⊗[K] V`, for the standard representation `V`. -/
theorem tensorPowRetractHull_baseChange_standard [CharZero K] (A : Type u) [CommRing A]
    [Algebra K A] :
    tensorPowRetractHull ((FGComoduleCat.baseChange K (coordinateHopfAlgebra K n) A).obj
        (FGComoduleCat.of (R := K) (C := coordinateHopfAlgebra K n) (Fin n → K))) =
      FGComoduleCat.isProjective A (A ⊗[K] coordinateHopfAlgebra K n) := by
  -- The carrier of `FGComoduleCat.of (Fin n → K)` is `Fin n → K`, by definition.
  have hV : Comodule.matrixCoefficientSubalgebra (R := K) (C := coordinateHopfAlgebra K n)
      (M := FGComoduleCat.of (R := K) (C := coordinateHopfAlgebra K n) (Fin n → K)) = ⊤ :=
    matrixCoefficientSubalgebra_standard K n
  have h := (linearlyReductiveCommHopfAlgProperty_iff K _).mp
    (linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra K n)
  exact h.tensorPowRetractHull_baseChange_obj hV A

end Field

end TauCeti.SpecialLinear
