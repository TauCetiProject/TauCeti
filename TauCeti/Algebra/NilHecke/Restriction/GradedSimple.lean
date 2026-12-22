/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.GradedSimple
public import TauCeti.RingTheory.GradedAlgebra.TensorProduct
import Mathlib.Algebra.Central.TensorProduct

/-!
# Symmetric augmentation on graded simple parabolic nilHecke modules

Give `NHₙ ⊗ NHₘ` the unsigned total grading. Every graded simple module is bounded below,
and the symmetric augmentation ideals of both blocks act by zero. Thus the central
characters relevant to graded simple parabolic modules are the augmentation characters.
These annihilation statements are the input for descending their actions to the tensor
product of the two coinvariant matrix algebras.

All statements hold over arbitrary commutative rings and include empty blocks.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2 and Proposition 3.11, for simple modules and parabolic restriction.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open MvPolynomial CategoryTheory
open scoped TensorProduct

universe u

variable {R : Type u} [CommRing R] {n m : ℕ}

variable (R n m) in
/-- The unsigned total-degree grading of the parabolic nilHecke algebra. -/
abbrev tensorProductGrading :
    InternalGrading R (NilHeckeAlgebra R n ⊗[R] NilHeckeAlgebra R m) ℤ :=
  (InternalGrading.ofDecomposition (gradedPiece R n)).tensorProduct
    (InternalGrading.ofDecomposition (gradedPiece R m))

/-- The tensor-product nilHecke grading is compatible with its ordinary multiplication. -/
instance : GradedAlgebra (tensorProductGrading R n m).piece :=
  tensorProductGradedAlgebra (gradedPiece R n) (gradedPiece R m)

/-- The parabolic nilHecke algebra is bounded below by the sum of the two crossing bounds. -/
theorem tensorProductGrading_piece_eq_bot_of_lt {j : ℤ}
    (hj : j < -2 * n.choose 2 + -2 * m.choose 2) :
    (tensorProductGrading R n m).piece j = ⊥ :=
  InternalGrading.tensorProduct_piece_eq_bot_of_lt _ _
    (fun _ hp ↦ by simpa only [InternalGrading.ofDecomposition_piece] using
      (gradedPiece_eq_bot_of_lt (R := R) (n := n) hp))
    (fun _ hp ↦ by simpa only [InternalGrading.ofDecomposition_piece] using
      (gradedPiece_eq_bot_of_lt (R := R) (n := m) hp)) hj

/-- Every graded simple parabolic nilHecke module is bounded below. -/
theorem exists_piece_eq_bot_of_lt_of_simple_tensorProduct
    (M : GradedModuleCat.{u} (tensorProductGrading R n m).piece) [Simple M] :
    ∃ c : ℤ, ∀ p < c, M.grading.piece p = ⊥ :=
  GradedModuleCat.exists_piece_eq_bot_of_lt_of_simple
    (fun _ hp ↦ tensorProductGrading_piece_eq_bot_of_lt hp) M

/-- Positive symmetric polynomials of the first block annihilate every graded simple
parabolic nilHecke module. -/
theorem polynomialMap_tmul_one_smul_eq_zero_of_simple
    (M : GradedModuleCat.{u} (tensorProductGrading R n m).piece) [Simple M]
    {s : MvPolynomial (Fin n) R} (hs : s.IsSymmetric) (hs₀ : constantCoeff s = 0) (y : M) :
    (polynomialMap R n s ⊗ₜ[R] (1 : NilHeckeAlgebra R m)) • y = 0 := by
  obtain ⟨c, hc⟩ := exists_piece_eq_bot_of_lt_of_simple_tensorProduct M
  simpa only [Algebra.TensorProduct.includeLeft_apply] using
    polynomialMap_smul_eq_zero_of_homogeneous hc
      Algebra.TensorProduct.includeLeft
      (LinearMap.isHomogeneous_def.mpr fun p a ha ↦ by
        simpa using InternalGrading.tmul_mem_tensorProduct_ofDecomposition
          (gradedPiece R n) (gradedPiece R m) ha
          (SetLike.one_mem_graded (gradedPiece R m)))
      (fun _ h ↦ Algebra.TensorProduct.includeLeft_map_center_le R _ _
        ⟨_, polynomialMap_mem_center h, rfl⟩) hs hs₀ y

/-- Positive symmetric polynomials of the second block annihilate every graded simple
parabolic nilHecke module. -/
theorem one_tmul_polynomialMap_smul_eq_zero_of_simple
    (M : GradedModuleCat.{u} (tensorProductGrading R n m).piece) [Simple M]
    {s : MvPolynomial (Fin m) R} (hs : s.IsSymmetric) (hs₀ : constantCoeff s = 0) (y : M) :
    ((1 : NilHeckeAlgebra R n) ⊗ₜ[R] polynomialMap R m s) • y = 0 := by
  obtain ⟨c, hc⟩ := exists_piece_eq_bot_of_lt_of_simple_tensorProduct M
  simpa only [Algebra.TensorProduct.includeRight_apply] using
    polynomialMap_smul_eq_zero_of_homogeneous hc
      Algebra.TensorProduct.includeRight
      (LinearMap.isHomogeneous_def.mpr fun p a ha ↦ by
        simpa using InternalGrading.tmul_mem_tensorProduct_ofDecomposition
          (gradedPiece R n) (gradedPiece R m)
          (SetLike.one_mem_graded (gradedPiece R n)) ha)
      (fun _ h ↦ Algebra.TensorProduct.includeRight_map_center_le R _ _
        ⟨_, polynomialMap_mem_center h, rfl⟩) hs hs₀ y

end TauCeti.NilHeckeAlgebra
