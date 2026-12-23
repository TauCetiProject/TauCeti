/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Grading
public import TauCeti.RingTheory.GradedAlgebra.Coarsen

/-!
# Integer grading of a relative quadratic algebra

Extending tensor length along the inclusion of the natural numbers in the integers
preserves the natural length pieces and assigns the zero submodule to negative degrees.
-/

public noncomputable section

namespace TauCeti.RelativeQuadraticAlgebra

open InternalGrading

variable {k S V : Type*} [CommRing k] [Ring S] [Algebra k S]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]
  (R : Relations k S V)

/-- Tensor length viewed as an integer grading on a relative quadratic algebra. -/
abbrev integerLengthGrading : InternalGrading k (RelativeQuadraticAlgebra R) ℤ :=
  ofDecomposition (coarsenGrading (lengthPiece R) (Nat.castAddMonoidHom ℤ))

@[simp]
theorem integerLengthGrading_piece_natCast (n : ℕ) :
    (integerLengthGrading R).piece (n : ℤ) = lengthPiece R n := by
  rw [integerLengthGrading, ofDecomposition_piece]
  exact coarsenGrading_apply_of_injective _ (f := Nat.castAddMonoidHom ℤ) Int.ofNat_injective n

@[simp]
theorem integerLengthGrading_piece_zero :
    (integerLengthGrading R).piece 0 = lengthPiece R 0 :=
  integerLengthGrading_piece_natCast R 0

@[simp]
theorem integerLengthGrading_piece_one :
    (integerLengthGrading R).piece 1 = lengthPiece R 1 :=
  integerLengthGrading_piece_natCast R 1

@[simp]
theorem integerLengthGrading_piece_ofNat (n : ℕ) [n.AtLeastTwo] :
    (integerLengthGrading R).piece (ofNat(n) : ℤ) = lengthPiece R ofNat(n) := by
  rw [← Nat.cast_ofNat, integerLengthGrading_piece_natCast]

/-- An integer length outside the natural numbers has zero component. -/
theorem integerLengthGrading_piece_eq_bot_of_neg {p : ℤ} (hp : p < 0) :
    (integerLengthGrading R).piece p = ⊥ := by
  rw [integerLengthGrading, ofDecomposition_piece]
  apply eq_bot_iff.mpr
  refine coarsenGrading_le_iff.mpr fun n hn ↦ ?_
  exact (hp.not_ge (hn ▸ Int.natCast_nonneg n)).elim

end TauCeti.RelativeQuadraticAlgebra
