/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Cartan.BaseChange
public import TauCeti.FieldTheory.FunctionField.Place.Completion.FrameApproximation

/-!
# A common rational frame for completed lattices

At finitely many distinct places, prescribe invertible matrices in the completed
fields. A single rational matrix generates all the given column lattices after
completion. Its entries can simultaneously approximate the local frames to any
requested orders. In particular its signed Smith exponents at each marked place
are those of the prescribed frame. No condition is imposed at the other places.
-/

public section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti.Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
  {ι : Type*} [Finite ι] {P : ι → Place k F} (hP : Function.Injective P)

include hP

/-- A single rational frame realizes the prescribed completed column lattices.
At each marked place its Smith type over the original DVR agrees with the completed type. -/
theorem exists_forall_coefficientLattice_and_cartanExponents_eq
    {n : ℕ} (g : ∀ i, GL (Fin n) (P i).Completion) (b : ι → ℤ) :
    ∃ A : GL (Fin n) F, ∀ i,
      (∀ j l, (g i).val j l - (P i).completionEmbedding (A.val j l) ∈
        (P i).completionPlace.filtration (b i)) ∧
      coefficientLattice (R := (P i).completionPlace.integers)
        (GeneralLinearGroup.map (P i).completionEmbedding A) = coefficientLattice (g i) ∧
      A.cartanExponents (P i).integers = (g i).cartanExponents (P i).completionPlace.integers := by
  obtain ⟨A, hA⟩ := exists_forall_coefficientLattice_completionEmbedding_eq hP g b
  refine ⟨A, fun i ↦ ⟨(hA i).1, (hA i).2, ?_⟩⟩
  obtain ⟨u, hu⟩ := coefficientLattice_eq_coefficientLattice_iff.mp (hA i).2.symm
  rw [← (P i).cartanExponents_completionEmbedding A, inv_mul_eq_iff_eq_mul.mp hu.symm,
    cartanExponents_mul_map_right]

end TauCeti.Place
