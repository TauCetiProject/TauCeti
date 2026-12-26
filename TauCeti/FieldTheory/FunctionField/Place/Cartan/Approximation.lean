/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Cartan.BaseChange
public import TauCeti.FieldTheory.FunctionField.Place.Completion.FrameApproximation
import TauCeti.LinearAlgebra.Matrix.Range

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
theorem exists_forall_span_col_and_cartanExponents_eq
    {n : ℕ} (g : ∀ i, GL (Fin n) (P i).Completion) (b : ι → ℤ) :
    ∃ A : GL (Fin n) F, ∀ i,
      (∀ j l, (g i).val j l - (P i).completionEmbedding (A.val j l) ∈
        (P i).completionPlace.filtration (b i)) ∧
      Submodule.span (P i).completionPlace.integers
        (Set.range (A.val.map (P i).completionEmbedding).col) =
        Submodule.span (P i).completionPlace.integers (Set.range (g i).val.col) ∧
      A.cartanExponents (P i).integers = (g i).cartanExponents (P i).completionPlace.integers := by
  obtain ⟨A, hA⟩ := exists_forall_completionEmbedding_eq_mul_map hP g b
  refine ⟨A, fun i ↦ ⟨(hA i).1, ?_⟩⟩
  obtain ⟨u, hu⟩ := (hA i).2
  constructor
  · have he := congrArg Units.val hu
    simp only [Units.val_mul, val_map_apply, RingHom.coe_coe] at he
    rw [he, Matrix.span_col_mul_map_algebraMap]
  · rw [← (P i).cartanExponents_completionEmbedding A, hu, cartanExponents_mul_map_right]

end TauCeti.Place
