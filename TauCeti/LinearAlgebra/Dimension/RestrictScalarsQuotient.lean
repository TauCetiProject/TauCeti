/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Quotient dimensions after restriction of scalars

A free ambient module and a free submodule over a finite algebra give the ground-field
dimension of their quotient, even when the algebra is a product of fields.
-/

public section

open Module

namespace TauCeti

/-- If the ambient module and its submodule have finite bases over an algebra,
the quotient has ground-field dimension equal to the difference of the two basis sizes
times the ground-field dimension of the algebra. -/
theorem finrank_quotient_restrictScalars_of_equiv_pi
    {K E M : Type*} [Field K] [CommRing E] [Algebra K E] [Module.Finite K E]
    [AddCommGroup M] [Module K M] [Module E M] [IsScalarTower K E M]
    {n m : ℕ} (e : M ≃ₗ[E] (Fin n → E)) {W : Submodule E M}
    (f : W ≃ₗ[E] (Fin m → E)) :
    finrank K (M ⧸ W.restrictScalars K) = (n - m) * finrank K E := by
  have := Module.Finite.equiv (e.symm.restrictScalars K)
  rw [Submodule.finrank_quotient (R := K) (W.restrictScalars K),
    ((W.restrictScalarsEquiv K).trans f).restrictScalars K |>.finrank_eq,
    (e.restrictScalars K).finrank_eq, finrank_pi_fintype, finrank_pi_fintype]
  simp [Nat.sub_mul]

end TauCeti
