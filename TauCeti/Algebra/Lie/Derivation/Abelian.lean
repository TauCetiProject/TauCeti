/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Derivation.Basic

/-!
# Derivations of an abelian Lie algebra

On an abelian Lie algebra both sides of the Leibniz rule vanish, so every linear endomorphism is a
Lie derivation. This is how twisting maps of semidirect sums over an abelian Lie algebra are built
from linear actions.

## Main declarations

* `LieDerivation.ofIsLieAbelian`: a linear endomorphism of an abelian Lie algebra, as a Lie
  derivation.
-/

public section

namespace LieDerivation

variable {R K : Type*} [CommRing R] [LieRing K] [LieAlgebra R K] [IsLieAbelian K]

/-- On an abelian Lie algebra every linear endomorphism is a Lie derivation: both sides of the
Leibniz rule vanish. -/
def ofIsLieAbelian (f : K →ₗ[R] K) : LieDerivation R K K where
  toLinearMap := f
  leibniz' a b := by simp only [trivial_lie_zero, map_zero, sub_self]

/-- The derivation attached to a linear endomorphism of an abelian Lie algebra is that
endomorphism. -/
@[simp]
theorem ofIsLieAbelian_apply (f : K →ₗ[R] K) (x : K) : ofIsLieAbelian f x = f x :=
  (rfl)

end LieDerivation
