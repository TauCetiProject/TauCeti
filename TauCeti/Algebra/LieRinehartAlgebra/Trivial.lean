/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.LieRinehartAlgebra.Defs

/-!
# Lie algebras as Lie–Rinehart algebras with zero anchor

A Lie algebra `L` over a commutative ring `A` that acts trivially on `A` is a Lie–Rinehart ring
over `A`: the anchor is zero, and the Leibniz rules say that the bracket of `L` is `A`-bilinear. If
`A` is an algebra over `R`, then `(A, L)` is a Lie–Rinehart algebra over `R`. For `A = R` this
makes the results on Lie–Rinehart algebras available for Lie algebras over `R`.

The trivial action is expressed by `LieModule.IsTrivial L A`, as in Mathlib. The zero action itself
is `LieRingModule.trivial L A`. It is not an instance, since `L` may act on `A` in another way.
Mathlib's `TrivialLieModule` puts the zero action on a copy of a module instead, which does not
apply here: `L` has to act on the ring `A` itself.
-/

public section

/-- The zero action of a Lie ring `L` on an additive group `M`. -/
abbrev LieRingModule.trivial (L M : Type*) [LieRing L] [AddCommGroup M] : LieRingModule L M where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  leibniz_lie _ _ _ := (add_zero 0).symm

/-- The zero action is trivial. -/
instance LieRingModule.isTrivial_trivial (L M : Type*) [LieRing L] [AddCommGroup M] :
    letI := LieRingModule.trivial L M
    LieModule.IsTrivial L M :=
  letI := LieRingModule.trivial L M
  ⟨fun _ _ ↦ rfl⟩

variable {R A L : Type*} [CommRing A] [LieRing L] [LieAlgebra A L] [LieRingModule L A]
  [LieModule.IsTrivial L A]

/-- A Lie algebra over `A` with the zero action on `A` is a Lie–Rinehart ring. -/
instance LieModule.IsTrivial.lieRinehartRing : LieRinehartRing A L where
  lie_smul_eq_mul' _ _ _ := by simp [trivial_lie_zero]
  leibniz_mul_right' _ _ _ := by simp [trivial_lie_zero]
  leibniz_smul_right' _ _ _ := by simp [trivial_lie_zero]

/-- A Lie algebra over an `R`-algebra `A` with the zero action on `A` is a Lie–Rinehart algebra
over `R`. -/
instance LieModule.IsTrivial.lieRinehartAlgebra [CommRing R] [Algebra R A] [LieAlgebra R L]
    [IsScalarTower R A L] : LieRinehartAlgebra R A L where
  smul_lie _ _ _ := by simp [trivial_lie_zero]
  lie_smul _ _ _ := by simp [trivial_lie_zero]
