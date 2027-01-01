/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finiteness of nonunital subalgebras

Noetherianity descends to subalgebras through their underlying submodules.
This gives finite generation in particular for subalgebras of finite-dimensional algebras.
-/

public section

/-- A nonunital subalgebra of a Noetherian module is Noetherian, hence finitely generated. -/
instance NonUnitalSubalgebra.instIsNoetherian {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [IsNoetherian R A]
    (S : NonUnitalSubalgebra R A) : IsNoetherian R S :=
  isNoetherian_of_linearEquiv S.toSubmoduleEquiv
