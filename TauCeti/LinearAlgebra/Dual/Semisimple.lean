/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Semisimple
import TauCeti.LinearAlgebra.Dual.Exp

/-!
# Transposes of semisimple endomorphisms

Transposition commutes with evaluating polynomials at an endomorphism, so an endomorphism of a
finite-dimensional vector space and its transpose are annihilated by the same polynomials. Hence
the transpose of a semisimple endomorphism is semisimple.

## Main results

* `Module.End.aeval_dualMap`: `p(fᵀ) = p(f)ᵀ`.
* `Module.End.IsSemisimple.dualMap`: the transpose of a semisimple endomorphism is semisimple.
-/

public section

open Polynomial

namespace Module.End

/-- Applying a polynomial commutes with transposition. -/
theorem aeval_dualMap {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] (f : End R M)
    (p : R[X]) : aeval f.dualMap p = (aeval f p).dualMap := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    ext φ v
    simp
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, ← LinearMap.dualMap_pow]
    ext φ v
    simp

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The transpose of a semisimple endomorphism is semisimple. -/
theorem IsSemisimple.dualMap {f : End K V} (hf : f.IsSemisimple) :
    IsSemisimple (R := K) (M := Module.Dual K V) f.dualMap :=
  isSemisimple_of_squarefree_aeval_eq_zero hf.minpoly_squarefree
    (by rw [aeval_dualMap, minpoly.aeval]; ext φ v; simp)

end Module.End
