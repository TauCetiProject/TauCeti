/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Ring

/-!
# The reversed characteristic polynomial of a scalar multiple

The reverse `det(1 - X f)` of the characteristic polynomial of an endomorphism `f` satisfies
`det(1 - X (c f)) = det(1 - (c X) f)`: scaling `f` by `c` substitutes `c X` for `X`.

## Main results

* `Matrix.charpolyRev_smul`: the statement for matrices.
* `LinearMap.reverse_charpoly_smul`: the statement for endomorphisms of finite free modules.
-/

public section

open Polynomial

/-- `det(1 - X (c A)) = det(1 - (c X) A)`. -/
theorem Matrix.charpolyRev_smul {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] (c : R)
    (A : Matrix n n R) : (c • A).charpolyRev = A.charpolyRev.comp (C c * X) := by
  rw [charpolyRev, charpolyRev, ← coe_compRingHom_apply, RingHom.map_det]
  congr 1
  ext1 i j
  rcases eq_or_ne i j with rfl | h
  · simp
    ring
  · simp [h]
    ring

/-- The reversed characteristic polynomial of `c • f` is that of `f` evaluated at `c X`. -/
theorem LinearMap.reverse_charpoly_smul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (c : R) (f : Module.End R M) :
    (c • f).charpoly.reverse = f.charpoly.reverse.comp (C c * X) := by
  classical
  let b := Module.Free.chooseBasis R M
  rw [← charpoly_toMatrix _ b, ← charpoly_toMatrix f b, Matrix.reverse_charpoly,
    Matrix.reverse_charpoly, map_smul, Matrix.charpolyRev_smul]
