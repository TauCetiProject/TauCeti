/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection

/-!
# The generic transvection

The transvection `xᵢⱼ(X)` with polynomial parameter is the generic point of the root subgroup
`c ↦ xᵢⱼ(c)`: evaluating its entries at `c` gives the entries of `xᵢⱼ(c)`
(`TauCeti.eval_transvection_X_apply`). This is how one shows that the action of a root subgroup
on a representation whose matrix entries are polynomial in the matrix entries is polynomial in
the parameter.
-/

public section

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Type*} [CommRing A]

/-- Evaluating the entries of the generic transvection `xᵢⱼ(X)` at `c` gives the entries of
`xᵢⱼ(c)`. -/
theorem eval_transvection_X_apply {i j : n} (hij : i ≠ j) (c : A) (a b : n) :
    (Matrix.transvection i j (Polynomial.X : Polynomial A) a b).eval c =
      (transvectionUnit hij c : Matrix n n A) a b := by
  have h := congrArg (fun g : GL n A ↦ (g : Matrix n n A) a b)
    (map_transvectionUnit (Polynomial.evalRingHom c) hij Polynomial.X)
  simp only [Matrix.GeneralLinearGroup.map_apply, Polynomial.coe_evalRingHom,
    Polynomial.eval_X] at h
  rwa [coe_transvectionUnit] at h

end TauCeti
