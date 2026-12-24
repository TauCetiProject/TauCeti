/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Dynamics.RationalMap.BaseChange

/-!
# Base change of the squaring map

Extending the squaring map from `ℚ` to an algebraic closure allows evaluation at a square root
of `-1`, sending that projective point to `[-1 : 1]`.
-/

open Polynomial (X)
open TauCeti.RationalMap
open scoped LinearAlgebra.Projectivization Polynomial

example : ∃ (i : AlgebraicClosure ℚ), i ^ 2 = -1 ∧
    toEnd (map (algebraMap ℚ (AlgebraicClosure ℚ)) (ofPolynomial (X ^ 2 : ℚ[X])))
      (Projectivization.mk (AlgebraicClosure ℚ) ![i, 1] (by simp)) =
      Projectivization.mk (AlgebraicClosure ℚ) ![-1, 1] (by simp) := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) zero_lt_two
  refine ⟨i, hi, ?_⟩
  rw [map_ofPolynomial, Polynomial.map_pow, Polynomial.map_X, toEnd_ofPolynomial_mk]
  simp [hi]
