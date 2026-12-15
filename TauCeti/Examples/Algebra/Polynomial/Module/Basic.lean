/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.ZMod.Basic
import TauCeti.Algebra.Polynomial.Module.Basic

/-!
# Coefficients of polynomial modules: checks

Over `ℤ`, the module `ℤ/2` is killed by `2`. The polynomial `2q + 1` has degree one, but its
coefficient `2` in degree one kills the element `q` of the polynomial module of `ℤ/2`. So the top
coefficient formula puts the top coefficient of `(2q + 1) • q` in degree `0 + 1`, not `1 + 1`.
-/

public section

open Polynomial PolynomialModule

/-- The top coefficient formula looks past the coefficient `2` of `2q + 1`, which kills the
polynomial module of `ℤ/2`: the coefficient of `(2q + 1) • q` in degree `0 + 1` is `1`. -/
example : ((C 2 * X + C 1 : ℤ[X]) • single ℤ 1 (1 : ZMod 2)).coeff 1 = 1 := by
  have h := coeff_smul_add_of_forall_lt (f := (C 2 * X + C 1 : ℤ[X]))
    (x := single ℤ 1 (1 : ZMod 2)) (l := 0) (d := 1) ?_ ?_
  · rw [zero_add] at h
    rw [h]
    simp
  · intro i hi
    rcases i with _ | _ | i
    · exact absurd hi (lt_irrefl 0)
    · have h2 : (C 2 * X + C 1 : ℤ[X]).coeff 1 = 2 := by simp [coeff_one]
      -- `2` kills `ZMod 2`.
      have h2z : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
      simp only [zero_add, h2, ← single_smul, h2z, single_zero]
    · simp [coeff_X, coeff_one]
  · intro j hj
    simp [hj.ne]

/-- In degree `1 + 1` the coefficient of `(2q + 1) • q` is `0`. -/
example : ((C 2 * X + C 1 : ℤ[X]) • single ℤ 1 (1 : ZMod 2)).coeff 2 = 0 := by
  simpa [coeff_one] using (by decide : (2 : ZMod 2) = 0)
