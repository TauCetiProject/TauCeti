/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Quaternion
import TauCeti.Algebra.Central.Quaternion
import TauCeti.RingTheory.PolynomialIdentity.Azumaya

/-!
# Standard identities of the quaternions

The real quaternions are a central simple algebra of degree two, so they satisfy the standard
polynomial `S₄`. They do not satisfy `S₃`, whose value at `i, j, k` is `-6`.
-/

open FreeAlgebra TauCeti
open scoped Quaternion

example : (standardPolynomial ℝ 4).IsPolynomialIdentity ℍ[ℝ] := by
  have hdeg : Algebra.deg ℝ ℍ[ℝ] = 2 :=
    Algebra.deg_eq_of_finrank_eq_sq (by rw [Quaternion.finrank_eq_four]; norm_num)
  have h := isPolynomialIdentity_standardPolynomial_two_mul_deg ℝ ℍ[ℝ]
  rwa [hdeg] at h

example : ¬ (standardPolynomial ℝ 3).IsPolynomialIdentity ℍ[ℝ] := fun h ↦ by
  have h3 := h.lift_eq_zero ![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
  have hre := congrArg QuaternionAlgebra.re h3
  norm_num [lift_standardPolynomial_succ, Fin.sum_univ_succ, standardPolynomial_two,
    Fin.succAbove] at hre
