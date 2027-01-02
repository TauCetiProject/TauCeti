/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.Dimension.Domain
import TauCeti.LinearAlgebra.Complex.Finrank

/-!
# Dimensions of Hamilton modules

A left Hamilton module has real dimension four times its dimension over the Hamilton quaternions.
Thus a complex vector space that is real-linearly isomorphic to it has twice its dimension.
-/

public section

open Quaternion

/-- A complex vector space that is real-linearly isomorphic to a Hamilton module has twice its
dimension. If the dimensions are infinite, both sides are zero. -/
theorem LinearEquiv.finrank_complex_eq_two_mul_finrank_quaternion {V W : Type*} [AddCommGroup V]
    [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V] [AddCommGroup W] [Module ℝ W] [Module ℍ W]
    [IsScalarTower ℝ ℍ W] (e : V ≃ₗ[ℝ] W) :
    Module.finrank ℂ V = 2 * Module.finrank ℍ W := by
  have h := TauCeti.finrank_real_eq_two_mul_finrank_complex (V := V)
  rw [e.finrank_eq, ← Module.finrank_mul_finrank ℝ ℍ W, Quaternion.finrank_eq_four] at h
  omega
