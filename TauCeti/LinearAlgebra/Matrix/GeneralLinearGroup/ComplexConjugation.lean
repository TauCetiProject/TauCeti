/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Complex conjugation on the general linear group
-/

public section

open Matrix

open TauCeti

namespace Matrix.GeneralLinearGroup

/-- The nontrivial complex Galois automorphism acts on invertible matrices by
entrywise conjugation. -/
theorem glMapMulAut_conjAe_apply {n : Type*} [Fintype n] [DecidableEq n] (P : GL n ℂ) :
    glMapMulAut n ℂ Gal(ℂ/ℝ) Complex.conjAe P = GeneralLinearGroup.map (starRingEnd ℂ) P := by
  ext i j
  simp [AlgEquiv.smul_def]

end Matrix.GeneralLinearGroup
