/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# A basis of eigenvectors with positive real eigenvalues

The basis and the eigenvalues specify the coordinate action of a real endomorphism.
-/

public section

namespace Module.End

/-- A real eigenbasis of `F` with positive eigenvalues. -/
structure PositiveEigenbasis {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : Module.End ℝ V) (ι : Type*) where
  /-- The coordinate basis. -/
  b : Module.Basis ι ℝ V
  /-- The scale of each coordinate. -/
  eigenvalue : ι → ℝ
  /-- The scale is positive. -/
  eigenvalue_pos : ∀ i, 0 < eigenvalue i
  /-- The action scales each basis vector. -/
  apply_basis : ∀ i, F (b i) = eigenvalue i • b i

end Module.End
