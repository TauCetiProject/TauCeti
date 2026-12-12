/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic

/-!
# Dual submodules and the real Fourier character

A real bilinear form `B` pairs `x` and `y` by `exp(2πi B(x,y))`. The dual submodule of `M`
consists of the vectors whose pairing is trivial on `M`. This criterion detects the kernel
when descending the pairing to lattice quotients.
-/

public section

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A vector belongs to the dual submodule of `M` exactly when its Fourier pairing with
every element of `M` is trivial. -/
theorem mem_dualSubmodule_iff_forall_fourierChar_eq_one (B : LinearMap.BilinForm ℝ V)
    {M : Submodule ℤ V} {x : V} :
    x ∈ B.dualSubmodule M ↔ ∀ y ∈ M, Real.fourierChar (B x y) = 1 := by
  simp only [mem_dualSubmodule, Real.fourierChar_eq_one_iff, Submodule.mem_one,
    algebraMap_int_eq, Int.coe_castRingHom]
  simp only [eq_comm]

end LinearMap.BilinForm
