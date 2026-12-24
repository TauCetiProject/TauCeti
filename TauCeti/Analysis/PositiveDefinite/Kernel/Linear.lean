/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

/-!
# The reproducing-kernel Hilbert space of the linear kernel

For a real inner product space `E`, the linear kernel `K(x, y) = ⟪x, y⟫` is the Gram matrix of
the identity, hence positive semidefinite (Mathlib's `Matrix.posSemidef_gram`). This file records
that fact as an instance and names the reproducing-kernel Hilbert space that Mathlib's
`RKHS.OfKernel` builds from it.

## Main definitions

* `TauCeti.LinearKernelSpace E`: the reproducing-kernel Hilbert space of the linear kernel on `E`.

## Main results

* `TauCeti.kernel_linearKernelSpace`: the kernel of `LinearKernelSpace E` is `⟪x, y⟫`.
-/

public section

namespace TauCeti

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The linear kernel `⟪x, y⟫`, the Gram matrix of the identity, is positive semidefinite. -/
instance : Fact (positiveDefiniteKernelOperator fun x y : E ↦ inner ℝ x y).PosSemidef :=
  ⟨posSemidef_positiveDefiniteKernelOperator (Matrix.posSemidef_gram ℝ (id : E → E))⟩

/-- The reproducing-kernel Hilbert space of the linear kernel `⟪x, y⟫` on a real inner product
space `E`, built by Mathlib's `RKHS.OfKernel`. -/
noncomputable abbrev LinearKernelSpace :=
  RKHS.OfKernel (positiveDefiniteKernelOperator fun x y : E ↦ inner ℝ x y)

/-- The kernel of `LinearKernelSpace E` is the linear kernel. -/
theorem kernel_linearKernelSpace (x y : E) :
    RKHS.kernel (LinearKernelSpace E) x y 1 = inner ℝ x y := by
  rw [RKHS.OfKernel.kernel_ofKernel]
  simp

end TauCeti
