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

For an inner product space `E` over `𝕜`, the linear kernel `K(x, y) = ⟪x, y⟫` is the Gram matrix
of the identity, hence positive semidefinite (Mathlib's `Matrix.posSemidef_gram`). This file names
its Kolmogorov space `Matrix.PosSemidef.KolmogorovSpace`, the reproducing-kernel Hilbert space that
Mathlib's `RKHS.OfKernel` builds from it.

## Main definitions

* `TauCeti.LinearKernelSpace 𝕜 E`: the reproducing-kernel Hilbert space of the linear kernel on
  `E`.

## Main results

* `TauCeti.kernel_linearKernelSpace`: the kernel of `LinearKernelSpace 𝕜 E` is `⟪x, y⟫`.
-/

public section

namespace TauCeti

variable (𝕜 E : Type*) [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The reproducing-kernel Hilbert space of the linear kernel `⟪x, y⟫` on an inner product space
`E` over `𝕜`: the Kolmogorov space of the Gram matrix of the identity. -/
noncomputable abbrev LinearKernelSpace :=
  (Matrix.posSemidef_gram 𝕜 (id : E → E)).KolmogorovSpace

/-- The kernel of `LinearKernelSpace 𝕜 E` is the linear kernel. -/
theorem kernel_linearKernelSpace (x y : E) :
    RKHS.kernel (LinearKernelSpace 𝕜 E) x y 1 = inner 𝕜 x y := by
  let : Fact (positiveDefiniteKernelOperator (Matrix.gram 𝕜 (id : E → E))).PosSemidef :=
    ⟨posSemidef_positiveDefiniteKernelOperator (Matrix.posSemidef_gram 𝕜 id)⟩
  rw [RKHS.OfKernel.kernel_ofKernel]
  exact (positiveDefiniteKernelOperator_apply (Matrix.gram 𝕜 (id : E → E)) x y 1).trans
    (mul_one _)

end TauCeti
