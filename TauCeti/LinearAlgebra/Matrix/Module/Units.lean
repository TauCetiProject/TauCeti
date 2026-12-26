/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.LinearAlgebra.Matrix.Module

/-!
# Invertible matrices acting on tuples of module elements

A unit of the matrix ring acts by a linear equivalence. The inverse acts by the
inverse unit, even when the coefficient module has no chosen basis.
-/

public section

open scoped Matrix.Module

namespace Matrix.Module

variable {ι R V : Type*} [Fintype ι] [DecidableEq ι]
  [CommRing R] [AddCommGroup V] [Module R V] (g : (Matrix ι ι R)ˣ)

/-- The linear automorphism of tuples induced by an invertible matrix. -/
def unitsSmulEquiv : (ι → V) ≃ₗ[R] (ι → V) :=
  DistribMulAction.toLinearEquiv R (ι → V) g

@[simp]
theorem unitsSmulEquiv_apply (v : ι → V) (i : ι) :
    unitsSmulEquiv g v i = ∑ j, g.val i j • v j :=
  (rfl)

@[simp]
theorem unitsSmulEquiv_symm_apply (v : ι → V) (i : ι) :
    (unitsSmulEquiv g).symm v i = ∑ j, (g⁻¹).val i j • v j :=
  (rfl)

end Matrix.Module
