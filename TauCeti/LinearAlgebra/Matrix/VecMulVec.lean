/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Sums of rank-one matrices

The action of a finite sum of outer products on a vector is a linear combination of their
left factors.
-/

public section

namespace Matrix

/-- A sum of outer products acts on a vector as a linear combination of its left factors. -/
theorem sum_vecMulVec_mulVec {ι m n R : Type*} [Fintype ι] [Fintype n] [CommSemiring R]
    (w : ι → m → R) (v : ι → n → R) (u : n → R) :
    (∑ i, vecMulVec (w i) (v i)) *ᵥ u = ∑ i, (v i ⬝ᵥ u) • w i := by
  ext p
  simp only [mulVec, dotProduct, Matrix.sum_apply, vecMulVec_apply, Finset.sum_mul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ac_rfl

end Matrix
