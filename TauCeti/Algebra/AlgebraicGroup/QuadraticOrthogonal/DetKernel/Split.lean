/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.DetKernel
public import TauCeti.LinearAlgebra.QuadraticForm.Split

/-!
# The points of `ker(det) ⊆ O(q_l)` for the standard split form

Let `q_l(x) = Σ_{2i < l} x_i x_{l-1-i}` be the standard split form on `Rˡ`
(`TauCeti.QuadraticForm.splitForm`) over a commutative ring `R`. Its base change to an `R`-algebra
`A` is the split form over `A`, so the points over `A` of the determinant-one subgroup scheme
`ker(det) ⊆ O(q_l)` (`TauCeti.QuadraticOrthogonal.detKernelGroupScheme`) are described by the form
over `A` alone.

## Main results

* `TauCeti.QuadraticOrthogonal.mem_detKernelPointsSubgroup_splitForm_iff`: the points of
  `ker(det) ⊆ O(q_l)` over `A` are the matrices of determinant one preserving `q_l` over `A`.
-/

public section

open Matrix
open TauCeti.QuadraticForm (splitForm)

namespace TauCeti.QuadraticOrthogonal

/-- A matrix lies in `ker(det) ⊆ O(q_l)` over an `R`-algebra `A` when it preserves `q_l` over `A`
and has determinant one. -/
theorem mem_detKernelPointsSubgroup_splitForm_iff {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {l : ℕ} (g : GL (Fin l) A) :
    g ∈ detKernelPointsSubgroup R l (splitForm R l) A ↔
      (∀ x, splitForm A l ((g : Matrix (Fin l) (Fin l) A) *ᵥ x) = splitForm A l x) ∧
        (g : Matrix (Fin l) (Fin l) A).det = 1 := by
  rw [mem_detKernelPointsSubgroup_iff, mem_pointsSubgroup_iff,
    QuadraticForm.baseChangeForm_splitForm]

end TauCeti.QuadraticOrthogonal
