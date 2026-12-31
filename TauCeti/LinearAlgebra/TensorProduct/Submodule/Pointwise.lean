/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Scalar extension of pointwise translates of submodules

Let `A` be a commutative `R`-algebra, let `B` be an `R`-algebra, not necessarily commutative, and
let `p` be an `R`-submodule of `B`. Extension of scalars to `A` carries the translate `b p` by an
element `b` of `B` to the translate of `p.baseChange A` by `1 ⊗ b`
(`Submodule.baseChange_pointwise_smul`). The element `b` need not be a unit.
-/

public section

open scoped TensorProduct Pointwise

namespace Submodule

variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- Extension of scalars carries the translate `b p` of a submodule of an algebra by an element
`b` to the translate of `p.baseChange A` by `1 ⊗ b`. -/
theorem baseChange_pointwise_smul (p : Submodule R B) (b : B) :
    (b • p).baseChange A = ((1 : A) ⊗ₜ[R] b) • p.baseChange A := by
  -- Both translates are images under left multiplication maps, `x ↦ b * x` and
  -- `x ↦ (1 ⊗ b) * x`, and the first extends to the second.
  have hB : DistribSMul.toLinearMap R B b = Algebra.lmul R B b :=
    LinearMap.ext fun _ ↦ smul_eq_mul _ _
  have hAB : DistribSMul.toLinearMap A (A ⊗[R] B) ((1 : A) ⊗ₜ[R] b) =
      Algebra.lmul A (A ⊗[R] B) (1 ⊗ₜ b) :=
    LinearMap.ext fun _ ↦ smul_eq_mul _ _
  rw [pointwise_smul_def, pointwise_smul_def, baseChange_map, hB, hAB, Algebra.baseChange_lmul]

end Submodule
