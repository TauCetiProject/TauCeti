/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-
The trace criterion adapts stage 12 of the unpublished
`DGAInfinity-11.1-remaining-milestones` formalisation by The Tau Ceti contributors.
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Dual.Basic
import Mathlib.Algebra.BigOperators.Pi

/-!
# Quadratic orthogonality over a finite product ring

For a bimodule over a finite product of copies of a commutative ring, the coordinate
sum of the ordered pairing detects orthogonality to a relation subbimodule. Stability
under right coordinate idempotents recovers each coordinate separately. This gives
the scalar trace criterion used to compare relative and quiver quadratic duals,
without requiring a basis, finite generation, or projectivity of the bimodule.
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct TauCeti.BimoduleRightDual

namespace TauCeti.RelativeQuadraticAlgebra

variable (k I M : Type*) [CommRing k] [Fintype I]
  [AddCommGroup M] [Module k M] [Module (I → k) M] [Module (I → k)ᵐᵒᵖ M]
  [IsScalarTower k (I → k) M] [IsScalarTower k (I → k)ᵐᵒᵖ M]
  [SMulCommClass (I → k) (I → k)ᵐᵒᵖ M]

local notation "S" => I → k
local notation "D" => BimoduleRightDual S M
local notation "T" => BalancedTensorProduct k S M M
local notation "U" => BalancedTensorProduct k S D D
local notation "pair" => BimoduleRightDual.tensorBimoduleMap k S M M

/-- The left coordinate action is on the first tensor factor. -/
local instance traceLeftTensorModule : Module S T := BalancedTensorProduct.leftModule S
/-- The right coordinate action is on the second tensor factor. -/
local instance traceRightTensorModule : Module Sᵐᵒᵖ T := BalancedTensorProduct.rightModule Sᵐᵒᵖ

attribute [local instance 100] BalancedTensorProduct.leftIsScalarTower
  BalancedTensorProduct.rightIsScalarTower
  BalancedTensorProduct.outerSMulCommClass

/-- Orthogonality to a relation subbimodule over a finite product ring is equivalent
to vanishing of the coordinate sum of the ordered pairing on every relation. -/
theorem mem_orthogonal_iff_trace (R : Relations k S M) (z : U) :
    z ∈ orthogonal R ↔ ∀ r ∈ R, ∑ i : I, pair z r i = 0 := by
  classical
  rw [mem_orthogonal_iff]
  constructor
  · intro h r hr
    simp [h r hr]
  · intro h r hr
    funext i
    let ε : S := Pi.single i 1
    have hh : op ε • r ∈ R := by
      simpa only [TensorProduct.Algebra.smul_def, one_smul] using
        R.smul_mem ((1 : S) ⊗ₜ[k] op ε) hr
    have hz := h _ hh
    rw [(pair z).map_smul] at hz
    simpa [MulOpposite.smul_eq_mul_unop, ε, Pi.mul_apply, Pi.single_apply] using hz

end TauCeti.RelativeQuadraticAlgebra
