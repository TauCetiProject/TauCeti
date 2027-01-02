/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Module.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Algebra.TrivSqZeroExt.SymmetricBimodule

/-!
# A complex inner product space as a right Hilbert module over `ℂ`

Right Hilbert `A`-modules are represented as `CStarModule Aᵐᵒᵖ E`. For `A = ℂ`, this file gives a
complex inner product space `E` this structure along the commutative identification of `ℂᵐᵒᵖ`
with `ℂ`: the right action of `a : ℂ` on `x : E` is `a • x`, and the `ℂ`-valued inner product is
the inner product of `E`.

The instances are scoped to `TauCeti.ComplexRightModule`, since for `E = ℂ` the right self-module
`CStarModule.instMulOpposite` provides another, propositionally equal, structure.

## Main declarations

* `TauCeti.ComplexRightModule.instModule`: the scoped right action of `ℂ` on `E`, central by
  `TauCeti.ComplexRightModule.instIsCentralScalar`.
* `TauCeti.ComplexRightModule.instCStarModule`: the scoped instance `CStarModule ℂᵐᵒᵖ E`.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 2.
-/

public section

open MulOpposite
open scoped ComplexOrder InnerProductSpace

namespace TauCeti

namespace ComplexRightModule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The right action of `ℂ` on a complex inner product space, `op a • x = a • x`. -/
scoped instance instModule : Module ℂᵐᵒᵖ E :=
  TrivSqZeroExt.moduleMulOpposite ℂ E

/-- The right and left actions of `ℂ` on a complex inner product space agree. -/
scoped instance instIsCentralScalar : IsCentralScalar ℂ E :=
  TrivSqZeroExt.isCentralScalar_moduleMulOpposite ℂ E

/-- A complex inner product space is a right Hilbert C⋆-module over `ℂ`: the inner product of the
Hilbert space, read in `ℂᵐᵒᵖ`. -/
noncomputable scoped instance instCStarModule : CStarModule ℂᵐᵒᵖ E where
  inner x y := op ⟪x, y⟫_ℂ
  inner_add_right := unop_injective <| _root_.inner_add_right _ _ _
  inner_self_nonneg {x} := by
    refine op_nonneg.mpr ?_
    rw [← inner_self_ofReal_re, RCLike.ofReal_nonneg]
    exact inner_self_nonneg
  inner_self := by simp
  inner_smul_right {a x y} := unop_injective <| by
    rw [← unop_smul_eq_smul a y]
    exact (_root_.inner_smul_right _ _ _).trans (mul_comm _ _)
  inner_smul_right_complex {z x y} := unop_injective <| _root_.inner_smul_right _ _ _
  star_inner x y := unop_injective <| by simp
  norm_eq_sqrt_norm_inner_self x := by
    rw [MulOpposite.norm_op, ← inner_self_re_eq_norm]
    exact norm_eq_sqrt_re_inner x

/-- The inner product of the right module structure is the inner product of the Hilbert space. -/
@[simp]
theorem unop_inner (x y : E) : unop (inner ℂᵐᵒᵖ x y) = ⟪x, y⟫_ℂ :=
  (rfl)

theorem inner_eq_op (x y : E) : inner ℂᵐᵒᵖ x y = op ⟪x, y⟫_ℂ :=
  (rfl)

end ComplexRightModule

end TauCeti
