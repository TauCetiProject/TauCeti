/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.Defs

/-! # Optional evaluation

`Option.exists_mem_support_of_elim_ne_zero` detects a supported index,
`Option.elim_finsuppSingle` evaluates a single at an optional index, and
`Option.finsuppLapply` extends `FunLike.evalLinearMap` to optional indices. -/

public section

namespace Option

/-- Evaluating at an optional index with default zero is nonzero only at a present index
in the function's support. -/
theorem exists_mem_support_of_elim_ne_zero {α β : Type*} [Zero β] {o : Option α} {f : α → β}
    (h : o.elim 0 f ≠ 0) : ∃ a ∈ Function.support f, o = some a := by
  cases o with
  | none => exact (h rfl).elim
  | some a => exact ⟨a, h, rfl⟩

/-- Evaluating `Finsupp.single a b` at an optional index with default zero gives `b` at `some a`
and zero elsewhere. -/
theorem elim_finsuppSingle {α β : Type*} [Zero β] [DecidableEq α] (o : Option α) (a : α)
    (b : β) : o.elim 0 (Finsupp.single a b) = if o = some a then b else 0 := by
  cases o <;> simp [Finsupp.single_apply, eq_comm]

/-- Evaluation at an optional index as a linear map, with value zero at `none`. -/
noncomputable def finsuppLapply {α R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (o : Option α) : (α →₀ M) →ₗ[R] M := o.elim 0 (FunLike.evalLinearMap R (α →₀ M))

/-- Optional linear evaluation agrees with evaluation with default zero. -/
@[simp] theorem finsuppLapply_apply {α R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (o : Option α) (c : α →₀ M) : o.finsuppLapply (R := R) c = o.elim 0 c := by
  cases o <;> rfl

end Option
