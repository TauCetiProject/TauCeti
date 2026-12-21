/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# The fixed points of a monoid action as a sub-action

The fixed points `α^M` of an action of a monoid `M` on `α` are stable under `M`, which acts
trivially on them. This file packages them as a `SubMulAction M α`
(`TauCeti.fixedPointsSubMul`), so that `α^M` is a type with an `M`-action and an equivariant
inclusion into `α` (`SubMulAction.subtype`). Mathlib's `fixedPointsSubMulOfNormal` does the same
for the fixed points of a normal subgroup `H` of a group `G`, as a sub-`G`-action; for `H = ⊤` its
carrier is `fixedPoints (⊤ : Subgroup G) α` rather than `fixedPoints G α`, and it needs a group.

A typical use is the comparison of a space with its fixed locus in equivariant topology, where the
fixed locus is a space on which the acting group acts trivially, mapped equivariantly into the
ambient space.
-/

public section

open MulAction

namespace TauCeti

variable (M : Type*) [Monoid M] (α : Type*) [MulAction M α]

/-- The fixed points of an action of `M` on `α`, as a sub-action of `α` on which `M` acts
trivially (`TauCeti.smul_fixedPointsSubMul`). -/
def fixedPointsSubMul : SubMulAction M α where
  carrier := fixedPoints M α
  smul_mem' m a ha := by rwa [ha m]

variable {M α}

@[simp]
theorem mem_fixedPointsSubMul {a : α} : a ∈ fixedPointsSubMul M α ↔ a ∈ fixedPoints M α :=
  Iff.rfl

@[simp]
theorem coe_fixedPointsSubMul : (fixedPointsSubMul M α : Set α) = fixedPoints M α :=
  Set.ext fun _ ↦ Iff.rfl

/-- `M` acts trivially on its fixed points. -/
@[simp]
theorem smul_fixedPointsSubMul (m : M) (a : fixedPointsSubMul M α) : m • a = a :=
  Subtype.ext (a.property m)

end TauCeti
