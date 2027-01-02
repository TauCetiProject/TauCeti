/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.MulOpposite
public import Mathlib.GroupTheory.GroupAction.Defs
public import TauCeti.Algebra.GroupAction.AlgHom

/-!
# The stabilizer of an algebra map under precomposition

A group `G` acting on a `K`-algebra `L` by `K`-algebra automorphisms acts on `L →ₐ[K] M` on the
right by precomposition (`AlgHom.mulActionMulOpposite`). This file defines the stabilizer `G_φ` of
an algebra map `φ` under this action, as a subgroup of `G`. For `M = K` it is the stabilizer of a
`K`-point of `L`.

## Main definitions

* `AlgHom.stabilizer G φ`: the stabilizer `G_φ` of `φ` under the right action, as a subgroup of
  `G`.

## Main results

* `AlgHom.mem_stabilizer_iff`: `g` lies in `G_φ` exactly when `φ (g • x) = φ x` for every `x`.
* `AlgHom.stabilizer_def`: `G_φ` is Mathlib's stabilizer for `Gᵐᵒᵖ`, transported to `G`.
-/

public section

namespace AlgHom

variable {K L M G : Type*} [CommSemiring K] [Semiring L] [Semiring M] [Algebra K L] [Algebra K M]
  [Group G] [MulSemiringAction G L] [SMulCommClass G K L]

variable (G) in
/-- The **stabilizer** `G_φ` of an algebra map `φ : L →ₐ[K] M` under the right action of a group
`G` by precomposition: the subgroup of those `g` with `φ (g • x) = φ x` for every `x`
(`AlgHom.mem_stabilizer_iff`). For `M = K` it is the stabilizer of the `K`-point `φ` of `L`. -/
def stabilizer (φ : L →ₐ[K] M) : Subgroup G :=
  (MulAction.stabilizer Gᵐᵒᵖ φ).unop

variable (G) in
/-- The stabilizer of `φ` is Mathlib's stabilizer `MulAction.stabilizer Gᵐᵒᵖ φ` for the right
action, transported to `G`; this transfers Mathlib's orbit-stabilizer results to it. -/
theorem stabilizer_def (φ : L →ₐ[K] M) : φ.stabilizer G = (MulAction.stabilizer Gᵐᵒᵖ φ).unop :=
  (rfl)

@[simp]
theorem mem_stabilizer_iff {φ : L →ₐ[K] M} {g : G} :
    g ∈ φ.stabilizer G ↔ ∀ x, φ (g • x) = φ x := by
  rw [stabilizer_def, Subgroup.mem_unop, MulAction.mem_stabilizer_iff, op_smul_eq_self_iff]

/-- An element of the stabilizer of `φ` fixes the values of `φ`. -/
@[simp]
theorem apply_stabilizer_smul {φ : L →ₐ[K] M} (g : φ.stabilizer G) (x : L) :
    φ (g • x) = φ x := by
  rw [Subgroup.smul_def]
  exact mem_stabilizer_iff.1 g.property x

end AlgHom

end
