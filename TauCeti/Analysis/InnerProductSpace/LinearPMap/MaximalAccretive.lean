/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.LinearPMap

/-!
# Maximal accretive partial linear operators

`LinearPMap.IsMaximalAccretive A` says that a partial linear operator `A` in an inner-product space
`H` over `ℝ` or `ℂ` is accretive, `0 ≤ re ⟪A x, x⟫_𝕜` on its domain, and that `A + 1` maps its
domain onto `H`. The corresponding notion on real Banach spaces, with the opposite sign, is
`TauCeti.Semigroups.IsMDissipative`.
-/

public section

open scoped InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A partial linear operator `A` in an inner-product space `H` is **maximal accretive** if
`0 ≤ re ⟪A x, x⟫_𝕜` for every `x` in its domain and `x ↦ A x + x` maps the domain onto `H`. -/
@[mk_iff]
structure LinearPMap.IsMaximalAccretive (A : H →ₗ.[𝕜] H) : Prop where
  /-- The numerical range of `A` lies in the closed right half-plane. -/
  re_inner_nonneg (x : A.domain) : 0 ≤ RCLike.re ⟪A x, (x : H)⟫_𝕜
  /-- The operator `A + 1` maps the domain of `A` onto the whole space. -/
  surjective_add_self : Function.Surjective fun x : A.domain => A x + (x : H)
