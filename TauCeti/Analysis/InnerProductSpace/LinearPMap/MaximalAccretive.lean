/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.LinearPMap
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Maximal accretive partial linear operators

`LinearPMap.IsMaximalAccretive A` says that a partial linear operator `A` in an inner-product space
`H` over `ℝ` or `ℂ` is accretive, `0 ≤ re ⟪A x, x⟫_𝕜` on its domain, and that `A + 1` maps its
domain onto `H`. The corresponding notion on real Banach spaces, with the opposite sign, is
`TauCeti.Semigroups.IsMDissipative`.

`LinearPMap.IsMaximalAccretive.eq_of_le` justifies the name: such an operator has no proper
accretive extension.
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

namespace LinearPMap.IsMaximalAccretive

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {A B : H →ₗ.[𝕜] H}

/-- **Maximality.** A maximal accretive operator has no proper accretive extension: if `A` is
maximal accretive, `0 ≤ re ⟪B x, x⟫_𝕜` for every `x` in the domain of `B`, and `B` extends `A`,
then `A = B`. -/
theorem eq_of_le (hA : A.IsMaximalAccretive)
    (hB : ∀ x : B.domain, 0 ≤ RCLike.re ⟪B x, (x : H)⟫_𝕜) (hAB : A ≤ B) : A = B := by
  -- `A + 1` is onto, and `B + 1` is injective because `‖x‖ ≤ ‖B x + x‖`.
  refine eq_of_le_of_smul_sub_surjective_of_injective (lambda := (-1 : 𝕜)) hAB ?_
    fun x y hxy => ?_
  · rw [surjective_neg_smul_sub_iff_surjective_add_smul]
    simpa only [one_smul] using hA.surjective_add_self
  · have hle := sub_mul_norm_le_norm_smul_sub (γ := 0)
      (by simpa only [zero_mul] using hB) (-1) (x - y)
    have hzero : (-1 : 𝕜) • ((x - y : B.domain) : H) - B (x - y) = 0 := by
      rw [B.map_sub, Submodule.coe_sub, smul_sub, sub_sub_sub_comm]
      exact sub_eq_zero.2 hxy
    rw [RCLike.ofReal_neg, RCLike.ofReal_one, hzero, norm_zero] at hle
    exact sub_eq_zero.1 (Submodule.coe_eq_zero.1 (norm_le_zero_iff.1 (by linarith)))

end LinearPMap.IsMaximalAccretive
