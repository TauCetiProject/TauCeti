/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import TauCeti.Analysis.Normed.Operator.Resolvent.LowerBound
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Maximal accretive partial linear operators

`LinearPMap.IsMaximalAccretive A` says that a partial linear operator `A` in an inner-product space
`H` over `ℝ` or `ℂ` is accretive, `0 ≤ re ⟪A x, x⟫_𝕜` on its domain, and that `A + 1` maps its
domain onto `H`. The corresponding notion on real Banach spaces, with the opposite sign, is
`TauCeti.Semigroups.IsMDissipative`.

## Main results

* `LinearPMap.IsMaximalAccretive.eq_of_le` justifies the name: such an operator has no proper
  accretive extension.
* `LinearPMap.IsMaximalAccretive.neg_one_mem_continuousResolventSet`: `-1` is in the resolvent
  set of a maximal accretive operator.
* `LinearPMap.IsMaximalAccretive.isClosed`: a maximal accretive operator is closed.
* `LinearPMap.IsMaximalAccretive.dense_domain`: a maximal accretive operator in a Hilbert space is
  densely defined.
* `LinearPMap.IsMaximalAccretive.neg_mem_continuousResolventSet` and
  `LinearPMap.IsMaximalAccretive.norm_resolvent_neg_le_inv_re`: for a maximal accretive operator in
  a Hilbert space and `0 < re z`, the number `-z` is in the resolvent set and
  `‖(A + z)⁻¹‖ ≤ (re z)⁻¹`.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter V, §3.10.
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
    (smul_sub_injective_of_norm_le one_pos fun x => ?_)
  · rw [surjective_neg_smul_sub_iff_surjective_add_smul]
    simpa only [one_smul] using hA.surjective_add_self
  · simpa only [zero_sub, neg_neg, RCLike.ofReal_neg, RCLike.ofReal_one] using
      sub_mul_norm_le_norm_smul_sub (γ := 0) (by simpa only [zero_mul] using hB) (-1) x

/-- The number `-1` is in the resolvent set of a maximal accretive operator `A`: `A + 1` has a
bounded inverse on the whole space. The space need not be complete. -/
theorem neg_one_mem_continuousResolventSet (hA : A.IsMaximalAccretive) :
    -(1 : 𝕜) ∈ A.continuousResolventSet := by
  -- `A + 1` is onto, and it is bounded below by `1`.
  refine mem_continuousResolventSet_of_surjective_of_norm_le ?_ one_pos fun x => ?_
  · rw [surjective_neg_smul_sub_iff_surjective_add_smul]
    simpa only [one_smul] using hA.surjective_add_self
  · simpa using sub_mul_norm_le_norm_smul_sub (γ := 0)
      (by simpa only [zero_mul] using hA.re_inner_nonneg) (-1) x

/-- A maximal accretive operator in an inner-product space is closed. -/
protected theorem isClosed (hA : A.IsMaximalAccretive) : A.IsClosed :=
  isClosed_of_mem_continuousResolventSet hA.neg_one_mem_continuousResolventSet

/-- A maximal accretive operator in a Hilbert space is densely defined. -/
theorem dense_domain [CompleteSpace H] (hA : A.IsMaximalAccretive) :
    Dense (A.domain : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  -- Write `y = A x + x`; then `0 = re ⟪y, x⟫ ≥ ‖x‖ ^ 2`.
  obtain ⟨x, rfl⟩ := hA.surjective_add_self y
  have h0 : ⟪A x + (x : H), (x : H)⟫_𝕜 = 0 :=
    Submodule.inner_left_of_mem_orthogonal x.property hy
  have hsum : RCLike.re ⟪A x, (x : H)⟫_𝕜 + ‖(x : H)‖ ^ 2 = 0 := by
    simpa only [inner_add_left, _root_.map_add, inner_self_eq_norm_sq, _root_.map_zero] using
      congrArg RCLike.re h0
  have hx : x = 0 := by
    rw [← Submodule.coe_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
    exact le_antisymm (by linarith [hA.re_inner_nonneg x]) (sq_nonneg _)
  simp [hx]

private theorem norm_resolvent_neg_le_of_mem (hA : A.IsMaximalAccretive) {z : 𝕜}
    (hz : 0 < RCLike.re z) (hmem : -z ∈ A.continuousResolventSet) :
    ‖A.resolvent (-z)‖ ≤ (RCLike.re z)⁻¹ :=
  (isResolventAt_resolvent hmem).norm_le_inv hz fun x => by
    simpa using sub_re_mul_norm_le_norm_smul_sub (γ := 0) (x := x)
      (by simpa only [zero_mul] using hA.re_inner_nonneg x) (-z)

/-- The Neumann series at `-w` reaches every `-z` with `‖z - w‖ < re w`. -/
private theorem neg_mem_continuousResolventSet_of_norm_sub_lt [CompleteSpace H]
    (hA : A.IsMaximalAccretive) {z w : 𝕜} (hw : -w ∈ A.continuousResolventSet)
    (hzw : ‖z - w‖ < RCLike.re w) : -z ∈ A.continuousResolventSet := by
  have hw0 : 0 < RCLike.re w := (norm_nonneg _).trans_lt hzw
  refine TauCeti.LinearPMap.mem_continuousResolventSet_of_norm_mul_lt_one hw ?_
  calc ‖-z - -w‖ * ‖A.resolvent (-w)‖ ≤ ‖z - w‖ * (RCLike.re w)⁻¹ := by
        rw [neg_sub_neg, norm_sub_rev]
        gcongr
        exact hA.norm_resolvent_neg_le_of_mem hw0 hw
    _ < 1 := by rwa [← div_eq_mul_inv, div_lt_one hw0]

private theorem neg_three_halves_pow_mem_continuousResolventSet [CompleteSpace H]
    (hA : A.IsMaximalAccretive) (n : ℕ) :
    -(((3 / 2 : ℝ) ^ n : ℝ) : 𝕜) ∈ A.continuousResolventSet := by
  induction n with
  | zero => simpa using hA.neg_one_mem_continuousResolventSet
  | succ n ih =>
    have ht : 0 < (3 / 2 : ℝ) ^ n := by positivity
    refine hA.neg_mem_continuousResolventSet_of_norm_sub_lt ih ?_
    rw [← RCLike.ofReal_sub, RCLike.norm_ofReal, RCLike.ofReal_re, pow_succ, abs_lt]
    constructor <;> linarith

/-- If `A` is a maximal accretive operator in a Hilbert space, then `-z` is in the resolvent set of
`A` for every `z` with `0 < re z`. -/
theorem neg_mem_continuousResolventSet [CompleteSpace H] (hA : A.IsMaximalAccretive) {z : 𝕜}
    (hz : 0 < RCLike.re z) : -z ∈ A.continuousResolventSet := by
  -- The Neumann series at `-t` reaches `-z` if `t` is large.
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖z‖ ^ 2 / (2 * RCLike.re z))
    (by norm_num : (1 : ℝ) < 3 / 2)
  refine hA.neg_mem_continuousResolventSet_of_norm_sub_lt
    (hA.neg_three_halves_pow_mem_continuousResolventSet n) ?_
  rw [div_lt_iff₀ (by positivity), RCLike.norm_sq_eq_def] at hn
  rw [RCLike.ofReal_re]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  simp only [RCLike.norm_sq_eq_def, _root_.map_sub, RCLike.ofReal_re, RCLike.ofReal_im]
  linarith

/-- The resolvent of a maximal accretive operator `A` in a Hilbert space satisfies
`‖(A + z)⁻¹‖ ≤ (re z)⁻¹` for every `z` with `0 < re z`. Here `(A + z)⁻¹ = -A.resolvent (-z)`. -/
theorem norm_resolvent_neg_le_inv_re [CompleteSpace H] (hA : A.IsMaximalAccretive) {z : 𝕜}
    (hz : 0 < RCLike.re z) : ‖A.resolvent (-z)‖ ≤ (RCLike.re z)⁻¹ :=
  hA.norm_resolvent_neg_le_of_mem hz (hA.neg_mem_continuousResolventSet hz)

end LinearPMap.IsMaximalAccretive
