/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Action.Faithful
public import Mathlib.Algebra.Group.Subgroup.Actions
public import TauCeti.Algebra.GroupAction.TypeTags
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Basic.IsEmpty.Basic
import Mathlib.GroupTheory.Perm.Support.Disjoint

/-!
# Faithful actions

Five facts on faithful actions (`FaithfulSMul`). A type on which a type with at least two
elements acts faithfully is not empty. Two elements of a group
acting faithfully commute if each point is fixed by one of them. A subgroup of a subgroup that acts
faithfully acts faithfully. In any semigroup `R` whose left regular action on itself is faithful
(`FaithfulSMul R R`), a left identity exists if and only if a two-sided identity exists. A group
which acts faithfully on an additive monoid `A` embeds in the automorphism group of
`Multiplicative A`.

## Main results

* `FaithfulSMul.nonempty`: a type with at least two elements acts faithfully only on nonempty
  types.
* `FaithfulSMul.subsingleton`: a type acting faithfully on a type with at most one element has at
  most one element.
* `FaithfulSMul.commute_of_smul_eq_self_or_smul_eq_self`: for a faithful group action, elements with
  disjoint supports commute.
* `Subgroup.faithfulSMul_of_le`: a subgroup contained in a subgroup that acts faithfully acts
  faithfully. For a subgroup of a group that acts faithfully, Mathlib has an instance.
* `FaithfulSMul.exists_left_identity_iff`: in a semigroup with `FaithfulSMul R R`, a left identity
  exists if and only if a two-sided identity exists.
* `MulDistribMulAction.toMulAut_multiplicative_injective`: a faithful distributive action on `A` is
  an injective homomorphism to the automorphisms of `Multiplicative A`.
-/

public section

namespace FaithfulSMul

/-- If a type `M` with at least two elements acts faithfully on `α`, then `α` is not empty: on the
empty type any two elements of `M` act in the same way. -/
@[to_additive /-- If a type `M` with at least two elements acts faithfully on `α` by an additive
action, then `α` is not empty: on the empty type any two elements of `M` act in the same way. -/]
theorem nonempty (M α : Type*) [SMul M α] [Nontrivial M] [FaithfulSMul M α] : Nonempty α := by
  obtain ⟨m, n, hmn⟩ := exists_pair_ne M
  exact not_isEmpty_iff.mp fun _ ↦ hmn (eq_of_smul_eq_smul (α := α) isEmptyElim)

/-- A type `M` acting faithfully on a type `α` with at most one element has at most one element:
any two elements of `M` act in the same way on `α`. -/
@[to_additive /-- A type `M` acting faithfully by an additive action on a type `α` with at most
one element has at most one element: any two elements of `M` act in the same way on `α`. -/]
theorem subsingleton (M α : Type*) [SMul M α] [Subsingleton α] [FaithfulSMul M α] :
    Subsingleton M :=
  ⟨fun _ _ ↦ eq_of_smul_eq_smul fun _ : α ↦ Subsingleton.elim _ _⟩

/-- For a faithful group action, elements with disjoint supports commute. -/
theorem commute_of_smul_eq_self_or_smul_eq_self {G α : Type*} [Group G] [MulAction G α]
    [FaithfulSMul G α] {g h : G} (hgh : ∀ x : α, g • x = x ∨ h • x = x) : Commute g h := by
  have hd : (MulAction.toPerm g : Equiv.Perm α).Disjoint (MulAction.toPerm h) := fun x ↦ by
    simpa only [MulAction.toPerm_apply] using hgh x
  refine eq_of_smul_eq_smul (α := α) fun x ↦ ?_
  simpa [mul_smul] using congr($(hd.commute.eq) x)

/-- In a semigroup whose left regular action is faithful, a left identity exists if and only if a
two-sided identity exists. -/
theorem exists_left_identity_iff {R : Type*} [Semigroup R] [FaithfulSMul R R] :
    (∃ e : R, ∀ b : R, e * b = b) ↔ ∃ e : R, ∀ b : R, e * b = b ∧ b * e = b := by
  refine ⟨fun ⟨e, he⟩ ↦ ⟨e, fun b ↦ ⟨he b, ?_⟩⟩, fun ⟨e, he⟩ ↦ ⟨e, fun b ↦ (he b).1⟩⟩
  refine eq_of_smul_eq_smul (α := R) fun c ↦ ?_
  simpa [smul_eq_mul, mul_assoc] using congrArg (b * ·) (he c)

end FaithfulSMul

/-- Let a group `G` act on `α`. A subgroup contained in a subgroup that acts faithfully on `α`
acts faithfully on `α`. For the case where `G` itself acts faithfully, Mathlib has an instance. -/
@[to_additive /-- Let an additive group `G` act on `α`. An additive subgroup contained in an
additive subgroup that acts faithfully on `α` acts faithfully on `α`. -/]
theorem Subgroup.faithfulSMul_of_le {G α : Type*} [Group G] [MulAction G α] {H K : Subgroup G}
    (h : H ≤ K) [FaithfulSMul K α] : FaithfulSMul H α where
  eq_of_smul_eq_smul {h₁ h₂} hh := by
    -- The elements `h₁` and `h₂`, seen in `K`, act in the same way, so they are equal.
    have hK : Subgroup.inclusion h h₁ = Subgroup.inclusion h h₂ :=
      eq_of_smul_eq_smul fun a : α ↦ by simpa [Subgroup.smul_def] using hh a
    exact Subgroup.inclusion_injective h hK

/-- A group `G` acting faithfully and distributively on an additive monoid `A` embeds in the
automorphism group of `Multiplicative A`. -/
theorem MulDistribMulAction.toMulAut_multiplicative_injective {G A : Type*} [Group G]
    [AddMonoid A] [DistribMulAction G A] [FaithfulSMul G A] :
    Function.Injective (MulDistribMulAction.toMulAut G (Multiplicative A)) := fun _ _ h ↦
  FaithfulSMul.eq_of_smul_eq_smul fun x : A ↦ Multiplicative.ofAdd.injective <| by
    simpa only [MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply,
      ← Multiplicative.ofAdd_smul] using DFunLike.congr_fun h (Multiplicative.ofAdd x)
