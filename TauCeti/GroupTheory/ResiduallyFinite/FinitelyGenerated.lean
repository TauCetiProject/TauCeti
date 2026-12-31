/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.GroupTheory.ResiduallyFinite

/-!
# Finitely generated abelian groups are residually finite

A finitely generated commutative group `G` is residually finite
(`CommGroup.residuallyFinite_of_isMulFG`): an element `a ≠ 1` is not a `q ^ n`-th power for some
`q ^ n ≠ 0`, and the subgroup of `q ^ n`-th powers has finite index.

In particular zero is the only element of a finitely generated abelian group which is divisible by
every positive integer (`TauCeti.AddCommGroup.divisibleSubgroup_eq_bot_of_residuallyFinite`). This
applies for instance to the group of rational points of an abelian variety over a number field, by
the Mordell–Weil theorem.
-/

public section

/-- **A finitely generated commutative group is residually finite.** -/
instance CommGroup.residuallyFinite_of_isMulFG (G : Type*) [CommGroup G] [IsMulFG G] :
    Group.ResiduallyFinite G := by
  refine Group.residuallyFinite_iff_forall_finiteIndex.2 fun a ha ↦ by_contra fun ha₁ ↦ ?_
  -- Some `q > 1` divides the order of `a`, which is zero if `a` has infinite order.
  obtain ⟨q, hq, hq₀, hqa⟩ : ∃ q : ℕ, q ≠ 1 ∧ q ≠ 0 ∧ q ∣ orderOf a := by
    rcases eq_or_ne (orderOf a) 0 with h | h
    · exact ⟨2, by decide, by decide, h ▸ dvd_zero 2⟩
    · exact ⟨_, by simpa using ha₁, h, dvd_rfl⟩
  obtain ⟨n, hn⟩ := CommGroup.exists_notMem_range_powMonoidHom hq hqa
  -- The quotient by the `q ^ n`-th powers is finitely generated and torsion, hence finite.
  have : Finite (G ⧸ (powMonoidHom (q ^ n) : G →* G).range) := by
    refine CommGroup.finite_of_fg_isMulTorsion _ fun x ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨q ^ n, by positivity, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨x, rfl⟩
  have := Subgroup.finiteIndex_of_finite_quotient (H := (powMonoidHom (q ^ n) : G →* G).range)
  exact hn (ha _)

/-- **A finitely generated additive commutative group is residually finite.** -/
instance AddCommGroup.residuallyFinite_of_isAddFG (G : Type*) [AddCommGroup G] [IsAddFG G] :
    AddGroup.ResiduallyFinite G := by
  refine AddGroup.residuallyFinite_iff_forall_finiteIndex.2 fun a ha ↦ ?_
  refine Group.residuallyFinite_iff_forall_finiteIndex.1
    (CommGroup.residuallyFinite_of_isMulFG (Multiplicative G)) (.ofAdd a) fun H hH ↦ ?_
  have : (AddSubgroup.toSubgroup.symm H).FiniteIndex := ⟨by
    rw [← AddSubgroup.index_toSubgroup, OrderIso.apply_symm_apply]
    exact hH.index_ne_zero⟩
  exact ha (AddSubgroup.toSubgroup.symm H)

attribute [to_additive existing] CommGroup.residuallyFinite_of_isMulFG
