/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Subgroup.Saturated
public import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Torsion and torsion-free quotient groups

The quotient `G ⧸ N` of a group by a normal subgroup is torsion exactly when some positive power
of every element of `G` lies in `N` (`QuotientGroup.isMulTorsion_iff_exists_pow_mem`). It is
torsion-free exactly when `N` is saturated, that is, when `g ^ n ∈ N` with `n ≠ 0` implies `g ∈ N`
(`QuotientGroup.isMulTorsionFree_iff_powSaturated`).

If `A` is a finitely generated abelian group and `B` is a saturated subgroup, then `A ⧸ B` is free
of finite rank. So `B` is the common kernel of the homomorphisms `A → ℤ` that vanish on it
(`AddSubgroup.NSMulSaturated.mem_iff_forall_addMonoidHom_int`).
-/

public section

namespace QuotientGroup

variable {G : Type*} [Group G] {N : Subgroup G} [N.Normal]

/-- **A quotient group is torsion exactly when every element has a positive power in the
subgroup.** -/
@[to_additive /-- **A quotient additive group is torsion exactly when every element has a positive
multiple in the subgroup.** -/]
theorem isMulTorsion_iff_exists_pow_mem :
    IsMulTorsion (G ⧸ N) ↔ ∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n ∈ N := by
  refine ⟨fun ht g ↦ ?_, fun h q ↦ ?_⟩
  · obtain ⟨n, hn, hg⟩ := isOfFinOrder_iff_pow_eq_one.1 (ht (g : G ⧸ N))
    rw [← mk_pow, eq_one_iff] at hg
    exact ⟨n, hn, hg⟩
  · induction q using induction_on with
    | H g =>
      obtain ⟨n, hn, hg⟩ := h g
      exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by rw [← mk_pow, eq_one_iff]; exact hg⟩

/-- **A quotient group is torsion-free exactly when the subgroup is saturated.** -/
@[to_additive /-- **A quotient additive group is torsion-free exactly when the subgroup is
saturated.** -/]
theorem isMulTorsionFree_iff_powSaturated : IsMulTorsionFree (G ⧸ N) ↔ N.PowSaturated := by
  simp only [isMulTorsionFree_iff_not_isOfFinOrder, isOfFinOrder_iff_pow_eq_one,
    Submonoid.PowSaturated]
  refine ⟨fun h n g hg ↦ ?_, fun h q hq ⟨n, hn, hqn⟩ ↦ ?_⟩
  · by_contra! hc
    exact h (a := (g : G ⧸ N)) (by simpa using hc.2) ⟨n, Nat.pos_of_ne_zero hc.1,
      by rw [← mk_pow, eq_one_iff]; exact hg⟩
  · induction q using induction_on with
    | H g =>
      rw [← mk_pow, eq_one_iff] at hqn
      exact hq ((eq_one_iff g).2 ((h hqn).resolve_left hn.ne'))

end QuotientGroup

/-- **Integer characters detect a saturated subgroup.** An element of a finitely generated abelian
group lies in the saturated subgroup `B` exactly when every homomorphism to `ℤ` that vanishes on `B`
vanishes at it. -/
theorem AddSubgroup.NSMulSaturated.mem_iff_forall_addMonoidHom_int {A : Type*} [AddCommGroup A]
    [IsAddFG A] {B : AddSubgroup A} (hB : B.NSMulSaturated) {a : A} :
    a ∈ B ↔ ∀ f : A →+ ℤ, B ≤ f.ker → f a = 0 := by
  refine ⟨fun ha f hf ↦ hf ha, fun h ↦ ?_⟩
  have := (QuotientAddGroup.isAddTorsionFree_iff_nsmulSaturated.2 hB).hasUniqueDiv
  have : Module.Finite ℤ (A ⧸ B) := Module.Finite.iff_addGroup_fg.2 inferInstance
  rw [← QuotientAddGroup.eq_zero_iff, ← Module.forall_dual_apply_eq_zero_iff ℤ]
  exact fun φ ↦ h (φ.toAddMonoidHom.comp (QuotientAddGroup.mk' B)) fun b hb ↦ by
    simp [(QuotientAddGroup.eq_zero_iff b).2 hb]
