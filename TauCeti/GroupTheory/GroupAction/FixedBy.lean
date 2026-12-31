/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Dynamics.PeriodicPts.MinimalPeriodCard

/-!
# Fixed points of an action map

An element of a subgroup has the same fixed points for the action of the subgroup as for the action
of the whole group (`Subgroup.fixedBy_eq_fixedBy_coe`). The fixed points of an element in an
invariant subset are its fixed points lying in that subset (`SubMulAction.image_val_fixedBy`).

For a prime `p`, passing from `g` to `g ^ p` adds whole orbits of length `p` to the
fixed points. This constrains the fixed-point count of an element when the counts for
its powers are known.
-/

public section

/-- The fixed points of an element of a subgroup, for the action of the subgroup, are its fixed
points for the action of the whole group. -/
theorem Subgroup.fixedBy_eq_fixedBy_coe {G : Type*} [Group G] (X : Type*) [MulAction G X]
    {Γ : Subgroup G} (γ : Γ) : MulAction.fixedBy X γ = MulAction.fixedBy X (γ : G) := by
  ext x
  simp only [MulAction.mem_fixedBy, Subgroup.smul_def]

namespace SubMulAction

variable {M X : Type*} [Monoid M] [MulAction M X]

/-- The points of an invariant subset `S` fixed by `g` are the points fixed by `g` that lie in
`S`. -/
theorem image_val_fixedBy (S : SubMulAction M X) (g : M) :
    Subtype.val '' MulAction.fixedBy S g = MulAction.fixedBy X g ∩ S := by
  ext x
  simp [Subtype.ext_iff, and_comm]

/-- If an invariant subset `S` contains all points fixed by `g`, then `g` has as many fixed points
in `S` as in the whole space. -/
theorem natCard_fixedBy_of_subset {S : SubMulAction M X} {g : M}
    (h : MulAction.fixedBy X g ⊆ S) :
    Nat.card (MulAction.fixedBy S g) = Nat.card (MulAction.fixedBy X g) := by
  rw [← Nat.card_image_of_injective Subtype.val_injective, image_val_fixedBy,
    Set.inter_eq_left.mpr h]

end SubMulAction

namespace MulAction

open Function

/-- For prime `p`, the number of points fixed by `g ^ p` exceeds the number fixed by `g`
by a nonnegative multiple of `p`, provided the former set is finite. -/
theorem exists_natCard_fixedBy_pow_eq_add_mul {M α : Type*} [Monoid M] [MulAction M α]
    {g : M} {p : ℕ} (hp : p.Prime) (hfin : (fixedBy α (g ^ p)).Finite) :
    ∃ k : ℕ, Nat.card (fixedBy α (g ^ p)) = Nat.card (fixedBy α g) + p * k := by
  let f : α → α := (g • ·)
  have hpow : ptsOfPeriod f p = fixedBy α (g ^ p) := by
    ext x
    simp only [mem_ptsOfPeriod, f, isPeriodicPt_smul_iff, mem_fixedBy]
  have hone : {x | minimalPeriod f x = 1} = fixedBy α g := by
    ext x
    rw [Set.mem_ofPred_eq, minimalPeriod_eq_one_iff_isFixedPt, IsFixedPt, mem_fixedBy]
  rw [← hpow, natCard_ptsOfPeriod_eq_sum_natCard_setOfPred_minimalPeriod_eq hp.ne_zero
    (hpow.symm ▸ hfin), hp.divisors, Finset.sum_pair hp.ne_one.symm, hone]
  obtain ⟨k, hk⟩ := dvd_natCard_setOfPred_minimalPeriod_eq (f := f) hp.ne_zero
  exact ⟨k, by rw [hk]⟩

end MulAction
