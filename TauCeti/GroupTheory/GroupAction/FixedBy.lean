/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Dynamics.PeriodicPts.MinimalPeriodCard

/-!
# Fixed points of an action map

An element of a subgroup has the same fixed points for the action of the subgroup as for the action
of the whole group (`Subgroup.fixedBy_eq_fixedBy_coe`).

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
