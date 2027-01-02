/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.GroupTheory.Sylow
import TauCeti.Dynamics.PeriodicPts.Finite
import TauCeti.GroupTheory.GroupAction.Free

/-!
# Elements of prime-power order and the order of a group that acts

A `p`-subgroup in which no element but `1` fixes a point acts freely, so its order divides the
number of points. This bounds the power of `p` in the order of a group of permutations without
computing that order: it is enough to look at the elements of `p`-power order that fix a point.
Such an element also fixes every point of an invariant set with fewer than `p` points. If it
preserves a graph in which the neighbours of a point form fewer than `p` disjoint cliques, each with
fewer than `p` points, then it fixes the neighbours of that point if it fixes the point.

## Main results

* `Nat.Prime.smul_eq_of_ncard_lt`: if `g ^ p ^ n` fixes a point of a finite set with fewer than `p`
  points that `g` maps into itself, then `g` fixes that point.
* `Nat.Prime.smul_eq_of_rel_of_ncard_lt`: an element of `p`-power order that preserves a relation
  and fixes a point `x` with finitely many neighbours fixes a neighbour `y` of `x`, if the closed
  neighbourhoods among the neighbours of `x` are fewer than `p` sets, and that of `y` has fewer
  than `p` points.
* `TauCeti.dvd_natCard_of_forall_eq_one_of_smul_eq`: in a finite group, if every element `g` with
  `g ^ n = 1` that fixes a point is trivial, and `n` divides the order of the group, then `n`
  divides the number of points.
-/

public section

open MulAction

namespace Nat.Prime

variable {M X : Type*} [Monoid M] [MulAction M X]

/-- Let `g` map a finite set with fewer than `p` points into itself, for a prime `p`. If `g ^ p ^ n`
fixes a point of the set, then so does `g`. -/
theorem smul_eq_of_ncard_lt {p n : ℕ} (hp : p.Prime) {g : M} {x : X} (hg : g ^ p ^ n • x = x)
    {T : Set X} (hT : T.Finite) (hgT : ∀ x ∈ T, g • x ∈ T) (hcard : T.ncard < p) (hx : x ∈ T) :
    g • x = x := by
  have hle : period g x ≤ T.ncard := Set.MapsTo.minimalPeriod_le_ncard hgT hT hx
  have hdvd : period g x ∣ p ^ n := pow_smul_eq_iff_period_dvd.mp hg
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  obtain rfl : k = 0 := by
    by_contra h0
    exact ((Nat.le_self_pow h0 p).trans (hk ▸ hle)).not_gt hcard
  exact period_eq_one_iff.mp hk

open scoped Pointwise in
/-- Let `g` satisfy `g ^ p ^ n = 1` for a prime `p`, preserve a relation `R` and fix a point `x`.
The points `y` with `R x y` are the neighbours of `x`; let there be finitely many. The closed
neighbourhood of `y` among them consists of `y` and the neighbours `z` of `x` with `R y z`. If the
neighbours of `x` form disjoint cliques, these sets are the cliques. If there are fewer than `p`
such sets, and that of `y` has fewer than `p` points, then `g` fixes `y`: it permutes the sets, so
it maps each of them to itself, and then it fixes the points of the set of `y`. -/
theorem smul_eq_of_rel_of_ncard_lt {R : X → X → Prop} {p n : ℕ} (hp : p.Prime) {g : M}
    (hg : g ^ p ^ n = 1) (hR : ∀ x y, R (g • x) (g • y) ↔ R x y) {x : X} (hx : g • x = x)
    (hfin : {y | R x y}.Finite)
    (hcliques : ((fun y ↦ {z | R x z ∧ (z = y ∨ R y z)}) '' {y | R x y}).ncard < p)
    {y : X} (hy : R x y) (hclique : {z | R x z ∧ (z = y ∨ R y z)}.ncard < p) : g • y = y := by
  -- a power of `g` is `1`, so `g` is a unit, and it acts by a permutation of the points
  obtain ⟨g, rfl⟩ := IsUnit.of_pow_eq_one hg (pow_ne_zero n hp.ne_zero)
  simp only [← Units.smul_def] at hR hx ⊢
  replace hg : g ^ p ^ n = 1 := Units.ext (by rwa [Units.val_pow_eq_pow_val])
  have hRx (z : X) : R x (g • z) ↔ R x z := by simpa only [hx] using hR x z
  let T (y : X) : Set X := {z | R x z ∧ (z = y ∨ R y z)}
  have hT (y : X) : g • T y = T (g • y) := by
    ext z
    obtain ⟨z, rfl⟩ := MulAction.surjective g z
    simp only [Set.smul_mem_smul_set_iff, T, Set.mem_ofPred_eq, hRx, hR, smul_left_cancel_iff]
  have hfix : g • T y = T y :=
    hp.smul_eq_of_ncard_lt (by rw [hg, one_smul]) (hfin.image T)
      (by rintro _ ⟨y, hy, rfl⟩; exact ⟨g • y, (hRx y).mpr hy, (hT y).symm⟩) hcliques ⟨y, hy, rfl⟩
  have hTy : (T y).Finite := hfin.subset fun _ h ↦ h.1
  exact hp.smul_eq_of_ncard_lt (by rw [hg, one_smul]) hTy
    (fun z hz ↦ hfix ▸ Set.smul_mem_smul_set hz) hclique ⟨hy, .inl rfl⟩

end Nat.Prime

namespace TauCeti

/-- In a finite group, if every element `g` with `g ^ n = 1` that fixes a point is trivial, and `n`
divides the order of the group, then `n` divides the number of points: a subgroup of prime-power
order dividing `n` acts freely. -/
theorem dvd_natCard_of_forall_eq_one_of_smul_eq {G X : Type*} [Group G] [Finite G]
    [MulAction G X] {n : ℕ}
    (h : ∀ (g : G) (x : X), g ^ n = 1 → g • x = x → g = 1) (hn : n ∣ Nat.card G) :
    n ∣ Nat.card X := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k hp hk ↦ ?_
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime p (hk.trans hn)
  have : IsCancelSMul K X := isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g x hgx ↦
    Subtype.ext (h g x (by
      obtain ⟨m, rfl⟩ := hk
      rw [pow_mul, ← hK, ← Subgroup.coe_pow, pow_card_eq_one', Subgroup.coe_one, one_pow])
      (by rwa [Subgroup.smul_def] at hgx))
  exact hK ▸ natCard_dvd_natCard_of_isCancelSMul

end TauCeti
