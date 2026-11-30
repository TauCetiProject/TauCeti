/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.GroupTheory.GroupAction.Basic
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# Finite sums over an orbit

Translation by an element `g` of a group `G` acting on `α` permutes each `G`-orbit, so a finite
sum over an orbit is unchanged when its summand is precomposed with `x ↦ g • x`.

For a finite group, the map `g ↦ g • x` covers the orbit of `x` with fibres of size `|Stab(x)|`.
Hence `∑_{g ∈ G} f (g • x)` is `|Stab(x)|` times the sum of `f` over the orbit of `x`.

## Main results

* `TauCeti.MulAction.finsum_mem_orbit_smul`: `∑ᶠ x ∈ orbit G a, f (g • x) = ∑ᶠ x ∈ orbit G a, f x`.
* `TauCeti.MulAction.sum_smul_eq_natCard_stabilizer_nsmul`: `∑_g f (g • x)` is `|Stab(x)|` times
  the sum of `f` over the orbit of `x`.
-/

public section

namespace TauCeti.MulAction

open _root_.MulAction

/-- **Translation permutes an orbit.** For `g ∈ G`, precomposing the summand with `x ↦ g • x`
does not change its finite sum over the `G`-orbit of `a`. -/
theorem finsum_mem_orbit_smul {G α M : Type*} [Group G] [MulAction G α] [AddCommMonoid M]
    (g : G) (a : α) (f : α → M) :
    ∑ᶠ x ∈ orbit G a, f (g • x) = ∑ᶠ x ∈ orbit G a, f x := by
  have h := (MulAction.injective g).injOn.bijOn_image (s := orbit G a)
  rw [Set.image_smul, smul_orbit] at h
  exact finsum_mem_eq_of_bijOn _ h fun _ _ ↦ rfl

/-- The sum of `f (g • x)` over a finite group is the order of the stabiliser of `x` times the
sum of `f` over the orbit of `x`. -/
theorem sum_smul_eq_natCard_stabilizer_nsmul {G α M : Type*} [Group G] [Fintype G]
    [MulAction G α] [AddCommMonoid M] (f : α → M) (x : α) :
    ∑ g : G, f (g • x) = Nat.card (stabilizer G x) • ∑ᶠ y ∈ orbit G x, f y := by
  classical
  have horbit : orbit G x = ↑(Finset.univ.image fun g : G ↦ g • x) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rfl
  rw [horbit, finsum_mem_coe_finset, Finset.sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
  -- The elements carrying `x` to `a • x` are counted by the orbit-subset count for `{a • x}`.
  have h := TauCeti.natCard_smul_mem_eq_natCard_mul_natCard_stabilizer (G := G) x
    (S := {a • x}) (Set.singleton_subset_iff.mpr (mem_orbit x a))
  rw [Nat.card_eq_fintype_card (α := {g : G // g • x ∈ _}), Fintype.card_subtype] at h
  simp only [Set.mem_singleton_iff, Nat.card_unique, one_mul] at h
  rw [h]

end TauCeti.MulAction
