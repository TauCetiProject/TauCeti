/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin
import TauCeti.GroupTheory.Perm.Fin
import TauCeti.GroupTheory.Perm.PermCongr

/-!
# Orbits of cyclic rotation

Cyclic rotation of a nonempty finite ordinal is a single cycle through every point, including the
singleton case where the rotation is the identity: its full cycle partition has the one part `n`,
so it has one orbit and order `n`. Its powers that are again single cycles through every point
are exactly those with exponent coprime to `n`. The orbit count includes fixed points. The
formula is useful when a traversal permutation is identified, up to conjugacy, with cyclic
rotation: it reduces the resulting orbit or component count to whether the underlying ordinal is
empty. Conversely, every permutation of a finite type with a single orbit becomes cyclic rotation
after numbering the type suitably (`TauCeti.exists_equiv_permCongr_eq_finRotate`), and the numbering
is unique once the number of one point is prescribed
(`TauCeti.existsUnique_equiv_permCongr_eq_finRotate`).

In particular, if a permutation `σ` of a finite type is a single cycle through every point, the
points can be numbered by `ZMod n` along `σ` starting from any prescribed point
(`Equiv.Perm.exists_equiv_zmod_of_forall_sameCycle`). This applies to a cycle `σ` that moves
every point, so that `σ (e k) = e (k + 1)` (`Equiv.Perm.IsCycle.exists_equiv_zmod`, adapted from
B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>, file
`POLY/Composition/BurnsideSchur.lean`).
-/

public section

namespace TauCeti

open Equiv Equiv.Perm

/-- The full cycle partition of cyclic rotation of a nonempty finite ordinal has the single
part `n`. -/
theorem parts_partition_finRotate {n : ℕ} (hn : n ≠ 0) : (finRotate n).partition.parts = {n} := by
  rcases n with _ | _ | n
  · exact absurd rfl hn
  -- For `n = 1` the rotation is the identity of `Fin 1`, whose only part is its one fixed point.
  · simp [finRotate_one, ← Equiv.Perm.one_def]
  · rw [parts_partition_of_isCycle isCycle_finRotate, supportFinset_finRotate]
    simp

/-- Cyclic rotation of a nonempty finite ordinal of length `n` has order `n`. -/
theorem orderOf_finRotate {n : ℕ} (hn : n ≠ 0) : orderOf (finRotate n) = n := by
  rw [← lcm_parts_partition, parts_partition_finRotate hn, Multiset.lcm_singleton, normalize_eq]

/-- A power of cyclic rotation of a nonempty finite ordinal of length `n`, with exponent coprime
to `n`, is again a single cycle through every point: its full cycle partition has the single
part `n`. -/
theorem parts_partition_finRotate_pow {n k : ℕ} (hn : n ≠ 0) (hk : k.Coprime n) :
    (finRotate n ^ k).partition.parts = {n} := by
  rcases n with _ | _ | n
  · exact absurd rfl hn
  · rw [Subsingleton.elim (finRotate 1 ^ k) (finRotate 1)]
    exact parts_partition_finRotate one_ne_zero
  · have hk' : k.Coprime (orderOf (finRotate (n + 2))) := by rwa [orderOf_finRotate hn]
    rw [parts_partition_of_isCycle (isCycle_finRotate.pow_iff.mpr hk'),
      supportFinset_pow_coprime hk', supportFinset_finRotate]
    simp

/-- A power of cyclic rotation of a nonempty finite ordinal of length `n` is a single cycle
through every point exactly when its exponent is coprime to `n`. -/
@[simp]
theorem parts_partition_finRotate_pow_eq_singleton_iff {n k : ℕ} (hn : n ≠ 0) :
    (finRotate n ^ k).partition.parts = {n} ↔ k.Coprime n := by
  refine ⟨fun h => ?_, parts_partition_finRotate_pow hn⟩
  have hord : orderOf (finRotate n ^ k) = n := by
    rw [← lcm_parts_partition, h, Multiset.lcm_singleton, normalize_eq]
  rw [orderOf_pow, orderOf_finRotate hn, Nat.div_eq_self] at hord
  exact Nat.Coprime.symm (hord.resolve_left hn)

/-- Cyclic rotation has one orbit when the ordinal is nonempty, and none otherwise. -/
@[simp]
theorem orbitCount_finRotate (n : ℕ) : orbitCount (finRotate n) = if n = 0 then 0 else 1 := by
  split_ifs with hn
  · subst hn
    rw [orbitCount_eq_card_parts_partition, parts_partition_of_isEmpty, Multiset.card_zero]
  · rw [orbitCount_eq_card_parts_partition, parts_partition_finRotate hn, Multiset.card_singleton]

/-- **A permutation with one orbit is cyclic rotation in a suitable numbering.** A permutation
of a finite type with a single orbit is carried to cyclic rotation by some equivalence of the
type with `Fin n`. -/
theorem exists_equiv_permCongr_eq_finRotate {α : Type*} [Fintype α] {σ : Perm α}
    (hσ : orbitCount σ = 1) : ∃ e : α ≃ Fin (Fintype.card α), e.permCongr σ = finRotate _ := by
  classical
  set n := Fintype.card α
  let e₀ := Fintype.equivFin α
  have hn : n ≠ 0 := by
    intro hn
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp hn
    rw [orbitCount_def, Nat.card_of_isEmpty] at hσ
    exact zero_ne_one hσ
  -- The numbered permutation has a single cycle through all `n` points, like the rotation.
  have hparts : (e₀.permCongr σ).partition.parts = {n} := by
    have hcard := orbitCount_eq_card_parts_partition (e₀.permCongr σ)
    rw [Equiv.orbitCount_permCongr, hσ, eq_comm, Multiset.card_eq_one] at hcard
    obtain ⟨m, hm⟩ := hcard
    have hsum := (e₀.permCongr σ).partition.parts_sum
    rw [hm, Multiset.sum_singleton, Fintype.card_fin] at hsum
    rw [hm, hsum]
  obtain ⟨c, hc⟩ := isConj_iff.mp (partition_eq_of_isConj.mpr
    (Nat.Partition.ext (hparts.trans (parts_partition_finRotate hn).symm)))
  refine ⟨e₀.trans c, Equiv.ext fun x => ?_⟩
  rw [← hc]
  simp [Perm.mul_apply]

/-- **The numbering that turns a permutation with one orbit into cyclic rotation is unique once the
number of one point is prescribed.** If a permutation `σ` of a type with `n` points has a single
orbit, then for every point `a` and every `i : Fin n` exactly one numbering of the points gives `a`
the number `i` and carries `σ` to cyclic rotation. -/
theorem existsUnique_equiv_permCongr_eq_finRotate {α : Type*} {n : ℕ} {σ : Perm α}
    (hσ : orbitCount σ = 1) (hn : Nat.card α = n) (a : α) (i : Fin n) :
    ∃! e : α ≃ Fin n, e a = i ∧ e.permCongr σ = finRotate n := by
  have : Finite α := Nat.finite_of_card_ne_zero (hn ▸ i.pos.ne')
  have := Fintype.ofFinite α
  obtain rfl : Fintype.card α = n := Nat.card_eq_fintype_card.symm.trans hn
  simp only [permCongr_eq_iff_semiconj]
  refine existsUnique_of_exists_of_unique ?_ fun e e' ⟨ha, he⟩ ⟨ha', he'⟩ ↦ ?_
  · -- Correct any such numbering by the power of the rotation that sends the number of `a` to `i`.
    obtain ⟨e, he⟩ := exists_equiv_permCongr_eq_finRotate hσ
    obtain ⟨k, hk⟩ := isCycleOn_finRotate.2 (Set.mem_univ (e a)) (Set.mem_univ i)
    exact ⟨e.trans (finRotate _ ^ k), hk, (e.permCongr_eq_iff_semiconj.1 he).trans fun x ↦
      Perm.congr_fun (Commute.zpow_self (finRotate _) k).eq x⟩
  · -- Both numberings send `(σ ^ k) a` to the image of `i` by the `k`-th power of the rotation.
    refine symm_bijective.injective (Equiv.ext fun j ↦ ?_)
    obtain ⟨k, rfl⟩ := isCycleOn_finRotate.2 (Set.mem_univ i) (Set.mem_univ j)
    have h : e ((σ ^ k) a) = (finRotate _ ^ k) i := by rw [he.perm_zpow_right k, ha]
    have h' : e' ((σ ^ k) a) = (finRotate _ ^ k) i := by rw [he'.perm_zpow_right k, ha']
    rw [e.symm_apply_eq.2 h.symm, e'.symm_apply_eq.2 h'.symm]

end TauCeti

namespace Equiv.Perm

/-- **Numbering a single cycle from a prescribed point.** If every point of a finite type with `n`
points lies on the cycle of the permutation `σ` through `x`, then the points can be numbered by
`ℤ/n` along that cycle starting from `x`: for some bijection `e : ZMod n ≃ α`, `e 0 = x` and
`σ (e k) = e (k + 1)`. This includes the case of a single fixed point. -/
theorem exists_equiv_zmod_of_forall_sameCycle {α : Type*} [Fintype α] {σ : Perm α} {x : α}
    (hx : ∀ y, σ.SameCycle x y) :
    ∃ e : ZMod (Fintype.card α) ≃ α, e 0 = x ∧ ∀ k, σ (e k) = e (k + 1) := by
  have : Nonempty α := ⟨x⟩
  have : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  have horbit := TauCeti.orbitCount_eq_one_of_forall_sameCycle
    (σ := σ) fun y z ↦ (hx y).symm.trans (hx z)
  obtain ⟨e, ⟨he₀, he⟩, -⟩ := TauCeti.existsUnique_equiv_permCongr_eq_finRotate horbit
    Nat.card_eq_fintype_card x 0
  refine ⟨(ZMod.finEquiv _).symm.toEquiv.trans e.symm, ?_, fun k ↦ ?_⟩ <;> apply e.injective
  · simp [he₀]
  · simp only [Equiv.trans_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,
      Equiv.apply_symm_apply, map_add, map_one]
    rw [← Equiv.permCongr_apply, he, finRotate_apply]

/-- The points of a finite set can be numbered by `ℤ/n`, `n` the number of points, along a cycle `σ`
that moves every point: for some bijection `e : ZMod n ≃ α`, `σ (e k) = e (k + 1)`. -/
theorem IsCycle.exists_equiv_zmod {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α}
    (hcyc : σ.IsCycle) (hsupp : σ.supportFinset.card = Fintype.card α) :
    ∃ e : ZMod (Fintype.card α) ≃ α, ∀ k, σ (e k) = e (k + 1) := by
  have hmove (y : α) : σ y ≠ y := mem_supportFinset_iff.1 <| by
    rw [Finset.eq_univ_of_card _ hsupp]
    exact Finset.mem_univ y
  obtain ⟨x₀, -, -⟩ := id hcyc
  obtain ⟨e, -, he⟩ := exists_equiv_zmod_of_forall_sameCycle
    fun y ↦ hcyc.sameCycle (hmove x₀) (hmove y)
  exact ⟨e, he⟩

end Equiv.Perm
