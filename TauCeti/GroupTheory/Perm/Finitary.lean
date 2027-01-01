/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.Perm.ClosureSwap
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Algebra.GroupAction.FiniteSupportPerm
import Mathlib.Data.ZMod.Basic
import TauCeti.GroupTheory.GroupAction.Orbit.Closure
import TauCeti.GroupTheory.Perm.Basic

/-!
# Pointwise stabilizers in the finitary symmetric group

For a set `s` of points, `fixingSubgroup (Equiv.Perm.finitary α) s` is the group of finitely
supported permutations of `α` fixing every point of `s`. This file proves the following facts about
it, the first when `s` has infinite complement.

* A permutation moving a point outside `s` has infinitely many conjugates under it
  (`Set.Infinite.infinite_range_conj_fixingSubgroup_finitary`). Its centralizer is therefore the
  group of permutations supported in `s`
  (`Set.Infinite.centralizer_fixingSubgroup_finitary`).
* If `s` is nonempty and `α` has at least `n ≥ 1` points, then some subgroup of order `n` meets it
  trivially (`Set.Nonempty.exists_natCard_eq_disjoint_fixingSubgroup_finitary`).

For `α = ℕ`, the group of finitely supported permutations supported in an interval `I` is generated
by the transpositions of neighbouring points of `I` (`Set.closure_finitarySwap_image`).

These facts control the group von Neumann algebra of the finitary symmetric group and the
inclusions of its tail subalgebras.
-/

public section

open MulAction Subgroup

namespace Equiv.Perm

variable {α : Type*}

/-- A finitely supported permutation lies in the pointwise stabilizer of `s` exactly when it fixes
every point of `s`. -/
theorem mem_fixingSubgroup_finitary_iff {s : Set α} {g : finitary α} :
    g ∈ fixingSubgroup (finitary α) s ↔ ∀ a ∈ s, (g : Perm α) a = a := by
  simp only [mem_fixingSubgroup_iff, Subgroup.smul_def, Perm.smul_def]

section Swap

variable [DecidableEq α]

/-- The transposition of `a` and `b`, as an element of the finitary symmetric group. -/
def finitarySwap (a b : α) : finitary α :=
  ⟨swap a b, mem_finitary.2 finite_compl_fixedBy_swap⟩

@[simp]
theorem coe_finitarySwap (a b : α) : (finitarySwap a b : Perm α) = swap a b := (rfl)

@[simp]
theorem finitarySwap_self (a : α) : finitarySwap a a = 1 :=
  Subtype.ext (by rw [coe_finitarySwap, swap_self, Subgroup.coe_one, one_def])

/-- The transposition of `a` and `b` does not depend on the order of the two points. -/
theorem finitarySwap_comm (a b : α) : finitarySwap a b = finitarySwap b a :=
  Subtype.ext (by rw [coe_finitarySwap, coe_finitarySwap, swap_comm])

@[simp]
theorem finitarySwap_eq_one_iff {a b : α} : finitarySwap a b = 1 ↔ a = b := by
  rw [Subtype.ext_iff, coe_finitarySwap, Subgroup.coe_one, swap_eq_one_iff]

@[simp]
theorem finitarySwap_inv (a b : α) : (finitarySwap a b)⁻¹ = finitarySwap a b :=
  Subtype.ext (by rw [Subgroup.coe_inv, coe_finitarySwap, swap_inv])

@[simp]
theorem finitarySwap_mul_self (a b : α) : finitarySwap a b * finitarySwap a b = 1 :=
  Subtype.ext (by simp)

/-- Two transpositions with a common point `b`, each moving `b`, satisfy the braid relation. -/
theorem finitarySwap_braid {a b c : α} (hab : a ≠ b) (hcb : c ≠ b) :
    finitarySwap a b * finitarySwap b c * finitarySwap a b =
      finitarySwap b c * finitarySwap a b * finitarySwap b c :=
  Subtype.ext (by simpa using TauCeti.swap_braid hab hcb)

/-- Transpositions of disjoint pairs of points commute. -/
theorem finitarySwap_mul_comm {a b c d : α} (h : [a, b, c, d].Nodup) :
    finitarySwap a b * finitarySwap c d = finitarySwap c d * finitarySwap a b :=
  Subtype.ext (by simpa using (disjoint_swap_swap h).commute.eq)

/-- The transposition of two points outside `s` fixes `s` pointwise. -/
theorem finitarySwap_mem_fixingSubgroup {s : Set α} {a b : α} (ha : a ∉ s) (hb : b ∉ s) :
    finitarySwap a b ∈ fixingSubgroup (finitary α) s :=
  mem_fixingSubgroup_finitary_iff.2 fun _ hc ↦ by
    rw [coe_finitarySwap,
      swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hc ha) (ne_of_mem_of_not_mem hc hb)]

end Swap

end Equiv.Perm

open Equiv Equiv.Perm

section Stabilizer

variable {α : Type*} {s : Set α}

/-- **Infinite conjugation orbits.** Let `s` be a set of points with infinite complement. A finitely
supported permutation that moves a point outside `s` has infinitely many conjugates under the
finitely supported permutations fixing `s` pointwise. -/
theorem Set.Infinite.infinite_range_conj_fixingSubgroup_finitary (hs : sᶜ.Infinite)
    {g : finitary α} {a : α} (ha : a ∉ s) (hga : (g : Perm α) a ≠ a) :
    (Set.range fun h : fixingSubgroup (finitary α) s ↦
      (h : finitary α) * g * (h : finitary α)⁻¹).Infinite := by
  classical
  intro hfin
  -- Together the conjugates of `g` move every point outside `s`.
  refine hs ((hfin.biUnion fun k _ ↦ mem_finitary.1 k.property).subset
    fun c hc ↦ Set.mem_biUnion ⟨⟨finitarySwap a c, finitarySwap_mem_fixingSubgroup ha hc⟩, rfl⟩ ?_)
  simpa [swap_apply_eq_iff] using hga

/-- For a set `s` of points with infinite complement, the centralizer of the finitely supported
permutations fixing `s` pointwise consists of the permutations supported in `s`. -/
theorem Set.Infinite.centralizer_fixingSubgroup_finitary (hs : sᶜ.Infinite) :
    Subgroup.centralizer (fixingSubgroup (finitary α) s : Set (finitary α)) =
      fixingSubgroup (finitary α) sᶜ := by
  refine le_antisymm
    (fun g hg ↦ mem_fixingSubgroup_finitary_iff.2 fun a ha ↦ by_contra fun hga ↦ ?_)
    fun g hg ↦ mem_centralizer_iff.2 fun h hh ↦ Subtype.ext ?_
  · refine hs.infinite_range_conj_fixingSubgroup_finitary ha hga
      ((Set.finite_singleton g).subset ?_)
    rintro _ ⟨h, rfl⟩
    simp [mem_centralizer_iff.1 hg h h.property]
  · refine (Equiv.Perm.Disjoint.commute fun a ↦ ?_).eq
    by_cases ha : a ∈ s
    · exact Or.inl (mem_fixingSubgroup_finitary_iff.1 hh a ha)
    · exact Or.inr (mem_fixingSubgroup_finitary_iff.1 hg a ha)

/-- For a nonempty set `s` of points of a type with at least `n ≠ 0` elements, the finitary
symmetric group has a subgroup of order `n` with no nontrivial element fixing `s` pointwise. -/
theorem Set.Nonempty.exists_natCard_eq_disjoint_fixingSubgroup_finitary (hs : s.Nonempty)
    {n : ℕ} [NeZero n] (hn : n ≤ ENat.card α) :
    ∃ K : Subgroup (finitary α),
      Nat.card K = n ∧ Disjoint (fixingSubgroup (finitary α) s) K := by
  classical
  obtain ⟨a, ha⟩ := hs
  -- Let a cyclic group of order `n` act by translations on a copy of itself through `a`.
  let C := Multiplicative (ZMod n)
  have : Finite C := .of_equiv (ZMod n) Multiplicative.ofAdd
  have hC : Nat.card C = n := (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod n)
  obtain ⟨f'⟩ : Nonempty (Fin n ↪ α) := by
    simpa [← Cardinal.lift_mk_le', ← Cardinal.natCast_le_toENat] using hn
  let f : C ↪ α := (Finite.equivFinOfCardEq hC).toEmbedding.trans f'
  let e : C ↪ α := f.trans (swap (f 1) a).toEmbedding
  have he : e 1 = a := by simp [e]
  let φ : C →* finitary α := ((viaEmbeddingHom e).comp (toPermHom C C)).codRestrict (finitary α)
    fun c ↦ mem_finitary.2 <| by
      rw [MonoidHom.comp_apply, viaEmbeddingHom_apply, compl_fixedBy_viaEmbedding]
      exact (Set.toFinite _).image _
  have hφ (c : C) : (φ c : Perm α) a = e c := by
    have h : (φ c : Perm α) = (toPermHom C C c).viaEmbedding e := by
      simp only [φ, MonoidHom.codRestrict_apply, MonoidHom.comp_apply, viaEmbeddingHom_apply]
    rw [h, ← he, viaEmbedding_apply, toPermHom_apply, toPerm_apply, smul_eq_mul, mul_one]
  have hinj : Function.Injective φ := fun c d hcd ↦ e.injective (by rw [← hφ, ← hφ, hcd])
  refine ⟨φ.range, ?_, disjoint_def.2 ?_⟩
  · rw [← Nat.card_congr (φ.ofInjective hinj).toEquiv]
    exact hC
  · rintro _ hg ⟨c, rfl⟩
    have hc : e c = e 1 := by rw [← hφ, he]; exact mem_fixingSubgroup_finitary_iff.1 hg a ha
    rw [e.injective hc, map_one]

end Stabilizer

/-- **Generation by adjacent transpositions.** For an interval `I` of `ℕ`, the transpositions
`(i i+1)` of neighbouring points of `I` generate the group of finitely supported permutations of `ℕ`
that are supported in `I`. -/
theorem Set.closure_finitarySwap_image (I : Set ℕ) [I.OrdConnected] :
    Subgroup.closure ((fun i : ℕ ↦ finitarySwap i (i + 1)) '' {i | i ∈ I ∧ i + 1 ∈ I}) =
      fixingSubgroup (finitary ℕ) Iᶜ := by
  refine le_antisymm ((closure_le _).2 ?_) fun g hg ↦ ?_
  · rintro _ ⟨i, hi, rfl⟩
    exact finitarySwap_mem_fixingSubgroup (Set.notMem_compl_iff.2 hi.1)
      (Set.notMem_compl_iff.2 hi.2)
  let S : Set (Perm ℕ) := (fun i ↦ swap i (i + 1)) '' {i | i ∈ I ∧ i + 1 ∈ I}
  have hS : ∀ f ∈ S, f.IsSwap := by rintro _ ⟨i, -, rfl⟩; exact ⟨i, i + 1, by omega, rfl⟩
  -- The transpositions act transitively on `I`.
  have horbit {i j : ℕ} (hij : i ≤ j) (hi : i ∈ I) (hj : j ∈ I) : j ∈ orbit (closure S) i := by
    induction j, hij using Nat.le_induction with
    | base => exact mem_orbit_self i
    | succ j hij ih =>
      have hjI : j ∈ I := Set.OrdConnected.out ‹_› hi hj ⟨hij, j.le_succ⟩
      simpa using smul_mem_orbit_closure (S := S) ⟨j, ⟨hjI, hj⟩, rfl⟩ (ih hjI)
  have hfix (i : ℕ) (hi : i ∉ I) : (g : Perm ℕ) i = i := mem_fixingSubgroup_finitary_iff.1 hg i hi
  have hgS : (g : Perm ℕ) ∈ closure S := by
    refine (mem_closure_isSwap hS).2 ⟨mem_finitary.1 g.property, fun i ↦ ?_⟩
    by_cases hi : i ∈ I
    · have hgi : (g : Perm ℕ) i ∈ I :=
        by_contra fun h ↦ h (by rwa [(g : Perm ℕ).injective (hfix _ h)])
      rcases le_total i ((g : Perm ℕ) i) with h | h
      · exact horbit h hi hgi
      · exact mem_orbit_symm.1 (horbit h hgi hi)
    · rw [hfix i hi]
      exact mem_orbit_self i
  have himage : S = (finitary ℕ).subtype ''
      ((fun i : ℕ ↦ finitarySwap i (i + 1)) '' {i | i ∈ I ∧ i + 1 ∈ I}) := by
    rw [Set.image_image]
    simp [S]
  rw [himage, ← MonoidHom.map_closure] at hgS
  exact (mem_map_iff_mem (subtype_injective _)).1 hgS
