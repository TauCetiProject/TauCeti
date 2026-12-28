/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Fintype.Vector
public import Mathlib.GroupTheory.Perm.DomMulAct
public import TauCeti.Algebra.GroupAction.OrbitsMeeting
public import TauCeti.Order.Partition.Fibre
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Sym.Card
import TauCeti.Combinatorics.Enumerative.ExponentialFormula.SetPartitions
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.GroupTheory.Perm.FiberSubgroup

/-!
# The twelvefold way: maps between finite sets up to relabelling

Let `N` and `X` be finite types with `n` and `m` elements. The permutations of `N` act on the maps
`N → X` by precomposition (Mathlib's action of `(Equiv.Perm N)ᵈᵐᵃ`), those of `X` by
postcomposition, and the two actions commute, so their product acts too
(`TauCeti.relabelAction`). This file identifies the orbits of the three actions and counts them,
together with the orbits of injections and of surjections. These are the last three rows of
Stanley's twelvefold way.

* **Source relabelled** (`TauCeti.exists_equiv_orbits_source`). Two maps lie in one orbit of
  `Perm N` exactly when they have the same multiset of values, and every multiset of `n` elements of
  `X` occurs, so the orbits are the elements of `Sym X n`.
* **Target relabelled** (`TauCeti.exists_equiv_orbits_target`). Two maps lie in one orbit of
  `Perm X` exactly when they have the same fibre partition, and the fibre partitions are the
  partitions of `N` into at most `m` blocks.
* **Both relabelled** (`TauCeti.exists_equiv_orbits_both`). Two maps lie in one orbit of the
  product exactly when they have the same fibre sizes, and the fibre sizes are the partitions of the
  integer `n` into at most `m` parts.

Injectivity and surjectivity are read off these invariants: a map is injective exactly when its
values have no repetition, when its fibre partition is the partition into singletons, and when
its fibre sizes are all `1`; it is surjective exactly when every element of `X` is a value, when
its fibre partition has `m` blocks, and when it has `m` fibre sizes. With `p_k(n)` the number of
partitions of `n` into `k` parts and `[n ≤ m]` equal to `1` if `n ≤ m` and `0` otherwise, the
numbers of orbits `TauCeti.orbitsMeeting` are therefore:

| Relabelled | All maps | Injections | Surjections |
|---|---|---|---|
| source | `multichoose(m, n)` | `C(m, n)` | `multichoose(m, n - m)` if `m ≤ n`, else `0` |
| target | `S(n, 0) + ⋯ + S(n, m)` | `[n ≤ m]` | `S(n, m)` |
| both | `p₀(n) + ⋯ + p_m(n)` | `[n ≤ m]` | `p_m(n)` |

(`TauCeti.orbitsMeeting_source`, `TauCeti.orbitsMeeting_target`, `TauCeti.orbitsMeeting_both`).
The surjections with the source relabelled correspond to the multisets containing every element of
`X`, which are `univ` plus a multiset of `n - m` elements. The counts with the target relabelled
use that `S(n, k)` counts the partitions of an `n`-element set into `k` blocks
(`Finset.card_finpartition_filter_card_parts`).

## Main declarations

* `TauCeti.relabelAction`: the action of `(Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X` on `N → X`.
* `TauCeti.orbitRel_domMulAct_iff_map_univ_eq`, `TauCeti.orbitRel_perm_iff_fibrePartition_eq`,
  `TauCeti.orbitRel_relabel_iff_fibreSizes_eq`: the orbits of the three actions.
* `TauCeti.exists_equiv_orbits_source`, `TauCeti.exists_equiv_orbits_target`,
  `TauCeti.exists_equiv_orbits_both`: the three identifications of the orbits.
* `TauCeti.orbitsMeeting_source`, `TauCeti.orbitsMeeting_target`, `TauCeti.orbitsMeeting_both`:
  the nine entries of the table.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §1.9 (the Twelvefold Way, table p. 81).
-/

public section

open Finset Function MulAction

namespace TauCeti

section Action

variable (N X : Type*)

/-- **Relabelling source and target**: the permutations of `N` act on the maps `N → X` by
precomposition and those of `X` by postcomposition, and these actions commute, so their product
acts by `((u, v) • f) a = v (f (u⁻¹ a))`, with `u` read in `Equiv.Perm N` through
`DomMulAct.mk.symm`. This is Mathlib's product of two commuting actions; Mathlib makes the general
construction no instance, to avoid diamonds, so it is a local instance where it is used. -/
abbrev relabelAction : MulAction ((Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X) (N → X) :=
  MulAction.prodOfSMulCommClass _ _ _

attribute [local instance] relabelAction

variable {N X}

/-- A pair of permutations acts on a map by its two components in turn. -/
theorem relabelAction_smul_def (p : (Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X) (f : N → X) :
    p • f = p.1 • p.2 • f :=
  rfl

/-- A pair of permutations acts on a map by precomposing with the first and postcomposing with the
second. -/
theorem relabelAction_smul_apply (p : (Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X) (f : N → X) (a : N) :
    (p • f) a = p.2 (f (DomMulAct.mk.symm p.1 a)) :=
  rfl

/-- Two maps in one orbit of the permutations of the source lie in one orbit of the relabelling
action. -/
theorem orbitRel_relabel_of_domMulAct {f g : N → X} (h : orbitRel (Equiv.Perm N)ᵈᵐᵃ (N → X) f g) :
    orbitRel ((Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X) (N → X) f g := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨(u, 1), by beta_reduce; rw [relabelAction_smul_def, one_smul]⟩

/-- Two maps in one orbit of the permutations of the target lie in one orbit of the relabelling
action. -/
theorem orbitRel_relabel_of_perm {f g : N → X} (h : orbitRel (Equiv.Perm X) (N → X) f g) :
    orbitRel ((Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X) (N → X) f g := by
  obtain ⟨v, rfl⟩ := h
  exact ⟨(1, v), by beta_reduce; rw [relabelAction_smul_def, one_smul]⟩

/-- Two maps lie in one orbit of the relabelling action exactly when one of them lies in the orbit
of the permutations of the source of a map in the orbit of the other under the permutations of the
target. -/
theorem orbitRel_relabel_iff {f g : N → X} :
    orbitRel ((Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X) (N → X) f g ↔
      ∃ h : N → X,
        orbitRel (Equiv.Perm N)ᵈᵐᵃ (N → X) f h ∧ orbitRel (Equiv.Perm X) (N → X) h g := by
  refine ⟨fun ⟨⟨u, v⟩, huv⟩ => ⟨v • g, ⟨u, (relabelAction_smul_def (u, v) g).symm.trans huv⟩,
    ⟨v, rfl⟩⟩, fun ⟨h, hfh, hhg⟩ => ?_⟩
  exact (orbitRel _ _).trans (orbitRel_relabel_of_domMulAct hfh) (orbitRel_relabel_of_perm hhg)

end Action

/-- If a surjective map `φ` identifies the same elements as the orbits of an action, the orbits
are identified with the target of `φ`. -/
private theorem exists_equiv_orbitRel_quotient {G T β : Type*} [Group G] [MulAction G T]
    {φ : T → β} (hφ : ∀ s t, orbitRel G T s t ↔ φ s = φ t) (hsurj : Surjective φ) :
    ∃ e : orbitRel.Quotient G T ≃ β, ∀ t, e (Quotient.mk _ t) = φ t :=
  ⟨(Quotient.congrRight fun s t => (hφ s t).trans Setoid.ker_def.symm).trans
    (Setoid.quotientKerEquivOfSurjective φ hsurj), fun _ => rfl⟩

/-- The subtype of a subtype cut out by being one fixed element `a` has one element if `a` lies in
the subtype, and none otherwise. -/
private theorem natCard_subtype_val_eq {α : Type*} {r : α → Prop} (a : α) [Decidable (r a)] :
    Nat.card {x : {x // r x} // x.val = a} = if r a then 1 else 0 := by
  rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter r (· = a))]
  split_ifs with h
  · exact Nat.card_eq_one_iff_exists.2 ⟨⟨a, h, rfl⟩, fun ⟨_, _, hx⟩ => Subtype.ext hx⟩
  · have : IsEmpty {x // r x ∧ x = a} := ⟨fun ⟨_, hx, hxa⟩ => h (hxa ▸ hx)⟩
    exact Nat.card_of_isEmpty

variable {N X : Type*} [Fintype N]

/-! ### The source relabelled -/

section Source

/-- **Maps up to relabelling the source**: two maps out of a finite type lie in one orbit of the
permutations of the source exactly when they have the same multiset of values. -/
theorem orbitRel_domMulAct_iff_map_univ_eq {f g : N → X} :
    orbitRel (Equiv.Perm N)ᵈᵐᵃ (N → X) f g ↔ univ.val.map f = univ.val.map g := by
  rw [orbitRel_apply, mem_orbit_domMulAct_iff]
  refine ⟨?_, fun h => Function.exists_perm_of_map_univ_eq h⟩
  rintro ⟨σ, rfl⟩
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

variable (N X)

/-- **Source relabelled**: sending a map to its multiset of values identifies the orbits of the
permutations of `N` on the maps `N → X` with the multisets of `#N` elements of `X`. -/
theorem exists_equiv_orbits_source :
    ∃ e : orbitRel.Quotient (Equiv.Perm N)ᵈᵐᵃ (N → X) ≃ Sym X (Fintype.card N),
      ∀ f : N → X, (e (Quotient.mk _ f) : Multiset X) = univ.val.map f := by
  obtain ⟨e, he⟩ := exists_equiv_orbitRel_quotient (G := (Equiv.Perm N)ᵈᵐᵃ)
    (φ := fun f : N → X => (⟨univ.val.map f, by simp⟩ : Sym X (Fintype.card N)))
    (fun f g => by
      rw [orbitRel_domMulAct_iff_map_univ_eq]
      exact ⟨fun h => Sym.ext h, congrArg Subtype.val⟩)
    fun s => by
      obtain ⟨f, hf⟩ := Multiset.exists_map_univ_eq (X := N) (s : Multiset X) s.property
      exact ⟨f, Sym.ext hf⟩
  exact ⟨e, fun f => congrArg Subtype.val (he f)⟩

variable {N X} [Fintype X]

/-- The multisets of `n` elements of `X` without repetition are the `n`-element subsets of `X`. -/
private theorem natCard_sym_nodup (n : ℕ) :
    Nat.card {s : Sym X n // (s : Multiset X).Nodup} = (Fintype.card X).choose n := by
  classical
  rw [← Fintype.card_finset_len, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun s := ⟨⟨s.val, s.property⟩, s.val.property⟩
      invFun t := ⟨⟨t.val.val, t.property⟩, t.val.nodup⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- The multisets of `n` elements of `X` containing every element of `X` are `univ` plus a
multiset of `n - #X` elements; there are none if `n < #X`. -/
private theorem natCard_sym_forall_mem (n : ℕ) :
    Nat.card {s : Sym X n // ∀ x, x ∈ (s : Multiset X)} =
      if Fintype.card X ≤ n then (Fintype.card X).multichoose (n - Fintype.card X) else 0 := by
  classical
  -- A multiset contains every element of `X` exactly when it contains `univ`.
  have hle (s : Multiset X) : (∀ x, x ∈ s) ↔ univ.val ≤ s := by
    rw [Multiset.le_iff_subset univ.nodup]
    exact ⟨fun h x _ => h x, fun h x => h (mem_univ x)⟩
  split_ifs with hn
  · rw [← Sym.card_sym_eq_multichoose, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun s := ⟨(s.val : Multiset X) - univ.val, by
          rw [Multiset.card_sub ((hle _).1 s.property), Sym.card_coe, card_val, card_univ]⟩
        invFun t := ⟨⟨univ.val + (t : Multiset X), by rw [Multiset.card_add, Sym.card_coe,
          card_val, card_univ, Nat.add_sub_cancel' hn]⟩, (hle _).2 (Multiset.le_add_right _ _)⟩
        left_inv s := Subtype.ext (Sym.ext (add_tsub_cancel_of_le ((hle _).1 s.property)))
        right_inv t := Sym.ext (add_tsub_cancel_left _ _) }
  · have : IsEmpty {s : Sym X n // ∀ x, x ∈ (s : Multiset X)} := ⟨fun s => hn <| by
      have h := Multiset.card_le_card ((hle _).1 s.property)
      rwa [Sym.card_coe, card_val, card_univ] at h⟩
    exact Nat.card_of_isEmpty

variable (N X)

/-- **The twelvefold way, source relabelled** (Stanley, §1.9, entries 4, 5 and 6): up to
permutations of `N`, the maps `N → X` number `multichoose(m, n)`, the injections `C(m, n)` and the
surjections `multichoose(m, n - m)` if `m ≤ n` and `0` otherwise, where `n = #N` and `m = #X`. -/
theorem orbitsMeeting_source :
    orbitsMeeting (Equiv.Perm N)ᵈᵐᵃ (fun _ : N → X => True) =
        (Fintype.card X).multichoose (Fintype.card N) ∧
      orbitsMeeting (Equiv.Perm N)ᵈᵐᵃ (fun f : N → X => f.Injective) =
        (Fintype.card X).choose (Fintype.card N) ∧
      orbitsMeeting (Equiv.Perm N)ᵈᵐᵃ (fun f : N → X => f.Surjective) =
        if Fintype.card X ≤ Fintype.card N then
          (Fintype.card X).multichoose (Fintype.card N - Fintype.card X) else 0 := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_orbits_source N X
  refine ⟨?_, ?_, ?_⟩
  · rw [orbitsMeeting_true, Nat.card_congr e, Nat.card_eq_fintype_card,
      Sym.card_sym_eq_multichoose]
  · rw [orbitsMeeting_eq_natCard_of_equiv e (Q := fun s => (s : Multiset X).Nodup) fun f => by
      rw [he, Fintype.nodup_map_univ_iff_injective], natCard_sym_nodup]
  · rw [orbitsMeeting_eq_natCard_of_equiv e (Q := fun s => ∀ x, x ∈ (s : Multiset X)) fun f => by
      simp only [he, Multiset.mem_map, mem_val, mem_univ, true_and, Surjective],
      natCard_sym_forall_mem]

end Source

/-! ### The target relabelled -/

section Target

variable [DecidableEq N] [DecidableEq X]

/-- **Maps up to relabelling the target**: two maps into a finite type lie in one orbit of the
permutations of the target exactly when they have the same fibre partition. -/
theorem orbitRel_perm_iff_fibrePartition_eq [Finite X] {f g : N → X} :
    orbitRel (Equiv.Perm X) (N → X) f g ↔ fibrePartition f = fibrePartition g := by
  refine ⟨fun ⟨τ, hτ⟩ => ?_, fun h => ?_⟩
  · rw [← hτ, fibrePartition_eq_iff]
    exact fun a b => τ.injective.eq_iff
  have hfg := fibrePartition_eq_iff.1 h
  -- On the values of `g`, send `g a` to `f a`; this is well defined and injective because `f` and
  -- `g` identify the same points, and it extends to a permutation `τ` of `X` with `τ • g = f`.
  let ψ : Set.range g → Set.range f := fun x => ⟨f x.property.choose, x.property.choose, rfl⟩
  have hψ (a : N) : ψ ⟨g a, a, rfl⟩ = ⟨f a, a, rfl⟩ :=
    Subtype.ext ((hfg _ a).2 (Exists.choose_spec (p := fun b => g b = g a) ⟨a, rfl⟩))
  have hbij : Bijective ψ := by
    refine ⟨fun ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ hab => ?_, fun ⟨_, a, rfl⟩ => ⟨⟨g a, a, rfl⟩, hψ a⟩⟩
    rw [hψ, hψ] at hab
    exact Subtype.ext ((hfg a b).1 (congrArg Subtype.val hab))
  classical
  have := Fintype.ofFinite X
  refine ⟨(Equiv.ofBijective ψ hbij).extendSubtype, funext fun a => ?_⟩
  beta_reduce
  rw [Pi.smul_apply, Equiv.Perm.smul_def, Equiv.extendSubtype_apply_of_mem _ _ ⟨a, rfl⟩]
  exact congrArg Subtype.val (hψ a)

variable [Fintype X]

variable (N X)

/-- **Target relabelled**: sending a map to its fibre partition identifies the orbits of the
permutations of `X` on the maps `N → X` with the partitions of `N` into at most `#X` blocks. -/
theorem exists_equiv_orbits_target :
    ∃ e : orbitRel.Quotient (Equiv.Perm X) (N → X) ≃
        {P : Finpartition (univ : Finset N) // #P.parts ≤ Fintype.card X},
      ∀ f : N → X, (e (Quotient.mk _ f)).val = fibrePartition f := by
  obtain ⟨e, he⟩ := exists_equiv_orbitRel_quotient (G := Equiv.Perm X)
    (φ := fun f : N → X => (⟨fibrePartition f, card_parts_fibrePartition_le f⟩ :
      {P : Finpartition (univ : Finset N) // #P.parts ≤ Fintype.card X}))
    (fun f g => by rw [orbitRel_perm_iff_fibrePartition_eq, Subtype.ext_iff])
    fun ⟨P, hP⟩ => by
      -- Label the blocks of `P` injectively by elements of `X`.
      obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := P.parts) (β := X)
        (by rwa [Fintype.card_coe])
      exact ⟨Finpartition.labelMap ι,
        Subtype.ext (Finpartition.fibrePartition_labelMap ι.injective)⟩
  exact ⟨e, fun f => by rw [he]⟩

/-- The partitions of `N` into at most `m` blocks number `S(n, 0) + ⋯ + S(n, m)`, where
`n = #N`. -/
private theorem natCard_finpartition_card_parts_le (m : ℕ) :
    Nat.card {P : Finpartition (univ : Finset N) // #P.parts ≤ m} =
      ∑ k ∈ range (m + 1), Nat.stirlingSecond (Fintype.card N) k := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_eq_sum_card_fiberwise (f := fun P : Finpartition (univ : Finset N) => #P.parts)
      (t := range (m + 1)) fun P hP => mem_range.2 (Nat.lt_succ_of_le (by simpa using hP))]
  refine sum_congr rfl fun k hk => ?_
  have h : univ.filter (fun P : Finpartition (univ : Finset N) => #P.parts ≤ m ∧ #P.parts = k) =
      univ.filter fun P : Finpartition (univ : Finset N) => #P.parts = k :=
    filter_congr fun P _ => ⟨fun h => h.2, fun h => ⟨h ▸ Nat.le_of_lt_succ (mem_range.1 hk), h⟩⟩
  rw [filter_filter, h, Finset.card_finpartition_filter_card_parts, card_univ]

omit [DecidableEq N] [DecidableEq X] in
/-- **The twelvefold way, target relabelled** (Stanley, §1.9, entries 7, 8 and 9): up to
permutations of `X`, the maps `N → X` number `S(n, 0) + ⋯ + S(n, m)`, the injections `1` if `n ≤ m`
and `0` otherwise, and the surjections `S(n, m)`, where `n = #N` and `m = #X`. -/
theorem orbitsMeeting_target :
    orbitsMeeting (Equiv.Perm X) (fun _ : N → X => True) =
        ∑ k ∈ range (Fintype.card X + 1), Nat.stirlingSecond (Fintype.card N) k ∧
      orbitsMeeting (Equiv.Perm X) (fun f : N → X => f.Injective) =
        (if Fintype.card N ≤ Fintype.card X then 1 else 0) ∧
      orbitsMeeting (Equiv.Perm X) (fun f : N → X => f.Surjective) =
        Nat.stirlingSecond (Fintype.card N) (Fintype.card X) := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_orbits_target N X
  refine ⟨?_, ?_, ?_⟩
  · rw [orbitsMeeting_true, Nat.card_congr e, natCard_finpartition_card_parts_le]
  · rw [orbitsMeeting_eq_natCard_of_equiv e (Q := fun P => P.val = ⊥) fun f => by
      rw [he, fibrePartition_eq_bot_iff], natCard_subtype_val_eq, Finpartition.card_bot,
      card_univ]
  · rw [orbitsMeeting_eq_natCard_of_equiv e (Q := fun P => #P.val.parts = Fintype.card X)
      fun f => by rw [he, card_parts_fibrePartition_eq_card_iff],
      Nat.card_congr (Equiv.subtypeSubtypeEquivSubtype
        (q := fun P : Finpartition (univ : Finset N) => #P.parts = Fintype.card X) fun h => h.le),
      Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_finpartition_filter_card_parts,
      card_univ]

end Target

/-! ### Both relabelled -/

section Both

variable [Fintype X] [DecidableEq X]

/-- The sizes of all fibres of a map into `X`, zeros included, are its fibre sizes together with
one zero for each element of `X` that is not a value. -/
private theorem map_univ_card_fiber_eq (f : N → X) :
    univ.val.map (fun x => #{a | f a = x}) =
      fibreSizes f + Multiset.replicate (Fintype.card X - (fibreSizes f).card) 0 := by
  set s := univ.val.map fun x => #{a | f a = x}
  have hsplit := Multiset.filter_add_not (· ≠ 0) s
  have hzero : s.filter (fun j => ¬j ≠ 0) = Multiset.replicate (s.count 0) 0 := by
    simp_rw [not_not]
    exact Multiset.filter_eq' s 0
  have hcard : (fibreSizes f).card + s.count 0 = Fintype.card X := by
    rw [fibreSizes_def, ← Multiset.card_replicate (s.count 0) 0, ← hzero, ← Multiset.card_add,
      hsplit, Multiset.card_map, card_val, card_univ]
  have hk : Fintype.card X - (fibreSizes f).card = s.count 0 := by omega
  rw [hk, ← hzero, fibreSizes_def]
  exact hsplit.symm

/-- Maps with the same fibre sizes have the same sizes of all fibres, up to a permutation of the
target. -/
private theorem exists_perm_card_fiber_eq {f g : N → X} (h : fibreSizes f = fibreSizes g) :
    ∃ τ : Equiv.Perm X, ∀ x, #{a | g a = τ x} = #{a | f a = x} := by
  have hmap : univ.val.map (fun x => #{a | f a = x}) = univ.val.map (fun x => #{a | g a = x}) := by
    rw [map_univ_card_fiber_eq, map_univ_card_fiber_eq, h]
  obtain ⟨τ, hτ⟩ := Function.exists_perm_of_map_univ_eq hmap
  exact ⟨τ, congrFun hτ⟩

attribute [local instance] relabelAction

/-- **Maps up to relabelling source and target**: two maps between finite types lie in one orbit of
the relabelling action exactly when they have the same fibre sizes. -/
theorem orbitRel_relabel_iff_fibreSizes_eq {f g : N → X} :
    orbitRel ((Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X) (N → X) f g ↔ fibreSizes f = fibreSizes g := by
  classical
  rw [orbitRel_relabel_iff]
  refine ⟨fun ⟨h, hfh, hhg⟩ => ?_, fun hfg => ?_⟩
  · rw [fibreSizes_eq_of_map_univ_eq (orbitRel_domMulAct_iff_map_univ_eq.1 hfh),
      fibreSizes_eq_of_fibrePartition_eq (orbitRel_perm_iff_fibrePartition_eq.1 hhg)]
  -- Relabel the target of `g` so that its fibres have the sizes of those of `f`; the result has
  -- the multiset of values of `f`.
  obtain ⟨τ, hτ⟩ := exists_perm_card_fiber_eq hfg
  refine ⟨τ⁻¹ • g, orbitRel_domMulAct_iff_map_univ_eq.2 ?_, ⟨τ⁻¹, rfl⟩⟩
  refine Multiset.ext.2 fun x => ?_
  rw [← Function.occCount_eq_count_map_univ, ← Function.occCount_eq_count_map_univ,
    Function.occCount_eq_card_filter, Function.occCount_eq_card_filter, ← hτ x]
  congr 1
  refine filter_congr fun a _ => ?_
  rw [Pi.smul_apply, Equiv.Perm.smul_def, Equiv.Perm.inv_eq_iff_eq]

/-- The fibre sizes of a map out of `N`, as a partition of `#N`. -/
private def fibreSizesPartition (f : N → X) : (Fintype.card N).Partition where
  parts := fibreSizes f
  parts_pos := pos_of_mem_fibreSizes
  parts_sum := sum_fibreSizes f

/-- The parts of `fibreSizesPartition f` are the fibre sizes of `f`. -/
private theorem parts_fibreSizesPartition (f : N → X) :
    (fibreSizesPartition f).parts = fibreSizes f :=
  rfl

/-- Every partition of `#N` into at most `#X` parts is the partition into the fibre sizes of a map
`N → X`. -/
private theorem exists_fibreSizes_eq (μ : (Fintype.card N).Partition)
    (hμ : μ.parts.card ≤ Fintype.card X) : ∃ f : N → X, fibreSizes f = μ.parts := by
  -- Spread the parts of `μ`, padded with zeros, over the elements of `X`.
  obtain ⟨v, hv⟩ := Multiset.exists_map_univ_eq (X := X)
    (μ.parts + Multiset.replicate (Fintype.card X - μ.parts.card) 0)
    (by rw [Multiset.card_add, Multiset.card_replicate]; omega)
  -- The multiset of `X` in which every `x` occurs `v x` times has `#N` elements.
  let s : Multiset X := ∑ x, Multiset.replicate (v x) x
  have hs : s.card = Fintype.card N := by
    rw [Multiset.card_sum, ← μ.parts_sum]
    simp_rw [Multiset.card_replicate]
    rw [← sum_map_val, hv, Multiset.sum_add, Multiset.sum_replicate, smul_zero, add_zero]
  obtain ⟨f, hf⟩ := Multiset.exists_map_univ_eq (X := N) s hs
  have hfib (x : X) : #{a | f a = x} = v x := by
    classical
    rw [← Function.occCount_eq_card_filter, Function.occCount_eq_count_map_univ, hf,
      Multiset.count_sum', sum_eq_single x (fun y _ hy => by simp [Multiset.count_replicate, hy])
        (fun h => absurd (mem_univ x) h), Multiset.count_replicate_self]
  refine ⟨f, ?_⟩
  rw [fibreSizes_def]
  simp_rw [hfib]
  rw [hv, Multiset.filter_add, Multiset.filter_eq_self.2 fun j hj => (μ.parts_pos hj).ne',
    Multiset.filter_eq_nil.2 fun j hj => not_not.2 (Multiset.eq_of_mem_replicate hj), add_zero]

variable (N X)

/-- **Both relabelled**: sending a map to its fibre sizes identifies the orbits of the relabelling
action on the maps `N → X` with the partitions of the integer `#N` into at most `#X` parts. -/
theorem exists_equiv_orbits_both :
    ∃ e : orbitRel.Quotient ((Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X) (N → X) ≃
        {p : (Fintype.card N).Partition // p.parts.card ≤ Fintype.card X},
      ∀ f : N → X, (e (Quotient.mk _ f)).val.parts = fibreSizes f := by
  obtain ⟨e, he⟩ := exists_equiv_orbitRel_quotient (G := (Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X)
    (φ := fun f : N → X => (⟨fibreSizesPartition f, card_fibreSizes_le f⟩ :
      {p : (Fintype.card N).Partition // p.parts.card ≤ Fintype.card X}))
    (fun f g => by
      rw [orbitRel_relabel_iff_fibreSizes_eq, Subtype.ext_iff, Nat.Partition.ext_iff,
        parts_fibreSizesPartition, parts_fibreSizesPartition])
    fun ⟨μ, hμ⟩ => by
      obtain ⟨f, hf⟩ := exists_fibreSizes_eq μ hμ
      exact ⟨f, Subtype.ext (Nat.Partition.ext hf)⟩
  exact ⟨e, fun f => by rw [he]; rfl⟩

omit [DecidableEq X] in
/-- **The twelvefold way, both relabelled** (Stanley, §1.9, entries 10, 11 and 12): up to
permutations of `N` and of `X`, the maps `N → X` number `p₀(n) + ⋯ + p_m(n)`, the injections `1` if
`n ≤ m` and `0` otherwise, and the surjections `p_m(n)`, where `n = #N`, `m = #X` and `p_k(n)` is
the number of partitions of `n` into `k` parts. -/
theorem orbitsMeeting_both :
    orbitsMeeting ((Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X) (fun _ : N → X => True) =
        #{p : (Fintype.card N).Partition | p.parts.card ≤ Fintype.card X} ∧
      orbitsMeeting ((Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X) (fun f : N → X => f.Injective) =
        (if Fintype.card N ≤ Fintype.card X then 1 else 0) ∧
      orbitsMeeting ((Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X) (fun f : N → X => f.Surjective) =
        #{p : (Fintype.card N).Partition | p.parts.card = Fintype.card X} := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_orbits_both N X
  refine ⟨?_, ?_, ?_⟩
  · rw [orbitsMeeting_true, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · rw [orbitsMeeting_eq_natCard_of_equiv e (Q := fun p => p.val = Nat.Partition.ones _) fun f => by
      rw [injective_iff_forall_mem_fibreSizes_eq_one, Nat.Partition.eq_ones_iff, he],
      natCard_subtype_val_eq, Nat.Partition.ones_parts, Multiset.card_replicate]
  · rw [orbitsMeeting_eq_natCard_of_equiv e (Q := fun p => p.val.parts.card = Fintype.card X)
      fun f => by rw [he, card_fibreSizes_eq_card_iff],
      Nat.card_congr (Equiv.subtypeSubtypeEquivSubtype
        (q := fun p : (Fintype.card N).Partition => p.parts.card = Fintype.card X) fun h => h.le),
      Nat.card_eq_fintype_card, Fintype.card_subtype]

end Both

end TauCeti
