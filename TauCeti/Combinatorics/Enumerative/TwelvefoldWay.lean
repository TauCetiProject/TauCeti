/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Sym.Basic
public import Mathlib.GroupTheory.GroupAction.DomAct.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Data.Fintype.Fiber.Basic
public import TauCeti.Order.Partition.Fibre
public import TauCeti.Order.Setoid.Partition.Sizes
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Sym.Card
import Mathlib.Logic.Equiv.Fintype
import TauCeti.Combinatorics.Enumerative.ExponentialFormula.SetPartitions
import TauCeti.GroupTheory.Perm.DomMulAct

/-!
# Orbits of maps under relabelling and the Twelvefold Way

Permutations of a source type `N` act on `N → X` by precomposition through Mathlib's domain action
of `(Equiv.Perm N)ᵈᵐᵃ`, permutations of `X` act by postcomposition, and the two actions commute,
giving the combined action `TauCeti.relabelAction` of `(Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X`. For a
group `G` acting on `α`, `TauCeti.orbitsMeeting G P` counts the orbits containing an element
satisfying `P : α → Prop`.

When `N` and `X` are finite with `n = Nat.card N` and `m = Nat.card X`:

* **Source relabelled** (`TauCeti.sourceOrbitsEquivSym`, `TauCeti.sourceOrbitsEquivOccupancy`):
  orbits of `(Equiv.Perm N)ᵈᵐᵃ` biject with `Sym X n` via the multiset of values, equivalently with
  occupancy vectors `X → ℕ` summing to `n`. Injections correspond to `Nodup` multisets (`n`-element
  subsets of `X`) and surjections to vectors with positive entries.
* **Target relabelled** (`TauCeti.targetOrbitsEquivFinpartition`): orbits of `Equiv.Perm X` biject
  with partitions of `N` (`TauCeti.fibrePartition`) into at most `m` blocks; injections correspond
  to `⊥` and surjections to partitions with `m` blocks.
* **Both relabelled** (`TauCeti.bothOrbitsEquivPartition`): orbits of the product biject with
  integer partitions of `n` (`Setoid.sizesPartition`, whose parts are `TauCeti.fibreSizes`) into at
  most `m` parts; injections correspond to `TauCeti.Nat.Partition.ones n` and surjections to
  partitions with `m` parts.

Counting the orbits meeting `True`, `Function.Injective`, and `Function.Surjective` establishes all
nine orbit-counting entries (rows 2–4) of Stanley's Twelvefold Way (`orbitsMeeting_source_*`,
`orbitsMeeting_target_*`, `orbitsMeeting_both_*`).

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  Section 1.9, pp. 79–88, table p. 81 (the Twelvefold Way).
-/

public section

open Finset

namespace TauCeti

/-! ### Relabelling actions and orbit counts -/

/-- The commuting source-relabelling action of `(Equiv.Perm N)ᵈᵐᵃ` (precomposition) and
target-relabelling action of `Equiv.Perm X` (postcomposition) combine into an action of their
product on `N → X`. -/
@[instance_reducible]
def relabelAction (N X : Type*) : MulAction ((Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X) (N → X) :=
  MulAction.prodOfSMulCommClass (Equiv.Perm N)ᵈᵐᵃ (Equiv.Perm X) (N → X)

/-- Evaluating the combined relabelling action on a function `f : N → X`. -/
@[simp]
theorem relabelAction_smul_apply {N X : Type*} (g : (Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X)
    (f : N → X) (a : N) :
    letI := relabelAction N X
    (g • f) a = g.snd (f ((DomMulAct.mk.symm g.fst) a)) := by
  rw [relabelAction]; rfl

/-- The combined relabelling action conjugates `f` by precomposition and postcomposition. -/
theorem relabelAction_smul_eq {N X : Type*} (g : (Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X) (f : N → X) :
    letI := relabelAction N X
    g • f = ⇑g.snd ∘ f ∘ ⇑(DomMulAct.mk.symm g.fst) :=
  funext fun a => relabelAction_smul_apply g f a

/-- The number of orbits of a group `G` acting on `α` that contain at least one element satisfying
the predicate `P`. -/
noncomputable def orbitsMeeting (G : Type*) [Group G] {α : Type*} [MulAction G α]
    (P : α → Prop) : ℕ :=
  Nat.card {q : MulAction.orbitRel.Quotient G α //
    ∃ a, Quotient.mk (MulAction.orbitRel G α) a = q ∧ P a}

/-- Every orbit meets `True`, so `orbitsMeeting G (fun _ => True)` is the number of orbits. -/
theorem orbitsMeeting_true (G : Type*) [Group G] {α : Type*} [MulAction G α] :
    orbitsMeeting G (fun _ : α => True) = Nat.card (MulAction.orbitRel.Quotient G α) := by
  refine Nat.card_congr (Equiv.subtypeUnivEquiv fun q => ?_)
  obtain ⟨a, rfl⟩ := Quotient.exists_rep q
  exact ⟨a, rfl, trivial⟩

/-- If an equivalence identifies the orbits of `G` on `α` with `β` and transports `P` to `Q`, then
`orbitsMeeting G P` counts the elements of `β` satisfying `Q`. -/
theorem orbitsMeeting_eq_card_of_equiv {G α β : Type*} [Group G] [MulAction G α]
    {P : α → Prop} {Q : β → Prop} (e : MulAction.orbitRel.Quotient G α ≃ β)
    (hPQ : ∀ a, P a ↔ Q (e (Quotient.mk (MulAction.orbitRel G α) a))) :
    orbitsMeeting G P = Nat.card {b : β // Q b} := by
  refine Nat.card_congr (e.subtypeEquiv fun q => ?_)
  obtain ⟨a, rfl⟩ := Quotient.exists_rep q
  refine ⟨fun ⟨a', ha', hPa'⟩ => ha' ▸ (hPQ a').mp hPa', fun h => ⟨a, rfl, (hPQ a).mpr h⟩⟩

private theorem natCard_eq_one_of_eq {α : Type*} (a : α) (h : ∀ x : α, x = a) : Nat.card α = 1 := by
  have : Nonempty α := ⟨a⟩
  have : Subsingleton α := ⟨fun x y => (h x).trans (h y).symm⟩
  exact Nat.card_unique

/-! ### Source relabelling -/

private noncomputable def mapSym {N X : Type*} [Finite N] (f : N → X) : Sym X (Nat.card N) :=
  letI := Fintype.ofFinite N
  ⟨univ.val.map f, by simp [Nat.card_eq_fintype_card]⟩

private theorem bijective_lift_mapSym (N X : Type*) [Finite N] :
    Function.Bijective
      (@Quotient.lift (N → X) (Sym X (Nat.card N)) (MulAction.orbitRel (Equiv.Perm N)ᵈᵐᵃ (N → X))
        mapSym fun _ g h => by
        let _ := Fintype.ofFinite N
        obtain ⟨σ, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
        apply Subtype.ext; change univ.val.map (σ • g) = univ.val.map g
        rw [DomMulAct.perm_smul_eq_comp, ← Multiset.map_map, Multiset.map_univ_val_equiv]) := by
  let _ := Fintype.ofFinite N
  refine ⟨fun q₁ q₂ h => ?_, fun s => ?_⟩
  · obtain ⟨f, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨g, rfl⟩ := Quotient.exists_rep q₂
    obtain ⟨σ, hσ⟩ := Function.exists_perm_of_map_univ_eq (congrArg Subtype.val h)
    refine Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ?_))
    exact ⟨DomMulAct.mk σ, by rw [DomMulAct.perm_smul_eq_comp, Equiv.symm_apply_apply, hσ]⟩
  · obtain ⟨f, hf⟩ := Multiset.exists_map_univ_eq (X := N) s.val
      (s.property.trans Nat.card_eq_fintype_card)
    exact ⟨Quotient.mk _ f, Subtype.ext hf⟩

/-- **Source relabelling** (Twelvefold Way, row 2): the orbits of `(Equiv.Perm N)ᵈᵐᵃ` on `N → X`
biject with `Sym X (Nat.card N)` by sending a map to its multiset of values. -/
noncomputable def sourceOrbitsEquivSym (N X : Type*) [Finite N] :
    MulAction.orbitRel.Quotient (Equiv.Perm N)ᵈᵐᵃ (N → X) ≃ Sym X (Nat.card N) :=
  Equiv.ofBijective _ (bijective_lift_mapSym N X)

/-- Under `sourceOrbitsEquivSym`, the orbit of `f` goes to its multiset of values. -/
@[simp]
theorem coe_sourceOrbitsEquivSym_mk {N X : Type*} [Fintype N] (f : N → X) :
    ((sourceOrbitsEquivSym N X (Quotient.mk (MulAction.orbitRel (Equiv.Perm N)ᵈᵐᵃ (N → X)) f) :
      Sym X (Nat.card N)) : Multiset X) = univ.val.map f := by
  rw [sourceOrbitsEquivSym, Equiv.ofBijective_apply]
  change (@Finset.univ N (Fintype.ofFinite N)).val.map f = univ.val.map f
  exact congrArg (fun u : Finset N => u.val.map f)
    (congrArg (@Finset.univ N) (Subsingleton.elim _ _))

/-- The multiplicity of `x` in `sourceOrbitsEquivSym N X ⟦f⟧` is `Function.occCount f x`. -/
theorem count_sourceOrbitsEquivSym_mk {N X : Type*} [Finite N] [DecidableEq X]
    (f : N → X) (x : X) :
    ((sourceOrbitsEquivSym N X (Quotient.mk (MulAction.orbitRel (Equiv.Perm N)ᵈᵐᵃ (N → X)) f) :
      Sym X (Nat.card N)) : Multiset X).count x = Function.occCount f x := by
  let _ := Fintype.ofFinite N
  rw [coe_sourceOrbitsEquivSym_mk, Function.occCount_eq_count_map_univ]

/-- **Source relabelling via occupancy vectors**: the orbits of `(Equiv.Perm N)ᵈᵐᵃ` on `N → X`
biject with occupancy vectors `v : X → ℕ` summing to `Nat.card N`. -/
noncomputable def sourceOrbitsEquivOccupancy (N X : Type*) [Finite N] [Fintype X] :
    MulAction.orbitRel.Quotient (Equiv.Perm N)ᵈᵐᵃ (N → X) ≃
      {v : X → ℕ // ∑ x, v x = Nat.card N} :=
  letI := Classical.decEq X
  (sourceOrbitsEquivSym N X).trans (Sym.equivNatSumOfFintype X (Nat.card N))

/-- Under `sourceOrbitsEquivOccupancy`, the orbit of `f` goes to `x ↦ Function.occCount f x`. -/
@[simp]
theorem sourceOrbitsEquivOccupancy_mk {N X : Type*} [Finite N] [Fintype X]
    (f : N → X) (x : X) :
    (sourceOrbitsEquivOccupancy N X
      (Quotient.mk (MulAction.orbitRel (Equiv.Perm N)ᵈᵐᵃ (N → X)) f)).val x =
      Function.occCount f x := by
  let _ := Classical.decEq X
  rw [sourceOrbitsEquivOccupancy, Equiv.trans_apply, Sym.coe_equivNatSumOfFintype_apply_apply,
    count_sourceOrbitsEquivSym_mk]

/-- A map is injective iff its multiset of values under `sourceOrbitsEquivSym` is `Nodup`. -/
theorem injective_iff_nodup_sourceOrbitsEquivSym {N X : Type*} [Finite N] (f : N → X) :
    Function.Injective f ↔
      ((sourceOrbitsEquivSym N X
        (Quotient.mk (MulAction.orbitRel (Equiv.Perm N)ᵈᵐᵃ (N → X)) f) :
        Sym X (Nat.card N)) : Multiset X).Nodup := by
  let _ := Fintype.ofFinite N
  rw [coe_sourceOrbitsEquivSym_mk, Multiset.nodup_map_iff_inj_on univ.nodup]
  exact ⟨fun hf a _ b _ h => hf h, fun hf a b h => hf a (mem_univ a) b (mem_univ b) h⟩

/-- A map is surjective iff every `x : X` lies in its multiset of values. -/
theorem surjective_iff_forall_mem_sourceOrbitsEquivSym {N X : Type*} [Finite N] (f : N → X) :
    Function.Surjective f ↔
      ∀ x : X, x ∈ sourceOrbitsEquivSym N X
        (Quotient.mk (MulAction.orbitRel (Equiv.Perm N)ᵈᵐᵃ (N → X)) f) := by
  let _ := Fintype.ofFinite N
  simp only [← Sym.mem_coe, coe_sourceOrbitsEquivSym_mk, Multiset.mem_map, mem_val,
    mem_univ, true_and, Function.Surjective]

/-- A map is surjective iff every entry of its occupancy vector is positive. -/
theorem surjective_iff_forall_pos_sourceOrbitsEquivOccupancy {N X : Type*} [Finite N] [Fintype X]
    (f : N → X) :
    Function.Surjective f ↔
      ∀ x : X, 0 < (sourceOrbitsEquivOccupancy N X
        (Quotient.mk (MulAction.orbitRel (Equiv.Perm N)ᵈᵐᵃ (N → X)) f)).val x := by
  simp only [sourceOrbitsEquivOccupancy_mk, Function.occCount_pos, Function.Surjective]

/-- **Twelvefold Way, entry 4 (source relabelled, all maps)**: the number of orbits of
`(Equiv.Perm N)ᵈᵐᵃ` on `N → X` is `Nat.multichoose (Nat.card X) (Nat.card N)`. -/
theorem orbitsMeeting_source_all (N X : Type*) [Finite N] :
    orbitsMeeting (Equiv.Perm N)ᵈᵐᵃ (fun _ : N → X => True) =
      (Nat.card X).multichoose (Nat.card N) := by
  rw [orbitsMeeting_true, Nat.card_congr (sourceOrbitsEquivSym N X)]
  by_cases hX : Finite X
  · classical
    let _ := Fintype.ofFinite X
    rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_multichoose, Nat.card_eq_fintype_card (α := X)]
  · have : Infinite X := not_finite_iff_infinite.mp hX
    rw [Nat.card_eq_zero_of_infinite (α := X)]
    rcases isEmpty_or_nonempty N with hN | hN
    · rw [Nat.card_of_isEmpty (α := N), Nat.multichoose_zero_right]; exact Nat.card_unique
    · have hpos : 0 < Nat.card N := Nat.card_pos
      have hinj : Function.Injective (fun x : X => Sym.replicate (Nat.card N) x) := by
        intro x y hxy; dsimp only at hxy
        exact (Sym.mem_replicate.mp (hxy ▸ Sym.mem_replicate.mpr ⟨hpos.ne', rfl⟩)).right
      have : Infinite (Sym X (Nat.card N)) := Infinite.of_injective _ hinj
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [Nat.card_eq_zero_of_infinite, hk, Nat.multichoose_zero_succ]

private def nodupSymEquivFinset (X : Type*) (n : ℕ) :
    {s : Sym X n // (s : Multiset X).Nodup} ≃ {t : Finset X // #t = n} where
  toFun s := ⟨⟨s.val.val, s.property⟩, s.val.property⟩
  invFun t := ⟨⟨t.val.val, t.property⟩, t.val.nodup⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem infinite_finset_card_eq {X : Type*} [Infinite X] {n : ℕ} (hn : 0 < n) :
    Infinite {t : Finset X // #t = n} := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq X m
  have hS : ({x : X | x ∉ s} : Set X).Infinite :=
    (Set.infinite_univ.sdiff s.finite_toSet).mono fun _ (hx : _ ∈ Set.univ \ (s : Set X)) =>
      And.right hx
  have : Infinite {x : X // x ∉ s} := hS.to_subtype
  refine Infinite.of_injective (fun x : {x : X // x ∉ s} =>
      ⟨insert x.val s, by rw [card_insert_of_notMem x.property, hs]⟩) fun x y hxy => ?_
  have heq : insert x.val s = insert y.val s := congrArg Subtype.val hxy
  exact (mem_insert.mp (heq ▸ mem_insert_self x.val s)).elim Subtype.ext
    (fun h => absurd h x.property)

/-- **Twelvefold Way, entry 5 (source relabelled, injections)**: the number of orbits of
`(Equiv.Perm N)ᵈᵐᵃ` on injective maps `N → X` is `Nat.choose (Nat.card X) (Nat.card N)`. -/
theorem orbitsMeeting_source_injective (N X : Type*) [Finite N] :
    orbitsMeeting (Equiv.Perm N)ᵈᵐᵃ (Function.Injective (α := N) (β := X)) =
      (Nat.card X).choose (Nat.card N) := by
  rw [orbitsMeeting_eq_card_of_equiv (Q := fun s : Sym X (Nat.card N) => (s : Multiset X).Nodup)
      (sourceOrbitsEquivSym N X) injective_iff_nodup_sourceOrbitsEquivSym,
    Nat.card_congr (nodupSymEquivFinset X (Nat.card N))]
  by_cases hX : Finite X
  · let _ := Fintype.ofFinite X
    let e : {t : Finset X // #t = Nat.card N} ≃ (univ : Finset X).powersetCard (Nat.card N) :=
      { toFun t := ⟨t.val, mem_powersetCard.mpr ⟨subset_univ _, t.property⟩⟩
        invFun t := ⟨t.val, (mem_powersetCard.mp t.property).right⟩
        left_inv _ := rfl, right_inv _ := rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_powersetCard,
      card_univ, Nat.card_eq_fintype_card (α := X)]
  · have : Infinite X := not_finite_iff_infinite.mp hX
    rw [Nat.card_eq_zero_of_infinite (α := X)]
    rcases isEmpty_or_nonempty N with hN | hN
    · rw [Nat.card_of_isEmpty (α := N), Nat.choose_zero_right]
      exact natCard_eq_one_of_eq ⟨∅, card_empty⟩ fun t => Subtype.ext (card_eq_zero.mp t.property)
    · have hpos : 0 < Nat.card N := Nat.card_pos
      have : Infinite {t : Finset X // #t = Nat.card N} := infinite_finset_card_eq hpos
      rw [Nat.card_eq_zero_of_infinite, Nat.choose_eq_zero_of_lt hpos]

private def posOccupancyEquivOccupancy (X : Type*) [Fintype X] {n : ℕ}
    (hmn : Fintype.card X ≤ n) :
    {v : {v : X → ℕ // ∑ x, v x = n} // ∀ x, 0 < v.val x} ≃
      {w : X → ℕ // ∑ x, w x = n - Fintype.card X} where
  toFun v :=
    ⟨fun x => v.val.val x - 1, by
      have hle : ∀ x ∈ (univ : Finset X), 1 ≤ v.val.val x := fun x _ => v.property x
      simpa [v.val.property] using sum_tsub_distrib (f := v.val.val) (g := fun _ => 1) univ hle⟩
  invFun w :=
    ⟨⟨fun x => w.val x + 1, by
        rw [sum_add_distrib, w.property, sum_const, card_univ, smul_eq_mul, mul_one,
          Nat.sub_add_cancel hmn]⟩, fun _ => Nat.succ_pos _⟩
  left_inv v := Subtype.ext <| Subtype.ext <| funext fun x => Nat.sub_add_cancel (v.property x)
  right_inv w := Subtype.ext <| funext fun x => Nat.add_sub_cancel _ 1

/-- **Twelvefold Way, entry 6 (source relabelled, surjections)**: the number of orbits of
`(Equiv.Perm N)ᵈᵐᵃ` on surjective maps `N → X` is `Nat.multichoose m (n - m)` if `m ≤ n`, and `0`
otherwise, where `n = Nat.card N` and `m = Nat.card X`. -/
theorem orbitsMeeting_source_surjective (N X : Type*) [Finite N] [Finite X] :
    orbitsMeeting (Equiv.Perm N)ᵈᵐᵃ (Function.Surjective (α := N) (β := X)) =
      if Nat.card X ≤ Nat.card N then
        (Nat.card X).multichoose (Nat.card N - Nat.card X)
      else 0 := by
  classical
  let _ := Fintype.ofFinite X
  rw [orbitsMeeting_eq_card_of_equiv (Q := fun v => ∀ x, 0 < v.val x)
    (sourceOrbitsEquivOccupancy N X) surjective_iff_forall_pos_sourceOrbitsEquivOccupancy]
  split_ifs with hmn
  · have hmn' : Fintype.card X ≤ Nat.card N := by rwa [← Nat.card_eq_fintype_card]
    rw [Nat.card_congr (posOccupancyEquivOccupancy X hmn'),
      Nat.card_congr (Sym.equivNatSumOfFintype X _).symm, Nat.card_eq_fintype_card,
      Sym.card_sym_eq_multichoose, Nat.card_eq_fintype_card (α := X)]
  · have : IsEmpty {v : {v : X → ℕ // ∑ x, v x = Nat.card N} // ∀ x, 0 < v.val x} := ⟨fun v =>
      hmn (calc Nat.card X = ∑ _x : X, 1 := by simp [Nat.card_eq_fintype_card]
        _ ≤ ∑ x : X, v.val.val x := sum_le_sum fun x _ => v.property x
        _ = Nat.card N := v.val.property)⟩
    exact Nat.card_of_isEmpty

private def surjIdx {m : ℕ} (hm : 2 ≤ m) (k i : ℕ) : Fin m :=
  if i ≤ k then ⟨0, by omega⟩
  else if h : i - (k + 1) < m - 1 then ⟨i - (k + 1) + 1, by omega⟩
  else ⟨1, by omega⟩

private noncomputable def surjWitness {N X : Type*} [Infinite N] [Finite X] (hX : 2 ≤ Nat.card X)
    (k : ℕ) (a : N) : X :=
  letI := Classical.decPred fun x : N => ∃ i, Infinite.natEmbedding N i = x
  (Finite.equivFin X).symm (if h : ∃ i, Infinite.natEmbedding N i = a then surjIdx hX k h.choose
    else ⟨1, by omega⟩)

private theorem surjWitness_apply_emb {N X : Type*} [Infinite N] [Finite X] (hX : 2 ≤ Nat.card X)
    (k i : ℕ) :
    surjWitness hX k (Infinite.natEmbedding N i) = (Finite.equivFin X).symm (surjIdx hX k i) := by
  have h : ∃ j, Infinite.natEmbedding N j = Infinite.natEmbedding N i := ⟨i, rfl⟩
  simp only [surjWitness, dite_eq_left h, (Infinite.natEmbedding N).injective h.choose_spec]

private theorem surjWitness_surjective {N X : Type*} [Infinite N] [Finite X] (hX : 2 ≤ Nat.card X)
    (k : ℕ) : Function.Surjective (surjWitness (N := N) hX k) := by
  intro x
  obtain ⟨⟨j, hj⟩, rfl⟩ := (Finite.equivFin X).symm.surjective x
  rcases eq_or_ne j 0 with rfl | hj0
  · exact ⟨Infinite.natEmbedding N 0, by simp [surjWitness_apply_emb, surjIdx]⟩
  · refine ⟨Infinite.natEmbedding N (k + j), ?_⟩
    rw [surjWitness_apply_emb, surjIdx, ite_eq_right (by omega), dite_eq_left (by omega)]
    exact congrArg (Finite.equivFin X).symm (Fin.ext (by dsimp only; omega))

private theorem occCount_surjWitness_zero {N X : Type*} [Infinite N] [Finite X]
    (hX : 2 ≤ Nat.card X) (k : ℕ) :
    Function.occCount (surjWitness (N := N) hX k) ((Finite.equivFin X).symm ⟨0, by omega⟩) =
      k + 1 := by
  rw [Function.occCount_def]
  let g : Fin (k + 1) ≃ {a : N // surjWitness hX k a = (Finite.equivFin X).symm ⟨0, by omega⟩} :=
    Equiv.ofBijective
      (fun j => ⟨Infinite.natEmbedding N j.val, by
        simp [surjWitness_apply_emb, surjIdx, Nat.lt_succ_iff.mp j.isLt]⟩)
      ⟨fun i j hij => Fin.ext ((Infinite.natEmbedding N).injective (congrArg Subtype.val hij)),
       fun ⟨a, ha⟩ => by
        by_cases h : ∃ i, Infinite.natEmbedding N i = a
        · obtain ⟨i, rfl⟩ := h
          by_cases hik : i ≤ k
          · exact ⟨⟨i, Nat.lt_succ_of_le hik⟩, rfl⟩
          · rw [surjWitness_apply_emb, surjIdx, ite_eq_right hik] at ha
            split_ifs at ha <;>
              (have := congrArg Fin.val ((Finite.equivFin X).symm.injective ha);
                dsimp only at this; omega)
        · simp only [surjWitness, dite_eq_right h] at ha
          have := congrArg Fin.val ((Finite.equivFin X).symm.injective ha)
          dsimp only at this; omega⟩
  rw [← Nat.card_congr g, Nat.card_fin]

private theorem infinite_orbits_source_surjective (N X : Type*) [Infinite N] [Finite X]
    (hX : 2 ≤ Nat.card X) :
    Infinite {q : MulAction.orbitRel.Quotient (Equiv.Perm N)ᵈᵐᵃ (N → X) //
      ∃ f, Quotient.mk (MulAction.orbitRel (Equiv.Perm N)ᵈᵐᵃ (N → X)) f = q ∧
        Function.Surjective f} := by
  refine Infinite.of_injective
    (fun k => ⟨Quotient.mk _ (surjWitness hX k), surjWitness hX k, rfl,
      surjWitness_surjective hX k⟩) fun k l hkl => ?_
  obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
    (Quotient.exact (congrArg Subtype.val hkl)))
  let x₀ : X := (Finite.equivFin X).symm ⟨0, by omega⟩
  have hocc : Function.occCount (surjWitness (N := N) hX k) x₀ =
      Function.occCount (surjWitness (N := N) hX l) x₀ := by
    rw [← hσ, DomMulAct.perm_smul_eq_comp, Function.occCount_def, Function.occCount_def]
    exact Nat.card_congr ((DomMulAct.mk.symm σ).subtypeEquiv fun _ => Iff.rfl)
  rw [occCount_surjWitness_zero hX k, occCount_surjWitness_zero hX l] at hocc; omega

/-- **Twelvefold Way, entry 6 (binomial form)**: for nonempty `N` and finite nonempty `X`,
source-relabelled surjections `N → X` number `Nat.choose (Nat.card N - 1) (Nat.card X - 1)`. -/
theorem orbitsMeeting_source_surjective_eq_choose (N X : Type*) [Nonempty N] [Finite X]
    [Nonempty X] :
    orbitsMeeting (Equiv.Perm N)ᵈᵐᵃ (Function.Surjective (α := N) (β := X)) =
      (Nat.card N - 1).choose (Nat.card X - 1) := by
  by_cases hN : Finite N
  · rw [orbitsMeeting_source_surjective]
    have hNp : 1 ≤ Nat.card N := Nat.card_pos; have hXp : 1 ≤ Nat.card X := Nat.card_pos
    split_ifs with hmn
    · rw [Nat.multichoose_eq]
      have h1 : Nat.card X + (Nat.card N - Nat.card X) - 1 = Nat.card N - 1 := by omega
      have h2 : Nat.card N - 1 - (Nat.card N - Nat.card X) = Nat.card X - 1 := by omega
      rw [h1, ← Nat.choose_symm (by omega : Nat.card N - Nat.card X ≤ Nat.card N - 1), h2]
    · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  · have : Infinite N := not_finite_iff_infinite.mp hN
    rw [Nat.card_eq_zero_of_infinite (α := N), Nat.zero_sub]
    rcases lt_or_ge (Nat.card X) 2 with hX1 | hX2
    · have hcard : Nat.card X = 1 := by have := Nat.card_pos (α := X); omega
      have : Subsingleton X := Finite.card_le_one_iff_subsingleton.mp hcard.le
      let f0 : N → X := fun _ => Classical.arbitrary X
      rw [hcard, Nat.sub_self, Nat.choose_zero_right]
      have hsurj : Function.Surjective f0 := fun x => ⟨Classical.arbitrary N, Subsingleton.elim _ x⟩
      exact natCard_eq_one_of_eq ⟨Quotient.mk _ f0, f0, rfl, hsurj⟩ fun ⟨q, _⟩ => by
        obtain ⟨f, rfl⟩ := Quotient.exists_rep q
        exact Subtype.ext (congrArg (Quotient.mk _) (funext fun _ => Subsingleton.elim _ _))
    · have := infinite_orbits_source_surjective N X hX2
      rw [orbitsMeeting, Nat.card_eq_zero_of_infinite, Nat.choose_eq_zero_of_lt (by omega)]

/-! ### Target relabelling -/

private theorem exists_perm_comp_eq_of_ker_eq {N X : Type*} [Finite N] {f g : N → X}
    (h : Setoid.ker f = Setoid.ker g) : ∃ τ : Equiv.Perm X, ⇑τ ∘ f = g := by
  have : Finite (Quotient (Setoid.ker f)) := Quotient.finite _
  let gLift : Quotient (Setoid.ker f) → X :=
    Quotient.lift g fun a b hab => by have : (Setoid.ker g).r a b := h ▸ hab; exact this
  have hgInj : Function.Injective gLift := fun q₁ q₂ hq => by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨b, rfl⟩ := Quotient.exists_rep q₂
    exact Quotient.sound (h.symm ▸ hq)
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair (Setoid.kerLift f) gLift
    (Setoid.kerLift_injective f) hgInj
  exact ⟨τ, funext fun a => hτ (Quotient.mk _ a)⟩

private noncomputable def mapFibrePartition {N X : Type*} [Fintype N] [DecidableEq N] [Finite X]
    (f : N → X) : {P : Finpartition (univ : Finset N) // #P.parts ≤ Nat.card X} :=
  letI := Classical.decEq X
  ⟨fibrePartition f, by
    rw [card_parts_fibrePartition]
    exact (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq (Set.ncard_univ X)⟩

private theorem bijective_lift_mapFibrePartition (N X : Type*) [Fintype N] [DecidableEq N]
    [Finite X] :
    Function.Bijective
      (@Quotient.lift (N → X) {P : Finpartition (univ : Finset N) // #P.parts ≤ Nat.card X}
        (MulAction.orbitRel (Equiv.Perm X) (N → X)) mapFibrePartition fun _ g h => by
        let _ := Classical.decEq X
        obtain ⟨τ, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
        apply Subtype.ext; change fibrePartition (τ • g) = fibrePartition g
        exact fibrePartition_eq_iff.mpr fun _ _ => τ.injective.eq_iff) := by
  let _ := Classical.decEq X; let _ := Fintype.ofFinite X
  refine ⟨fun q₁ q₂ h => ?_, fun ⟨P, hP⟩ => ?_⟩
  · obtain ⟨f, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨g, rfl⟩ := Quotient.exists_rep q₂
    have hfp : fibrePartition f = fibrePartition g := congrArg Subtype.val h
    have hker : Setoid.ker g = Setoid.ker f := by
      rw [fibrePartition_eq_blocks_ker, fibrePartition_eq_blocks_ker, Setoid.blocks_inj] at hfp
      exact hfp.symm
    obtain ⟨τ, hτ⟩ := exists_perm_comp_eq_of_ker_eq hker
    exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨τ, hτ⟩))
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card P.parts ≤ Fintype.card X by simpa [Nat.card_eq_fintype_card] using hP)
    exact ⟨Quotient.mk _ (Finpartition.labelMap e),
      Subtype.ext (Finpartition.fibrePartition_labelMap e.injective)⟩

/-- **Target relabelling** (Twelvefold Way, row 3): the orbits of `Equiv.Perm X` on `N → X` biject
with finite partitions of `N` into at most `Nat.card X` blocks, via `TauCeti.fibrePartition`. -/
noncomputable def targetOrbitsEquivFinpartition (N X : Type*) [Fintype N] [DecidableEq N]
    [Finite X] :
    MulAction.orbitRel.Quotient (Equiv.Perm X) (N → X) ≃
      {P : Finpartition (univ : Finset N) // #P.parts ≤ Nat.card X} :=
  Equiv.ofBijective _ (bijective_lift_mapFibrePartition N X)

/-- Under `targetOrbitsEquivFinpartition`, the orbit of `f` goes to its fibre partition. -/
@[simp]
theorem targetOrbitsEquivFinpartition_mk {N X : Type*} [Fintype N] [DecidableEq N]
    [Finite X] [DecidableEq X] (f : N → X) :
    (targetOrbitsEquivFinpartition N X
      (Quotient.mk (MulAction.orbitRel (Equiv.Perm X) (N → X)) f)).val = fibrePartition f := by
  rw [targetOrbitsEquivFinpartition, Equiv.ofBijective_apply]
  change @fibrePartition N X _ (Classical.decEq X) _ f = fibrePartition f
  exact (@fibrePartition_eq_blocks_ker N X _ (Classical.decEq X) _ f).trans
    (fibrePartition_eq_blocks_ker f).symm

/-- A map is injective iff its fibre partition is `⊥` (the partition into singletons). -/
theorem injective_iff_targetOrbitsEquivFinpartition_eq_bot {N X : Type*} [Fintype N]
    [DecidableEq N] [Finite X] (f : N → X) :
    Function.Injective f ↔
      (targetOrbitsEquivFinpartition N X
        (Quotient.mk (MulAction.orbitRel (Equiv.Perm X) (N → X)) f)).val = ⊥ := by
  let _ := Classical.decEq X
  rw [targetOrbitsEquivFinpartition_mk]
  refine ⟨fun hf => Finpartition.ext_of_part fun a _ => by ext b; simp [Finpartition.part_bot,
    hf.eq_iff], fun h a b hab => ?_⟩
  have ha : a ∈ (fibrePartition f).part b := by simp [hab]
  rw [congrArg (fun P : Finpartition (univ : Finset N) => P.part b) h,
    Finpartition.part_bot (mem_univ b)] at ha
  exact mem_singleton.mp ha

/-- A map is surjective iff its fibre partition has `Nat.card X` blocks. -/
theorem surjective_iff_card_parts_targetOrbitsEquivFinpartition {N X : Type*} [Fintype N]
    [DecidableEq N] [Finite X] (f : N → X) :
    Function.Surjective f ↔
      #(targetOrbitsEquivFinpartition N X
        (Quotient.mk (MulAction.orbitRel (Equiv.Perm X) (N → X)) f)).val.parts = Nat.card X := by
  let _ := Classical.decEq X
  rw [targetOrbitsEquivFinpartition_mk, card_parts_fibrePartition, ← Set.range_eq_univ,
    Set.eq_univ_iff_ncard]

/-- **Twelvefold Way, entry 7 (target relabelled, all maps)**: the number of orbits of
`Equiv.Perm X` on `N → X` is `∑ k ∈ range (Nat.card X + 1), Nat.stirlingSecond (Nat.card N) k`. -/
theorem orbitsMeeting_target_all (N X : Type*) [Finite N] [Finite X] :
    orbitsMeeting (Equiv.Perm X) (fun _ : N → X => True) =
      ∑ k ∈ range (Nat.card X + 1), Nat.stirlingSecond (Nat.card N) k := by
  classical
  let _ := Fintype.ofFinite N
  rw [orbitsMeeting_true, Nat.card_congr (targetOrbitsEquivFinpartition N X),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfib := (sum_card_fiberwise_eq_card_filter (univ : Finset (Finpartition (univ : Finset N)))
    (range (Nat.card X + 1)) (fun P => #P.parts)).symm
  simp only [mem_range, Nat.lt_succ_iff] at hfib
  rw [hfib]
  refine sum_congr rfl fun k _ => ?_
  rw [card_finpartition_filter_card_parts, card_univ, Nat.card_eq_fintype_card (α := N)]

/-- **Twelvefold Way, entry 8 (target relabelled, injections)**: the number of orbits of
`Equiv.Perm X` on injective maps `N → X` is `1` if `Nat.card N ≤ Nat.card X`, and `0` otherwise. -/
theorem orbitsMeeting_target_injective (N X : Type*) [Finite N] [Finite X] :
    orbitsMeeting (Equiv.Perm X) (Function.Injective (α := N) (β := X)) =
      if Nat.card N ≤ Nat.card X then 1 else 0 := by
  classical
  let _ := Fintype.ofFinite N
  rw [orbitsMeeting_eq_card_of_equiv (Q := fun P => P.val = ⊥)
    (targetOrbitsEquivFinpartition N X) injective_iff_targetOrbitsEquivFinpartition_eq_bot]
  have hbot : #(⊥ : Finpartition (univ : Finset N)).parts = Nat.card N := by
    rw [Finpartition.card_bot, card_univ, Nat.card_eq_fintype_card]
  split_ifs with hnm
  · exact natCard_eq_one_of_eq ⟨⟨⊥, hbot.le.trans hnm⟩, rfl⟩ fun P =>
      Subtype.ext (Subtype.ext P.property)
  · have : IsEmpty {P : {P : Finpartition (univ : Finset N) // #P.parts ≤ Nat.card X} //
        P.val = ⊥} := ⟨fun P => hnm (hbot ▸ P.property ▸ P.val.property)⟩
    exact Nat.card_of_isEmpty

/-- **Twelvefold Way, entry 9 (target relabelled, surjections)**: the number of orbits of
`Equiv.Perm X` on surjective maps `N → X` is `Nat.stirlingSecond (Nat.card N) (Nat.card X)`. -/
theorem orbitsMeeting_target_surjective (N X : Type*) [Finite N] [Finite X] :
    orbitsMeeting (Equiv.Perm X) (Function.Surjective (α := N) (β := X)) =
      Nat.stirlingSecond (Nat.card N) (Nat.card X) := by
  classical
  let _ := Fintype.ofFinite N
  rw [orbitsMeeting_eq_card_of_equiv (Q := fun P => #P.val.parts = Nat.card X)
    (targetOrbitsEquivFinpartition N X) surjective_iff_card_parts_targetOrbitsEquivFinpartition]
  let e := Equiv.subtypeSubtypeEquivSubtype
    (p := fun P : Finpartition (univ : Finset N) => #P.parts ≤ Nat.card X)
    (q := fun P => #P.parts = Nat.card X) (fun h => h.le)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_finpartition_filter_card_parts, card_univ, Nat.card_eq_fintype_card (α := N)]

/-! ### Both relabelled -/

private noncomputable def mapSizesPartition {N X : Type*} [Finite N] [Finite X] (f : N → X) :
    {p : (Nat.card N).Partition // p.parts.card ≤ Nat.card X} :=
  ⟨(Setoid.ker f).sizesPartition, by
    let _ := Classical.decEq X; let _ := Fintype.ofFinite N; let _ := Fintype.ofFinite X
    rw [Setoid.sizesPartition_parts, ← fibreSizes_eq_sizes_ker, card_fibreSizes]
    exact (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq (Set.ncard_univ X)⟩

private theorem fibreSizes_of_map_univ_eq_sum_replicate {N X : Type*} [Fintype N] [Fintype X]
    [DecidableEq X] (l : List ℕ) (hl : ∀ i : Fin l.length, 0 < l[i.val]) (ι : Fin l.length ↪ X)
    {f : N → X} (hf : univ.val.map f = ∑ i : Fin l.length, Multiset.replicate l[i.val] (ι i)) :
    fibreSizes f = (l : Multiset ℕ) := by
  set μ : Multiset X := ∑ i : Fin l.length, Multiset.replicate l[i.val] (ι i)
  have hcnt (x : X) : #{a | f a = x} = μ.count x := by
    rw [← Function.occCount_eq_card_filter f x, Function.occCount_eq_count_map_univ, hf]
  have hμ_count (x : X) : μ.count x = ∑ i : Fin l.length, if ι i = x then l[i.val] else 0 := by
    simp only [μ, Multiset.count_sum', Multiset.count_replicate, eq_comm]
  have hμ_img (i : Fin l.length) : μ.count (ι i) = l[i.val] := by
    rw [hμ_count, sum_eq_single i]
    · simp
    · intro j _ hji; exact ite_eq_right fun h => hji (ι.injective h)
    · intro hi; exact absurd (mem_univ i) hi
  have hsupp : ({x : X | μ.count x ≠ 0} : Finset X) = univ.image ι := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_image]
    refine ⟨fun hx => ?_, fun ⟨i, hi⟩ => hi ▸ (hμ_img i).symm ▸ (hl i).ne'⟩
    rw [hμ_count] at hx; obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hx
    exact ⟨i, by by_contra hne; exact hi (ite_eq_right hne)⟩
  have hfilt : (univ.val.map fun x => μ.count x).filter (· ≠ 0) =
      ({x : X | μ.count x ≠ 0} : Finset X).val.map fun x => μ.count x := by
    rw [Multiset.filter_map, filter_val]
    exact congrArg (Multiset.map _) (Multiset.filter_congr fun _ _ => Iff.rfl)
  rw [fibreSizes_def]; simp_rw [hcnt]
  rw [hfilt, hsupp, image_val_of_injOn (fun _ _ _ _ h => ι.injective h), Multiset.map_map]
  have heq : ((fun x => μ.count x) ∘ ⇑ι) = fun i : Fin l.length => l[i.val] := funext hμ_img
  have hfin : (univ : Finset (Fin l.length)).val =
      ((List.finRange l.length : List _) : Multiset _) := rfl
  rw [heq, hfin, Multiset.map_coe, ← List.ofFn_eq_map, List.ofFn_getElem]

private theorem exists_map_sizesPartition_eq {N X : Type*} [Finite N] [Finite X]
    (p : (Nat.card N).Partition) (hp : p.parts.card ≤ Nat.card X) :
    ∃ f : N → X, (Setoid.ker f).sizesPartition = p := by
  let _ := Classical.decEq X; let _ := Fintype.ofFinite N; let _ := Fintype.ofFinite X
  let l : List ℕ := p.parts.toList
  have hl_coe : (l : Multiset ℕ) = p.parts := Multiset.coe_toList p.parts
  have hl_mem : ∀ x ∈ l, 0 < x := fun x hx => p.parts_pos (hl_coe ▸ Multiset.mem_coe.mpr hx)
  have hl_pos : ∀ i : Fin l.length, 0 < l[i.val] := fun i => hl_mem _ (List.getElem_mem i.isLt)
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin l.length) ≤ Fintype.card X by
      rw [Fintype.card_fin, Multiset.length_toList, ← Nat.card_eq_fintype_card]; exact hp)
  let μ : Multiset X := ∑ i : Fin l.length, Multiset.replicate l[i.val] (ι i)
  have hcs (s : Finset (Fin l.length)) :
      (∑ i ∈ s, Multiset.replicate l[i.val] (ι i)).card = ∑ i ∈ s, l[i.val] :=
    Finset.induction_on s (by simp) fun a s ha _ => by simp [sum_insert ha]
  have hμ_card : μ.card = Fintype.card N := by
    rw [hcs univ, ← List.sum_ofFn, List.ofFn_getElem, ← Multiset.sum_coe, hl_coe, p.parts_sum,
      Nat.card_eq_fintype_card]
  obtain ⟨f, hf⟩ := Multiset.exists_map_univ_eq (X := N) μ hμ_card
  refine ⟨f, Nat.Partition.ext ?_⟩
  rw [Setoid.sizesPartition_parts, ← fibreSizes_eq_sizes_ker,
    fibreSizes_of_map_univ_eq_sum_replicate l hl_pos ι hf, hl_coe]

private theorem bijective_lift_mapSizesPartition (N X : Type*) [Finite N] [Finite X] :
    letI := relabelAction N X
    Function.Bijective
      (@Quotient.lift (N → X) {p : (Nat.card N).Partition // p.parts.card ≤ Nat.card X}
        (MulAction.orbitRel ((Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X) (N → X))
        mapSizesPartition fun _ g h => by
        let _ := relabelAction N X
        obtain ⟨u, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
        have hker : Setoid.ker (u • g) = Setoid.comap (⇑(DomMulAct.mk.symm u.fst)) (Setoid.ker g) :=
          Setoid.ext fun _ _ => u.snd.injective.eq_iff
        apply Subtype.ext; apply Nat.Partition.ext
        change (Setoid.ker (u • g)).sizesPartition.parts = (Setoid.ker g).sizesPartition.parts
        rw [Setoid.sizesPartition_parts, Setoid.sizesPartition_parts, hker,
          Setoid.sizes_comap_perm]) := by
  let _ := relabelAction N X
  refine ⟨fun q₁ q₂ h => ?_, fun ⟨p, hp⟩ => ?_⟩
  · obtain ⟨f, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨g, rfl⟩ := Quotient.exists_rep q₂
    have hsz : (Setoid.ker g).sizes = (Setoid.ker f).sizes := by
      have h1 : (mapSizesPartition f).val.parts = (mapSizesPartition g).val.parts :=
        congrArg (fun x => x.val.parts) h
      simpa only [mapSizesPartition, Setoid.sizesPartition_parts] using h1.symm
    obtain ⟨σ, hσ⟩ := (Setoid.sizes_eq_iff (Setoid.ker g) (Setoid.ker f)).mp hsz
    obtain ⟨τ, hτ⟩ := exists_perm_comp_eq_of_ker_eq (f := g ∘ ⇑σ) (g := f) hσ
    refine Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ?_))
    exact ⟨(DomMulAct.mk σ, τ), by rw [relabelAction_smul_eq, Equiv.symm_apply_apply]; exact hτ⟩
  · obtain ⟨f, hf⟩ := exists_map_sizesPartition_eq (N := N) (X := X) p hp
    exact ⟨Quotient.mk _ f, Subtype.ext hf⟩

/-- **Both relabelled** (Twelvefold Way, row 4): the orbits of `(Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X`
on `N → X` biject with integer partitions of `Nat.card N` into at most `Nat.card X` parts, via the
multiset of nonempty fibre sizes. -/
noncomputable def bothOrbitsEquivPartition (N X : Type*) [Finite N] [Finite X] :
    letI := relabelAction N X
    MulAction.orbitRel.Quotient ((Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X) (N → X) ≃
      {p : (Nat.card N).Partition // p.parts.card ≤ Nat.card X} :=
  letI := relabelAction N X
  Equiv.ofBijective _ (bijective_lift_mapSizesPartition N X)

/-- Under `bothOrbitsEquivPartition`, the orbit of `f` goes to `(Setoid.ker f).sizesPartition`. -/
@[simp]
theorem bothOrbitsEquivPartition_mk {N X : Type*} [Finite N] [Finite X] (f : N → X) :
    letI := relabelAction N X
    (bothOrbitsEquivPartition N X
      (Quotient.mk (MulAction.orbitRel ((Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X) (N → X)) f)).val =
      (Setoid.ker f).sizesPartition := by
  let _ := relabelAction N X
  rw [bothOrbitsEquivPartition, Equiv.ofBijective_apply]; rfl

/-- Under `bothOrbitsEquivPartition`, the parts assigned to `⟦f⟧` are `TauCeti.fibreSizes f`. -/
theorem bothOrbitsEquivPartition_mk_parts {N X : Type*} [Fintype N] [Fintype X] [DecidableEq X]
    (f : N → X) :
    letI := relabelAction N X
    (bothOrbitsEquivPartition N X
      (Quotient.mk (MulAction.orbitRel ((Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X) (N → X)) f)).val.parts =
      fibreSizes f := by
  let _ := relabelAction N X
  rw [bothOrbitsEquivPartition_mk, Setoid.sizesPartition_parts, fibreSizes_eq_sizes_ker]

/-- A map is injective iff its fibre-size partition is `1 + ⋯ + 1`. -/
theorem injective_iff_bothOrbitsEquivPartition_eq_ones {N X : Type*} [Finite N] [Finite X]
    (f : N → X) :
    letI := relabelAction N X
    Function.Injective f ↔
      (bothOrbitsEquivPartition N X
        (Quotient.mk (MulAction.orbitRel ((Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X) (N → X)) f)).val =
        TauCeti.Nat.Partition.ones (Nat.card N) := by
  let _ := relabelAction N X
  rw [bothOrbitsEquivPartition_mk, Nat.Partition.eq_ones_iff]
  simp only [Setoid.sizesPartition_parts, Setoid.mem_sizes_iff, Setoid.ker_def]
  refine ⟨fun hf _ ⟨a, ha⟩ => ha ▸ natCard_eq_one_of_eq ⟨a, rfl⟩
      fun ⟨_, hb⟩ => Subtype.ext (hf hb.symm), fun h a b hab => ?_⟩
  have hcard : Nat.card {c : N // f b = f c} = 1 := h _ ⟨b, rfl⟩
  have : Subsingleton {c : N // f b = f c} := Finite.card_le_one_iff_subsingleton.mp hcard.le
  exact congrArg Subtype.val (Subsingleton.elim (⟨a, hab.symm⟩ : {c : N // f b = f c}) ⟨b, rfl⟩)

/-- A map is surjective iff its fibre-size partition has `Nat.card X` parts. -/
theorem surjective_iff_card_parts_bothOrbitsEquivPartition {N X : Type*} [Finite N] [Finite X]
    (f : N → X) :
    letI := relabelAction N X
    Function.Surjective f ↔
      (bothOrbitsEquivPartition N X
        (Quotient.mk (MulAction.orbitRel ((Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X) (N → X)) f)
        ).val.parts.card = Nat.card X := by
  let _ := Classical.decEq X; let _ := relabelAction N X
  let _ := Fintype.ofFinite N; let _ := Fintype.ofFinite X
  rw [bothOrbitsEquivPartition_mk_parts, card_fibreSizes, ← Set.range_eq_univ,
    Set.eq_univ_iff_ncard]

/-- **Twelvefold Way, entry 10 (both relabelled, all maps)**: the number of orbits of
`(Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X` on `N → X` counts partitions of `Nat.card N` into at most
`Nat.card X` parts. -/
theorem orbitsMeeting_both_all_eq_card (N X : Type*) [Finite N] [Finite X] :
    letI := relabelAction N X
    orbitsMeeting ((Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X) (fun _ : N → X => True) =
      Nat.card {p : (Nat.card N).Partition // p.parts.card ≤ Nat.card X} := by
  let _ := relabelAction N X
  rw [orbitsMeeting_true, Nat.card_congr (bothOrbitsEquivPartition N X)]

/-- **Twelvefold Way, entry 10 (sum form)**: the number of orbits of
`(Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X` on `N → X` is `∑ k ≤ m, p_k(n)`. -/
theorem orbitsMeeting_both_all (N X : Type*) [Finite N] [Finite X] :
    letI := relabelAction N X
    orbitsMeeting ((Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X) (fun _ : N → X => True) =
      ∑ k ∈ range (Nat.card X + 1),
        Nat.card {p : (Nat.card N).Partition // p.parts.card = k} := by
  classical
  let _ := relabelAction N X
  rw [orbitsMeeting_both_all_eq_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfib := (sum_card_fiberwise_eq_card_filter (univ : Finset (Nat.card N).Partition)
    (range (Nat.card X + 1)) (fun p => p.parts.card)).symm
  simp only [mem_range, Nat.lt_succ_iff] at hfib
  rw [hfib]
  refine sum_congr rfl fun k _ => ?_
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

/-- **Twelvefold Way, entry 11 (both relabelled, injections)**: the number of orbits of
`(Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X` on injective maps `N → X` is `1` if `Nat.card N ≤ Nat.card X`,
and `0` otherwise. -/
theorem orbitsMeeting_both_injective (N X : Type*) [Finite N] [Finite X] :
    letI := relabelAction N X
    orbitsMeeting ((Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X) (Function.Injective (α := N) (β := X)) =
      if Nat.card N ≤ Nat.card X then 1 else 0 := by
  let _ := relabelAction N X
  rw [orbitsMeeting_eq_card_of_equiv
    (Q := fun p => p.val = TauCeti.Nat.Partition.ones (Nat.card N))
    (bothOrbitsEquivPartition N X) injective_iff_bothOrbitsEquivPartition_eq_ones]
  have hones : (TauCeti.Nat.Partition.ones (Nat.card N)).parts.card = Nat.card N := by
    simp [TauCeti.Nat.Partition.ones_parts]
  split_ifs with hnm
  · exact natCard_eq_one_of_eq ⟨⟨TauCeti.Nat.Partition.ones (Nat.card N), hones.le.trans hnm⟩, rfl⟩
      fun p => Subtype.ext (Subtype.ext p.property)
  · have : IsEmpty {p : {p : (Nat.card N).Partition // p.parts.card ≤ Nat.card X} //
        p.val = TauCeti.Nat.Partition.ones (Nat.card N)} :=
      ⟨fun p => hnm (hones ▸ p.property ▸ p.val.property)⟩
    exact Nat.card_of_isEmpty

/-- **Twelvefold Way, entry 12 (both relabelled, surjections)**: the number of orbits of
`(Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X` on surjective maps `N → X` is the number of partitions of
`Nat.card N` into `Nat.card X` parts. -/
theorem orbitsMeeting_both_surjective (N X : Type*) [Finite N] [Finite X] :
    letI := relabelAction N X
    orbitsMeeting ((Equiv.Perm N)ᵈᵐᵃ × Equiv.Perm X) (Function.Surjective (α := N) (β := X)) =
      Nat.card {p : (Nat.card N).Partition // p.parts.card = Nat.card X} := by
  let _ := relabelAction N X
  rw [orbitsMeeting_eq_card_of_equiv (Q := fun p => p.val.parts.card = Nat.card X)
    (bothOrbitsEquivPartition N X) surjective_iff_card_parts_bothOrbitsEquivPartition]
  exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtype
    (p := fun p : (Nat.card N).Partition => p.parts.card ≤ Nat.card X)
    (q := fun p => p.parts.card = Nat.card X) (fun h => h.le))

/-! ### Concrete checks and sharpness examples -/

private theorem natCard_eq_two_of_pair {α : Type*} {a b : α} (hab : a ≠ b)
    (h : ∀ x : α, x = a ∨ x = b) : Nat.card α = 2 := by
  let e : Bool ≃ α := Equiv.ofBijective (fun c => if c then a else b)
    ⟨fun c₁ c₂ hc => by
      cases c₁ <;> cases c₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hc ⊢
      · exact absurd hc.symm hab
      · exact absurd hc hab,
     fun x => (h x).elim (fun hx => ⟨true, hx.symm⟩) (fun hx => ⟨false, hx.symm⟩)⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

private theorem partition_three_le_two (p : Nat.Partition 3) (hp : p.parts.card ≤ 2) :
    p = Nat.Partition.indiscrete 3 ∨ p = TauCeti.Nat.Partition.singletonSecondRow 1 := by
  have hs := Multiset.pairwise_sort p.parts (· ≥ ·)
  have hpos : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun _ hx => p.parts_pos (by simpa using hx)
  have hsum : (p.parts.sort (· ≥ ·)).sum = 3 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
  have hlen : (p.parts.sort (· ≥ ·)).length ≤ 2 := by rwa [← Multiset.coe_card, Multiset.sort_eq]
  have hcases : p.parts.sort (· ≥ ·) = [3] ∨ p.parts.sort (· ≥ ·) = [2, 1] := by
    generalize p.parts.sort (· ≥ ·) = w at hs hpos hsum hlen ⊢
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    all_goals simp_all
    omega
  refine hcases.imp
    (fun h => Nat.Partition.ext (by rw [← Multiset.sort_eq p.parts (· ≥ ·), h]; simp))
    (fun h => Nat.Partition.ext (by
      rw [← Multiset.sort_eq p.parts (· ≥ ·), h, TauCeti.Nat.Partition.singletonSecondRow_parts]
      rfl))

/-- For `n = 3, m = 2`, the source, target, and doubly relabelled rows are `(4, 0, 2)`,
`(4, 0, 3)`, and `(2, 0, 1)`. -/
example :
    letI := relabelAction (Fin 3) (Fin 2)
    let G := (Equiv.Perm (Fin 3))ᵈᵐᵃ × Equiv.Perm (Fin 2)
    orbitsMeeting (Equiv.Perm (Fin 3))ᵈᵐᵃ (fun _ : Fin 3 → Fin 2 => True) = 4 ∧
      orbitsMeeting (Equiv.Perm (Fin 3))ᵈᵐᵃ (Function.Injective (α := Fin 3) (β := Fin 2)) = 0 ∧
      orbitsMeeting (Equiv.Perm (Fin 3))ᵈᵐᵃ (Function.Surjective (α := Fin 3) (β := Fin 2)) = 2 ∧
      orbitsMeeting (Equiv.Perm (Fin 2)) (fun _ : Fin 3 → Fin 2 => True) = 4 ∧
      orbitsMeeting (Equiv.Perm (Fin 2)) (Function.Injective (α := Fin 3) (β := Fin 2)) = 0 ∧
      orbitsMeeting (Equiv.Perm (Fin 2)) (Function.Surjective (α := Fin 3) (β := Fin 2)) = 3 ∧
      orbitsMeeting G (fun _ : Fin 3 → Fin 2 => True) = 2 ∧
      orbitsMeeting G (Function.Injective (α := Fin 3) (β := Fin 2)) = 0 ∧
      orbitsMeeting G (Function.Surjective (α := Fin 3) (β := Fin 2)) = 1 := by
  let _ := relabelAction (Fin 3) (Fin 2); dsimp only
  rw [orbitsMeeting_source_all, orbitsMeeting_source_injective, orbitsMeeting_source_surjective,
    orbitsMeeting_target_all, orbitsMeeting_target_injective, orbitsMeeting_target_surjective,
    orbitsMeeting_both_all_eq_card, orbitsMeeting_both_injective, orbitsMeeting_both_surjective,
    Nat.card_fin, Nat.card_fin]
  have hp21 : (TauCeti.Nat.Partition.singletonSecondRow 1).parts.card = 2 := by
    simp [TauCeti.Nat.Partition.singletonSecondRow_parts]
  have hp3 : (Nat.Partition.indiscrete 3).parts.card = 1 := by simp
  have hle : Nat.card {p : Nat.Partition 3 // p.parts.card ≤ 2} = 2 :=
    natCard_eq_two_of_pair (a := ⟨Nat.Partition.indiscrete 3, by omega⟩)
      (b := ⟨TauCeti.Nat.Partition.singletonSecondRow 1, by omega⟩)
      (fun h => by have := congrArg (fun x => x.val.parts.card) h; dsimp only at this; omega)
      (fun ⟨p, hp⟩ => (partition_three_le_two p hp).imp Subtype.ext Subtype.ext)
  have heq : Nat.card {p : Nat.Partition 3 // p.parts.card = 2} = 1 :=
    natCard_eq_one_of_eq ⟨TauCeti.Nat.Partition.singletonSecondRow 1, hp21⟩ fun ⟨p, hp⟩ => by
      rcases partition_three_le_two p hp.le with rfl | rfl <;> [omega; rfl]
  rw [hle, heq]
  simp [Nat.multichoose_eq, sum_range_succ, Nat.stirlingSecond_succ_succ]

/-- For `n = m = 0`, every entry of rows 2–4 is `1`. -/
example :
    letI := relabelAction (Fin 0) (Fin 0)
    let G := (Equiv.Perm (Fin 0))ᵈᵐᵃ × Equiv.Perm (Fin 0)
    orbitsMeeting (Equiv.Perm (Fin 0))ᵈᵐᵃ (fun _ : Fin 0 → Fin 0 => True) = 1 ∧
      orbitsMeeting (Equiv.Perm (Fin 0))ᵈᵐᵃ (Function.Injective (α := Fin 0) (β := Fin 0)) = 1 ∧
      orbitsMeeting (Equiv.Perm (Fin 0))ᵈᵐᵃ (Function.Surjective (α := Fin 0) (β := Fin 0)) = 1 ∧
      orbitsMeeting (Equiv.Perm (Fin 0)) (fun _ : Fin 0 → Fin 0 => True) = 1 ∧
      orbitsMeeting (Equiv.Perm (Fin 0)) (Function.Injective (α := Fin 0) (β := Fin 0)) = 1 ∧
      orbitsMeeting (Equiv.Perm (Fin 0)) (Function.Surjective (α := Fin 0) (β := Fin 0)) = 1 ∧
      orbitsMeeting G (fun _ : Fin 0 → Fin 0 => True) = 1 ∧
      orbitsMeeting G (Function.Injective (α := Fin 0) (β := Fin 0)) = 1 ∧
      orbitsMeeting G (Function.Surjective (α := Fin 0) (β := Fin 0)) = 1 := by
  let _ := relabelAction (Fin 0) (Fin 0); dsimp only
  rw [orbitsMeeting_source_all, orbitsMeeting_source_injective, orbitsMeeting_source_surjective,
    orbitsMeeting_target_all, orbitsMeeting_target_injective, orbitsMeeting_target_surjective,
    orbitsMeeting_both_all_eq_card, orbitsMeeting_both_injective, orbitsMeeting_both_surjective,
    Nat.card_fin]
  have : Nonempty {p : Nat.Partition 0 // p.parts.card ≤ 0} :=
    ⟨⟨Nat.Partition.indiscrete 0, by simp⟩⟩
  have : Nonempty {p : Nat.Partition 0 // p.parts.card = 0} :=
    ⟨⟨Nat.Partition.indiscrete 0, by simp⟩⟩
  simp

/-- Negative controls: for `n = 1, m = 2`, the `m ≤ n` guard in `orbitsMeeting_source_surjective`
is needed (`Nat.multichoose 2 (1 - 2) = 1`); for `n = m = 2`, doubly relabelled orbits (`2`) differ
from source-relabelled orbits (`3`). -/
example :
    letI := relabelAction (Fin 2) (Fin 2)
    orbitsMeeting (Equiv.Perm (Fin 1))ᵈᵐᵃ (Function.Surjective (α := Fin 1) (β := Fin 2)) = 0 ∧
      Nat.multichoose 2 (1 - 2) = 1 ∧
      orbitsMeeting ((Equiv.Perm (Fin 2))ᵈᵐᵃ × Equiv.Perm (Fin 2))
        (fun _ : Fin 2 → Fin 2 => True) = 2 ∧
      orbitsMeeting (Equiv.Perm (Fin 2))ᵈᵐᵃ (fun _ : Fin 2 → Fin 2 => True) = 3 := by
  let _ := relabelAction (Fin 2) (Fin 2)
  rw [orbitsMeeting_source_surjective, orbitsMeeting_both_all_eq_card, orbitsMeeting_source_all,
    Nat.card_fin, Nat.card_fin]
  have h1 : (Nat.Partition.indiscrete 2).parts.card = 1 := by simp
  have h2 : (TauCeti.Nat.Partition.ones 2).parts.card = 2 := by
    simp [TauCeti.Nat.Partition.ones_parts]
  have hboth : Nat.card {p : Nat.Partition 2 // p.parts.card ≤ 2} = 2 :=
    natCard_eq_two_of_pair (a := ⟨Nat.Partition.indiscrete 2, by omega⟩)
      (b := ⟨TauCeti.Nat.Partition.ones 2, by omega⟩)
      (fun h => by have := congrArg (fun x => x.val.parts.card) h; dsimp only at this; omega)
      fun ⟨p, _⟩ => by
        rcases lt_or_ge p.parts.card 2 with hlt | hge
        · exact Or.inl (Subtype.ext ((Nat.Partition.card_parts_le_one_iff p).mp (by omega)))
        · exact Or.inr (Subtype.ext
            ((Nat.Partition.sum_pow_parts_eq_self_iff p (k := 0) (by decide)).mp
              (by simpa using hge.antisymm' (Nat.Partition.card_parts_le p))))
  rw [hboth]; simp [Nat.multichoose_eq]

/-- Sharpness of `[Finite X]` in `orbitsMeeting_source_surjective` and `[Nonempty N]` in
`orbitsMeeting_source_surjective_eq_choose`. -/
example :
    orbitsMeeting (Equiv.Perm Empty)ᵈᵐᵃ (Function.Surjective (α := Empty) (β := ℕ)) ≠
      (if Nat.card ℕ ≤ Nat.card Empty then
        (Nat.card ℕ).multichoose (Nat.card Empty - Nat.card ℕ) else 0) ∧
      orbitsMeeting (Equiv.Perm Empty)ᵈᵐᵃ (Function.Surjective (α := Empty) (β := Unit)) ≠
        (Nat.card Empty - 1).choose (Nat.card Unit - 1) := by
  have hE (Y : Type) (y : Y) :
      IsEmpty {q : MulAction.orbitRel.Quotient (Equiv.Perm Empty)ᵈᵐᵃ (Empty → Y) //
        ∃ f, Quotient.mk (MulAction.orbitRel (Equiv.Perm Empty)ᵈᵐᵃ (Empty → Y)) f = q ∧
          Function.Surjective f} := ⟨fun ⟨_, f, _, hf⟩ => (hf y).elim fun a _ => a.elim⟩
  have := hE ℕ 0; have := hE Unit ()
  simp [orbitsMeeting, Nat.card_of_isEmpty, Nat.card_eq_zero_of_infinite]

end TauCeti
