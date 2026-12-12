/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Hashimoto
import TauCeti.Dynamics.PeriodicPts.Stream
import TauCeti.Dynamics.PeriodicPts.MinimalPeriodCard

/-!
# Cyclically reduced and primitive vertex sequences

A cyclically reduced sequence of length `m` in a simple graph `G` is a map `a : Fin m → V` whose
consecutive entries are adjacent and with `a (i + 2) ≠ a i`, indices taken modulo `m`; it is
primitive when no nontrivial rotation fixes it. These are the vertex sequences of the closed
non-backtracking walks without tail, and the primitive ones, up to rotation, are the prime cycles
of `G`.

## Main definitions

* `SimpleGraph.IsCyclicallyReduced G m a`: `a` is a cyclically reduced sequence of length `m`.
* `SimpleGraph.cyclicallyReducedCount G m`: the number of cyclically reduced sequences of length
  `m`.
* `SimpleGraph.primitiveCount G m`: the number `P_m` of those fixed by no rotation by `d` with
  `0 < d < m`.

## Main results

* `SimpleGraph.cyclicallyReducedCount_eq`: for `m ≥ 1`, reading off the vertices is a bijection
  from the closed non-backtracking walks of length `m` to the cyclically reduced sequences, so
  `cyclicallyReducedCount G m = closedNonBacktrackingCount G m`. For `m = 0` there is one empty
  sequence (`SimpleGraph.cyclicallyReducedCount_zero`), while the walk count is the number of
  vertices.
* `SimpleGraph.cyclicallyReducedCount_eq_sum_primitiveCount`: on a finite vertex type and for
  `m ≥ 1`, the number of cyclically reduced sequences of length `m` is `∑_{d ∣ m} P_d`, and
  `m ∣ P_m`. Every sequence is the repetition of a primitive one whose length is its least period,
  and the rotations act freely on the primitive sequences.

## Implementation notes

A sequence `a : Fin m → V` is identified with the `m`-periodic map `i ↦ a (i mod m)` on `ℕ`, so
that rotations become the shift `f ↦ (i ↦ f (i + 1))` and the least period of a sequence is the
minimal period (`Function.minimalPeriod`) of the shift at that map.

The definitions follow B. Braams, `lean-ASGT` (<https://github.com/bjbraams/lean-ASGT>),
file `ASGT/ExpanderGraphs/Ihara.lean`.

## References

* A. Lubotzky, *Discrete Groups, Expanding Graphs and Invariant Measures*, Progress in
  Mathematics 125, Birkhäuser, 1994, §4.4, p. 58.
* A. Terras, *Zeta Functions of Graphs: A Stroll through the Garden*, Cambridge Studies in
  Advanced Mathematics 128, Cambridge University Press, 2011, Chapter 2.
-/

public section

open Finset Function

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- A sequence `a : Fin m → V` is **cyclically reduced** when consecutive vertices are adjacent
and `a (i + 2) ≠ a i`, indices taken modulo `m`. For `m = 0` the empty sequence is cyclically
reduced, and for `m = 1, 2` no sequence is. -/
def IsCyclicallyReduced (m : ℕ) (a : Fin m → V) : Prop :=
  ∀ i, G.Adj (a i) (a (finRotate m i)) ∧ a i ≠ a (finRotate m (finRotate m i))

/-- The number of cyclically reduced sequences of length `m`, and `0` when there are infinitely
many. -/
noncomputable def cyclicallyReducedCount (m : ℕ) : ℕ :=
  Nat.card {a : Fin m → V // G.IsCyclicallyReduced m a}

/-- The number `P_m` of cyclically reduced sequences of length `m` fixed by no rotation by `d`
with `0 < d < m`, and `0` when there are infinitely many. For `m ≥ 1` it is `m` times the number
of prime cycles of length `m`; `P_0 = 1` counts the empty sequence. -/
noncomputable def primitiveCount (m : ℕ) : ℕ :=
  Nat.card {a : Fin m → V // G.IsCyclicallyReduced m a ∧
    ∀ d, 0 < d → d < m → a ∘ (finRotate m)^[d] ≠ a}

variable {G}

/-- A sequence is cyclically reduced when consecutive vertices are adjacent and `a (i + 2) ≠ a i`,
indices taken modulo `m`. -/
theorem isCyclicallyReduced_iff {m : ℕ} {a : Fin m → V} :
    G.IsCyclicallyReduced m a ↔
      ∀ i, G.Adj (a i) (a (finRotate m i)) ∧ a i ≠ a (finRotate m (finRotate m i)) :=
  Iff.rfl

variable (G)

/-- `cyclicallyReducedCount G m` counts the cyclically reduced sequences of length `m`. -/
theorem cyclicallyReducedCount_def (m : ℕ) :
    G.cyclicallyReducedCount m = Nat.card {a : Fin m → V // G.IsCyclicallyReduced m a} :=
  (rfl)

/-- `primitiveCount G m` counts the cyclically reduced sequences of length `m` fixed by no
rotation by `d` with `0 < d < m`. -/
theorem primitiveCount_def (m : ℕ) :
    G.primitiveCount m = Nat.card {a : Fin m → V // G.IsCyclicallyReduced m a ∧
      ∀ d, 0 < d → d < m → a ∘ (finRotate m)^[d] ≠ a} :=
  (rfl)

/-- There is one sequence of length `0`, and it is cyclically reduced. -/
@[simp]
theorem cyclicallyReducedCount_zero : G.cyclicallyReducedCount 0 = 1 :=
  Nat.card_eq_one_iff_unique.2
    ⟨⟨fun _ _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩, ⟨⟨Fin.elim0, fun i ↦ i.elim0⟩⟩⟩

/-- The sequence of length `0` is primitive. -/
@[simp]
theorem primitiveCount_zero : G.primitiveCount 0 = 1 :=
  Nat.card_eq_one_iff_unique.2
    ⟨⟨fun _ _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩,
      ⟨⟨Fin.elim0, fun i ↦ i.elim0, fun _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩⟩⟩

variable {G}

/-! ### Closed non-backtracking walks -/

/-- Along a closed walk of length `k + 1`, the vertex after position `i` is the vertex at the
rotated position. -/
private theorem getVert_finRotate {u : V} {k : ℕ} {p : G.Walk u u} (hp : p.length = k + 1)
    (i : Fin (k + 1)) : p.getVert (finRotate (k + 1) i) = p.getVert (i + 1) := by
  rw [coe_finRotate]
  split_ifs with h
  · rw [h, Fin.val_last, ← hp, Walk.getVert_length, Walk.getVert_zero]
  · rfl

/-- The vertex sequence of a closed walk of length `k + 1` is cyclically reduced exactly when the
walk is a non-backtracking cycle. -/
private theorem isCyclicallyReduced_getVert_iff {u : V} {k : ℕ} {p : G.Walk u u}
    (hp : p.length = k + 1) :
    G.IsCyclicallyReduced (k + 1) (fun i ↦ p.getVert i) ↔ p.IsNonBacktrackingCycle := by
  have hnil : ¬p.Nil := by
    rw [← Walk.length_eq_zero_iff]
    omega
  -- the tail condition compares the second and the penultimate vertex
  have htail : (∀ h : ¬p.Nil, p.firstDart h ≠ (p.lastDart h).symm) ↔
      p.getVert 1 ≠ p.getVert k := by
    have hd (h : ¬p.Nil) : p.firstDart h = (p.lastDart h).symm ↔
        p.getVert 1 = p.getVert k := by
      rw [Dart.ext_iff, Walk.firstDart_toProd, Dart.symm_toProd, Walk.lastDart_toProd]
      change (u, p.getVert 1) = (u, p.getVert (p.length - 1)) ↔ _
      simp only [Prod.mk.injEq, true_and, hp, Nat.add_sub_cancel]
    simp only [ne_eq, hd]
    exact ⟨fun h ↦ h hnil, fun h _ ↦ h⟩
  rw [Walk.isNonBacktrackingCycle_iff, ← Walk.isChain_ne_edges_iff,
    Walk.isChain_ne_edges_iff_getVert_ne, htail]
  simp only [IsCyclicallyReduced, getVert_finRotate hp]
  refine ⟨fun h ↦ ⟨fun j hj ↦ ?_, ?_⟩, fun ⟨h, ht⟩ i ↦ ⟨p.adj_getVert_succ (by omega), ?_⟩⟩
  · have := (h ⟨j, by omega⟩).2
    rwa [coe_finRotate_of_ne_last (Fin.ne_of_val_ne (by simp; omega))] at this
  · have := (h (Fin.last k)).2
    rw [finRotate_last, Fin.val_last, Fin.val_zero] at this
    exact fun he ↦ this he.symm
  · by_cases hi : i = Fin.last k
    · rw [hi, finRotate_last, Fin.val_last, Fin.val_zero]
      exact fun he ↦ ht he.symm
    · rw [coe_finRotate_of_ne_last hi]
      exact h i (by have := Fin.val_lt_last hi; omega)

/-- The closed walk through the vertices `a 0, a 1, …, a k, a 0` of a sequence whose consecutive
entries are adjacent. -/
private def walkOfFn {k : ℕ} (a : Fin (k + 1) → V)
    (ha : ∀ i, G.Adj (a i) (a (finRotate (k + 1) i))) : G.Walk (a 0) (a 0) :=
  (Walk.ofSupport (List.ofFn fun j : Fin (k + 2) ↦ a ⟨j % (k + 1), Nat.mod_lt _ k.succ_pos⟩)
    (mt List.ofFn_eq_nil_iff.1 (Nat.succ_ne_zero _)) (List.isChain_iff_getElem.2 fun j hj ↦ by
      rw [List.length_ofFn] at hj
      rw [List.getElem_ofFn, List.getElem_ofFn]
      convert ha ⟨j, by omega⟩ using 1
      · simp only [Nat.mod_eq_of_lt (show j < k + 1 by omega)]
      · congr 1
        apply Fin.ext
        simpa using (Fin.coe_finRotate_pow 1 (⟨j, by omega⟩ : Fin (k + 1))).symm)).copy
    (by rw [List.head_ofFn]; exact congrArg a (Fin.ext (by simp)))
    (by rw [List.getLast_ofFn]; exact congrArg a (Fin.ext (by simp)))

/-- The vertex at position `i ≤ k` of `walkOfFn a` is `a i`. -/
private theorem getVert_walkOfFn {k : ℕ} (a : Fin (k + 1) → V)
    (ha : ∀ i, G.Adj (a i) (a (finRotate (k + 1) i))) (i : Fin (k + 1)) :
    (walkOfFn a ha).getVert i = a i := by
  rw [walkOfFn, Walk.getVert_copy, Walk.getVert_eq_support_getElem _
    (by rw [Walk.length_ofSupport, List.length_ofFn]; omega)]
  simp only [Walk.support_ofSupport, List.getElem_ofFn, Nat.mod_eq_of_lt i.isLt]

/-- The walk `walkOfFn a` has length `k + 1`. -/
private theorem length_walkOfFn {k : ℕ} (a : Fin (k + 1) → V)
    (ha : ∀ i, G.Adj (a i) (a (finRotate (k + 1) i))) : (walkOfFn a ha).length = k + 1 := by
  rw [walkOfFn, Walk.length_copy, Walk.length_ofSupport, List.length_ofFn]
  omega

/-- A closed walk of length `k + 1` is determined by its first `k + 1` vertices. -/
private theorem sigma_walk_eq {k : ℕ} {u u' : V} {p : G.Walk u u} {q : G.Walk u' u'}
    (hp : p.length = k + 1) (hq : q.length = k + 1)
    (h : ∀ i : Fin (k + 1), p.getVert i = q.getVert i) :
    (⟨u, p⟩ : Σ w, G.Walk w w) = ⟨u', q⟩ := by
  obtain rfl : u = u' := by simpa using h 0
  refine congrArg (Sigma.mk u) (Walk.ext_support (List.ext_getElem (by simp [hp, hq]) ?_))
  intro j hj _
  rw [Walk.support_getElem_eq_getVert, Walk.support_getElem_eq_getVert]
  simp only [Walk.length_support, hp] at hj
  by_cases hjk : j < k + 1
  · exact h ⟨j, hjk⟩
  · have e1 := p.getVert_length
    have e2 := q.getVert_length
    rw [hp] at e1
    rw [hq] at e2
    rw [show j = k + 1 by omega, e1, e2]

/-- **Cyclically reduced sequences are closed non-backtracking walks.** For `m ≥ 1`, reading off
the vertices of a closed non-backtracking walk of length `m` without tail is a bijection onto the
cyclically reduced sequences of length `m`, so their number is `N_m`. For `m = 0` the statement
fails: there is one empty sequence, while `N₀` is the number of vertices. -/
theorem cyclicallyReducedCount_eq {m : ℕ} (hm : 0 < m) :
    G.cyclicallyReducedCount m = G.closedNonBacktrackingCount m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm
  rw [zero_add] at *
  have ha (a : {a : Fin (k + 1) → V // G.IsCyclicallyReduced (k + 1) a}) (i : Fin (k + 1)) :
      G.Adj (a.val i) (a.val (finRotate (k + 1) i)) := (a.property i).1
  let e : {c : Σ u : V, G.Walk u u // c.snd.length = k + 1 ∧ c.snd.IsNonBacktrackingCycle} ≃
      {a : Fin (k + 1) → V // G.IsCyclicallyReduced (k + 1) a} :=
    { toFun c := ⟨fun i ↦ c.val.snd.getVert i,
        (isCyclicallyReduced_getVert_iff c.property.1).2 c.property.2⟩
      invFun a := ⟨⟨a.val 0, walkOfFn a.val (ha a)⟩, length_walkOfFn a.val (ha a), by
        rw [← isCyclicallyReduced_getVert_iff (length_walkOfFn a.val (ha a))]
        simpa only [getVert_walkOfFn] using a.property⟩
      left_inv c := Subtype.ext (sigma_walk_eq (length_walkOfFn _ (ha _)) c.property.1
        (getVert_walkOfFn _ (ha _)))
      right_inv a := Subtype.ext (funext (getVert_walkOfFn a.val (ha a))) }
  rw [cyclicallyReducedCount_def, closedNonBacktrackingCount_def]
  exact (Nat.card_congr e).symm

/-! ### Primitive sequences -/

/-- The local conditions of a cyclically reduced sequence, for a stream. -/
private def IsLocallyReduced (G : SimpleGraph V) (f : Stream' V) : Prop :=
  ∀ i, G.Adj (f i) (f (i + 1)) ∧ f i ≠ f (i + 2)

/-- A sequence is cyclically reduced exactly when its periodic map is locally reduced. -/
private theorem isCyclicallyReduced_iff_finPeriodicEquiv {m : ℕ} [NeZero m] {a : Fin m → V} :
    G.IsCyclicallyReduced m a ↔ IsLocallyReduced G (Stream'.finPeriodicEquiv m a).val := by
  have hrot (i : Fin m) : finRotate m i = ⟨(i + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩ :=
    Fin.ext (by simpa using Fin.coe_finRotate_pow 1 i)
  simp only [IsCyclicallyReduced, IsLocallyReduced, Stream'.finPeriodicEquiv_apply, hrot,
    Nat.mod_add_mod, add_assoc]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · simpa only [Nat.mod_add_mod] using h ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩
  · simpa only [Nat.mod_eq_of_lt i.isLt] using h i

/-- The tail operation preserves the local graph conditions. -/
private def reducedTail (f : {f : Stream' V // IsLocallyReduced G f}) :
    {f : Stream' V // IsLocallyReduced G f} :=
  ⟨Stream'.tail f.val, fun i ↦ f.property (i + 1)⟩

/-- Restricting the tail operation to locally reduced streams preserves periods. -/
private theorem isPeriodicPt_reducedTail_iff {n : ℕ}
    {f : {f : Stream' V // IsLocallyReduced G f}} :
    IsPeriodicPt reducedTail n f ↔ IsPeriodicPt Stream'.tail n f.val := by
  have h : (reducedTail^[n] f).val = Stream'.tail^[n] f.val :=
    (Semiconj.iterate_right (f := Subtype.val) (fun _ ↦ rfl) n).eq f
  change reducedTail^[n] f = f ↔ Stream'.tail^[n] f.val = f.val
  rw [← h, Subtype.ext_iff]

/-- Restricting the tail operation to locally reduced streams preserves minimal periods. -/
private theorem minimalPeriod_reducedTail (f : {f : Stream' V // IsLocallyReduced G f}) :
    minimalPeriod reducedTail f = minimalPeriod Stream'.tail f.val :=
  minimalPeriod_eq_minimalPeriod_iff.2 fun _ ↦ isPeriodicPt_reducedTail_iff

/-- Cyclically reduced sequences are periodic points of the restricted tail operation. -/
private def cyclicallyReducedEquiv (m : ℕ) [NeZero m] :
    {a : Fin m → V // G.IsCyclicallyReduced m a} ≃ ptsOfPeriod (reducedTail (G := G)) m where
  toFun a := ⟨⟨(Stream'.finPeriodicEquiv m a.val).val,
    isCyclicallyReduced_iff_finPeriodicEquiv.1 a.property⟩,
    isPeriodicPt_reducedTail_iff.2 (Stream'.finPeriodicEquiv m a.val).property⟩
  invFun f := ⟨(Stream'.finPeriodicEquiv m).symm
    ⟨f.val.val, isPeriodicPt_reducedTail_iff.1 f.property⟩, by
      rw [isCyclicallyReduced_iff_finPeriodicEquiv, Equiv.apply_symm_apply]
      exact f.val.property⟩
  left_inv a := Subtype.ext ((Stream'.finPeriodicEquiv m).symm_apply_apply a.val)
  right_inv f := Subtype.ext (Subtype.ext (by simp only [Equiv.apply_symm_apply]))

/-- `N_m` counts periodic points of the restricted tail operation. -/
private theorem cyclicallyReducedCount_eq_natCard {m : ℕ} [NeZero m] :
    G.cyclicallyReducedCount m = Nat.card (ptsOfPeriod (reducedTail (G := G)) m) :=
  Nat.card_congr (cyclicallyReducedEquiv m)

/-- Primitive sequences have minimal period `m` under the restricted tail operation. -/
private def primitiveEquiv (m : ℕ) [NeZero m] :
    {a : Fin m → V // G.IsCyclicallyReduced m a ∧
      ∀ d, 0 < d → d < m → a ∘ (finRotate m)^[d] ≠ a} ≃
      {f : {f : Stream' V // IsLocallyReduced G f} | minimalPeriod reducedTail f = m} where
  toFun a := ⟨⟨(Stream'.finPeriodicEquiv m a.val).val,
    isCyclicallyReduced_iff_finPeriodicEquiv.1 a.property.1⟩,
    (minimalPeriod_reducedTail _).trans
      (Stream'.forall_comp_iterate_finRotate_ne_iff.1 a.property.2)⟩
  invFun f := ⟨(Stream'.finPeriodicEquiv m).symm ⟨f.val.val,
    isPeriodicPt_reducedTail_iff.1
      (isPeriodicPt_iff_minimalPeriod_dvd.2 f.property.dvd)⟩, by
      rw [isCyclicallyReduced_iff_finPeriodicEquiv, Stream'.forall_comp_iterate_finRotate_ne_iff,
        Equiv.apply_symm_apply]
      exact ⟨f.val.property, (minimalPeriod_reducedTail _).symm.trans f.property⟩⟩
  left_inv a := Subtype.ext ((Stream'.finPeriodicEquiv m).symm_apply_apply a.val)
  right_inv f := Subtype.ext (Subtype.ext (by simp only [Equiv.apply_symm_apply]))

/-- `P_m` counts points of minimal period `m` under the restricted tail operation. -/
private theorem primitiveCount_eq_natCard {m : ℕ} [NeZero m] :
    G.primitiveCount m =
      Nat.card {f : {f : Stream' V // IsLocallyReduced G f} | minimalPeriod reducedTail f = m} :=
  Nat.card_congr (primitiveEquiv m)

/-- **Primitive sequences.** On a finite vertex type, for `m ≥ 1`, the number of cyclically
reduced sequences of length `m` is `∑_{d ∣ m} P_d`, since every one is the repetition of a
unique primitive sequence whose length `d` is its least period; and `m ∣ P_m`, since the rotations
act freely on the primitive sequences. -/
theorem cyclicallyReducedCount_eq_sum_primitiveCount [Finite V] {m : ℕ} (hm : 0 < m) :
    G.cyclicallyReducedCount m = ∑ d ∈ m.divisors, G.primitiveCount d ∧
      m ∣ G.primitiveCount m := by
  have : NeZero m := ⟨hm.ne'⟩
  have : Finite (ptsOfPeriod (reducedTail (G := G)) m) :=
    Finite.of_equiv _ (cyclicallyReducedEquiv m)
  refine ⟨?_, ?_⟩
  · rw [cyclicallyReducedCount_eq_natCard,
      natCard_ptsOfPeriod_eq_sum_natCard_setOfPred_minimalPeriod_eq hm.ne' (Set.toFinite _)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have : NeZero d := ⟨Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)⟩
    exact primitiveCount_eq_natCard.symm
  · rw [primitiveCount_eq_natCard]
    exact dvd_natCard_setOfPred_minimalPeriod_eq hm.ne'

end SimpleGraph
