/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Hashimoto
import TauCeti.Combinatorics.SimpleGraph.WalkFrom
import TauCeti.Data.Fin.Basic
import TauCeti.Logic.Equiv.Fin.Rotate
import TauCeti.Dynamics.PeriodicPts.MinimalPeriodCard
import TauCeti.Dynamics.SymbolicDynamics.Shift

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
* `SimpleGraph.sum_divisors_mul_primitiveCount_div`: `∑_{d ∣ m} d (P_d / d) = N_m` for `m ≠ 0`,
  with `N_m` the number of closed non-backtracking walks of length `m`.

## Implementation notes

A sequence `a : Fin m → V` is identified with the `m`-periodic map `i ↦ a (i mod m)` on `ℕ`, so
that rotations become the one-sided shift `SymbolicDynamics.FullShift.shift 1`,
`f ↦ (i ↦ f (1 + i))`, and the least period of a sequence is the minimal period
(`Function.minimalPeriod`) of the shift at that map
(`SymbolicDynamics.FullShift.wordEquivPeriodicPt`).

The definitions follow B. Braams, `lean-ASGT` (<https://github.com/bjbraams/lean-ASGT>),
file `ASGT/ExpanderGraphs/Ihara.lean`.

## References

* A. Lubotzky, *Discrete Groups, Expanding Graphs and Invariant Measures*, Progress in
  Mathematics 125, Birkhäuser, 1994, §4.4, p. 58.
* A. Terras, *Zeta Functions of Graphs: A Stroll through the Garden*, Cambridge Studies in
  Advanced Mathematics 128, Cambridge University Press, 2011, Chapter 2.
-/

public section

open Finset Function SymbolicDynamics.FullShift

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
      have hpen : p.penultimate = p.getVert k :=
        congrArg p.getVert (show p.length - 1 = k by omega)
      simp only [Dart.ext_iff, Walk.firstDart_toProd, Dart.symm_toProd, Walk.lastDart_toProd,
        Prod.swap_prod_mk, Prod.mk.injEq, true_and, hpen]
    simp only [ne_eq, hd]
    exact ⟨fun h ↦ h hnil, fun h _ ↦ h⟩
  rw [Walk.isNonBacktrackingCycle_iff, ← Walk.isChain_ne_edges_iff,
    Walk.isChain_ne_edges_iff_getVert_ne, htail]
  simp only [IsCyclicallyReduced, Walk.getVert_finRotate hp]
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

/-- **Cyclically reduced sequences are closed non-backtracking walks.** For `m ≥ 1`, reading off
the vertices of a closed non-backtracking walk of length `m` without tail is a bijection onto the
cyclically reduced sequences of length `m`, so their number is `N_m`. For `m = 0` the statement
fails in general: there is one empty sequence, while `N₀ = Nat.card V`. -/
theorem cyclicallyReducedCount_eq {m : ℕ} (hm : 0 < m) :
    G.cyclicallyReducedCount m = G.closedNonBacktrackingCount m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm.ne'
  have ha (a : {a : Fin (k + 1) → V // G.IsCyclicallyReduced (k + 1) a}) (i : Fin (k + 1)) :
      G.Adj (a.val i) (a.val (finRotate (k + 1) i)) := (a.property i).1
  let e : {c : Σ u : V, G.Walk u u // c.snd.length = k + 1 ∧ c.snd.IsNonBacktrackingCycle} ≃
      {a : Fin (k + 1) → V // G.IsCyclicallyReduced (k + 1) a} :=
    { toFun c := ⟨fun i ↦ c.val.snd.getVert i,
        (isCyclicallyReduced_getVert_iff c.property.1).2 c.property.2⟩
      invFun a := ⟨⟨a.val 0, Walk.ofFnCyclic a.val (ha a)⟩, Walk.length_ofFnCyclic a.val (ha a), by
        rw [← isCyclicallyReduced_getVert_iff (Walk.length_ofFnCyclic a.val (ha a))]
        simpa only [Walk.getVert_ofFnCyclic] using a.property⟩
      left_inv c := Subtype.ext (Walk.sigma_eq_of_getVert_eq (Walk.length_ofFnCyclic _ (ha _))
        c.property.1 (Walk.getVert_ofFnCyclic _ (ha _)))
      right_inv a := Subtype.ext (funext (Walk.getVert_ofFnCyclic a.val (ha a))) }
  rw [cyclicallyReducedCount_def, closedNonBacktrackingCount_def]
  exact (Nat.card_congr e).symm

/-! ### Primitive sequences -/

/-- The local conditions of a cyclically reduced sequence, for a map on `ℕ`. -/
private def IsLocallyReduced (G : SimpleGraph V) (f : ℕ → V) : Prop :=
  ∀ i, G.Adj (f i) (f (i + 1)) ∧ f i ≠ f (i + 2)

/-- A sequence is cyclically reduced exactly when its periodic map is locally reduced. -/
private theorem isCyclicallyReduced_iff_wordEquivPeriodicPt {m : ℕ} [NeZero m] {a : Fin m → V} :
    G.IsCyclicallyReduced m a ↔ IsLocallyReduced G (wordEquivPeriodicPt m a).val := by
  -- one rotation is the first iterate of the rotation
  have hrot (i : Fin m) : finRotate m i = ⟨(i + 1) % m, Nat.mod_lt _ i.pos⟩ :=
    Fin.iterate_finRotate_apply 1 i
  rw [IsCyclicallyReduced, Fin.forall_iff_forall_mod]
  simp only [IsLocallyReduced, wordEquivPeriodicPt_apply_coe, hrot, Nat.mod_add_mod, add_assoc]

/-- The one-sided shift preserves the local graph conditions. -/
private def reducedTail (f : {f : ℕ → V // IsLocallyReduced G f}) :
    {f : ℕ → V // IsLocallyReduced G f} :=
  ⟨shift (1 : ℕ) f.val, fun i ↦ by
    simpa only [shift_apply, add_comm 1, add_assoc, Nat.reduceAdd] using f.property (i + 1)⟩

/-- Restricting the shift to locally reduced maps preserves periods. -/
private theorem isPeriodicPt_reducedTail_iff {n : ℕ}
    {f : {f : ℕ → V // IsLocallyReduced G f}} :
    IsPeriodicPt reducedTail n f ↔ IsPeriodicPt (shift (1 : ℕ)) n f.val := by
  have h : (reducedTail^[n] f).val = (shift (1 : ℕ))^[n] f.val :=
    (Semiconj.iterate_right (f := Subtype.val) (fun _ ↦ rfl) n).eq f
  rw [IsPeriodicPt, IsFixedPt, IsPeriodicPt, IsFixedPt, ← h, Subtype.ext_iff]

/-- Restricting the shift to locally reduced maps preserves minimal periods. -/
private theorem minimalPeriod_reducedTail (f : {f : ℕ → V // IsLocallyReduced G f}) :
    minimalPeriod reducedTail f = minimalPeriod (shift (1 : ℕ)) f.val :=
  minimalPeriod_eq_minimalPeriod_iff.2 fun _ ↦ isPeriodicPt_reducedTail_iff

/-- Cyclically reduced sequences are periodic points of the restricted shift. -/
private def cyclicallyReducedEquiv (m : ℕ) [NeZero m] :
    {a : Fin m → V // G.IsCyclicallyReduced m a} ≃ ptsOfPeriod (reducedTail (G := G)) m where
  toFun a := ⟨⟨(wordEquivPeriodicPt m a.val).val,
    isCyclicallyReduced_iff_wordEquivPeriodicPt.1 a.property⟩,
    isPeriodicPt_reducedTail_iff.2 (wordEquivPeriodicPt m a.val).property⟩
  invFun f := ⟨(wordEquivPeriodicPt m).symm
    ⟨f.val.val, isPeriodicPt_reducedTail_iff.1 f.property⟩, by
      rw [isCyclicallyReduced_iff_wordEquivPeriodicPt, Equiv.apply_symm_apply]
      exact f.val.property⟩
  left_inv a := Subtype.ext ((wordEquivPeriodicPt m).symm_apply_apply a.val)
  right_inv f := Subtype.ext (Subtype.ext (by simp only [Equiv.apply_symm_apply]))

/-- `N_m` counts periodic points of the restricted shift. -/
private theorem cyclicallyReducedCount_eq_natCard {m : ℕ} [NeZero m] :
    G.cyclicallyReducedCount m = Nat.card (ptsOfPeriod (reducedTail (G := G)) m) :=
  Nat.card_congr (cyclicallyReducedEquiv m)

/-- Primitive sequences have minimal period `m` under the restricted shift. -/
private def primitiveEquiv (m : ℕ) [NeZero m] :
    {a : Fin m → V // G.IsCyclicallyReduced m a ∧
      ∀ d, 0 < d → d < m → a ∘ (finRotate m)^[d] ≠ a} ≃
      {f : {f : ℕ → V // IsLocallyReduced G f} | minimalPeriod reducedTail f = m} where
  toFun a := ⟨⟨(wordEquivPeriodicPt m a.val).val,
    isCyclicallyReduced_iff_wordEquivPeriodicPt.1 a.property.1⟩,
    (minimalPeriod_reducedTail _).trans
      (forall_comp_iterate_finRotate_ne_iff.1 a.property.2)⟩
  invFun f := ⟨(wordEquivPeriodicPt m).symm ⟨f.val.val,
    isPeriodicPt_reducedTail_iff.1
      (isPeriodicPt_iff_minimalPeriod_dvd.2 f.property.dvd)⟩, by
      rw [isCyclicallyReduced_iff_wordEquivPeriodicPt, forall_comp_iterate_finRotate_ne_iff,
        Equiv.apply_symm_apply]
      exact ⟨f.val.property, (minimalPeriod_reducedTail _).symm.trans f.property⟩⟩
  left_inv a := Subtype.ext ((wordEquivPeriodicPt m).symm_apply_apply a.val)
  right_inv f := Subtype.ext (Subtype.ext (by simp only [Equiv.apply_symm_apply]))

/-- `P_m` counts points of minimal period `m` under the restricted shift. -/
private theorem primitiveCount_eq_natCard {m : ℕ} [NeZero m] :
    G.primitiveCount m =
      Nat.card {f : {f : ℕ → V // IsLocallyReduced G f} | minimalPeriod reducedTail f = m} :=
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

/-- On a finite vertex type, `∑_{d ∣ m} d (P_d / d) = N_m` for `m ≠ 0`: the number of prime
cycles of length `d` is `P_d / d`, and every closed non-backtracking walk of length `m` winds a
prime cycle of length `d ∣ m`, starting at one of its `d` positions. -/
theorem sum_divisors_mul_primitiveCount_div [Finite V] {m : ℕ} (hm : m ≠ 0) :
    ∑ d ∈ m.divisors, (d : ℤ) * ((G.primitiveCount d / d : ℕ) : ℤ) =
      (G.closedNonBacktrackingCount m : ℤ) := by
  rw [← G.cyclicallyReducedCount_eq (Nat.pos_of_ne_zero hm),
    (G.cyclicallyReducedCount_eq_sum_primitiveCount (Nat.pos_of_ne_zero hm)).1, Nat.cast_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [← Nat.cast_mul, Nat.mul_div_cancel'
    (G.cyclicallyReducedCount_eq_sum_primitiveCount (Nat.pos_of_mem_divisors hd)).2]

end SimpleGraph
