/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Hashimoto
import TauCeti.Data.Fin.Basic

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
with `0 < d < m`, and `0` when there are infinitely many. It is `m` times the number of prime
cycles of length `m`. -/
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

/-- The rotation of `Fin m` adds `1` modulo `m`. -/
private theorem finRotate_eq_mk {m : ℕ} (i : Fin m) :
    finRotate m i = ⟨(i + 1) % m, Nat.mod_lt _ i.pos⟩ :=
  Fin.ext (by simpa using Fin.coe_finRotate_pow 1 i)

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
    refine ⟨fun h he ↦ h hnil ?_, fun h _ he ↦ h ?_⟩
    · ext <;> simp [Walk.firstDart, Walk.lastDart, Walk.snd, Walk.penultimate, hp, he]
    · simpa [Walk.firstDart, Walk.lastDart, Walk.snd, Walk.penultimate, hp] using
        congrArg (fun d : G.Dart ↦ d.toProd.2) he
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
      simpa only [finRotate_eq_mk, Nat.mod_eq_of_lt (show j < k + 1 by omega)] using
        ha ⟨j, by omega⟩)).copy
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

/-- The shift `f ↦ (i ↦ f (i + 1))` of maps on `ℕ`. -/
private def shift (f : ℕ → V) : ℕ → V := fun i ↦ f (i + 1)

/-- The `n`-th iterate of the shift is the shift by `n`. -/
private theorem iterate_shift (n : ℕ) (f : ℕ → V) (i : ℕ) : shift^[n] f i = f (i + n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', shift, ih, add_right_comm, add_assoc]

/-- A map on `ℕ` is a periodic point of the shift with period `n` when `f (i + n) = f i`. -/
private theorem isPeriodicPt_shift_iff {n : ℕ} {f : ℕ → V} :
    IsPeriodicPt shift n f ↔ ∀ i, f (i + n) = f i := by
  simp only [IsPeriodicPt, IsFixedPt, funext_iff, iterate_shift]

/-- An `n`-periodic map on `ℕ` takes the same value at `j` and at `j % n`. -/
private theorem apply_mod_of_isPeriodicPt {n : ℕ} {f : ℕ → V} (hf : IsPeriodicPt shift n f)
    (j : ℕ) : f (j % n) = f j := by
  conv_rhs => rw [← Nat.mod_add_div j n]
  induction j / n with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, ← add_assoc, isPeriodicPt_shift_iff.1 hf, ih]

/-- The local conditions of a cyclically reduced sequence, for a map on `ℕ`. -/
private def IsLocallyReduced (G : SimpleGraph V) (f : ℕ → V) : Prop :=
  ∀ i, G.Adj (f i) (f (i + 1)) ∧ f i ≠ f (i + 2)

/-- Sequences of length `m ≥ 1` are the `m`-periodic maps on `ℕ`. -/
private def periodicEquiv (m : ℕ) [NeZero m] :
    (Fin m → V) ≃ {f : ℕ → V // IsPeriodicPt shift m f} where
  toFun a := ⟨fun i ↦ a ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩,
    isPeriodicPt_shift_iff.2 fun i ↦ by simp only [Nat.add_mod_right]⟩
  invFun f i := f.val i
  left_inv a := funext fun i ↦ by simp only [Nat.mod_eq_of_lt i.isLt]
  right_inv f := Subtype.ext (funext (apply_mod_of_isPeriodicPt f.property))

/-- The periodic map of a sequence `a` takes the value `a (i mod m)` at `i`. -/
private theorem periodicEquiv_apply (m : ℕ) [NeZero m] (a : Fin m → V) (i : ℕ) :
    (periodicEquiv m a).val i = a ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩ :=
  rfl

/-- A sequence is cyclically reduced exactly when its periodic map is locally reduced. -/
private theorem isCyclicallyReduced_iff_periodicEquiv {m : ℕ} [NeZero m] {a : Fin m → V} :
    G.IsCyclicallyReduced m a ↔ IsLocallyReduced G (periodicEquiv m a).val := by
  simp only [IsCyclicallyReduced, IsLocallyReduced, periodicEquiv_apply, finRotate_eq_mk,
    Nat.mod_add_mod, add_assoc]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · simpa only [Nat.mod_add_mod] using h ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩
  · simpa only [Nat.mod_eq_of_lt i.isLt] using h i

/-- A sequence is fixed by the rotation by `e` exactly when `e` is a period of its periodic map. -/
private theorem comp_iterate_finRotate_eq_iff {m : ℕ} [NeZero m] {a : Fin m → V} {e : ℕ} :
    a ∘ (finRotate m)^[e] = a ↔ IsPeriodicPt shift e (periodicEquiv m a).val := by
  have hrot (i : Fin m) : (finRotate m)^[e] i = ⟨(i + e) % m, Nat.mod_lt _ (NeZero.pos m)⟩ := by
    rw [← Equiv.Perm.coe_pow]
    exact Fin.ext (Fin.coe_finRotate_pow e i)
  simp only [isPeriodicPt_shift_iff, periodicEquiv_apply, funext_iff, comp_apply, hrot]
  refine ⟨fun h j ↦ ?_, fun h i ↦ ?_⟩
  · simpa only [Nat.mod_add_mod] using h ⟨j % m, Nat.mod_lt _ (NeZero.pos m)⟩
  · simpa only [Nat.mod_eq_of_lt i.isLt] using h i

/-- A sequence of length `m` is primitive exactly when its periodic map has minimal period `m`. -/
private theorem isPrimitive_iff_minimalPeriod {m : ℕ} [NeZero m] {a : Fin m → V} :
    (∀ d, 0 < d → d < m → a ∘ (finRotate m)^[d] ≠ a) ↔
      minimalPeriod shift (periodicEquiv m a).val = m := by
  have hm := (periodicEquiv m a).property
  simp only [ne_eq, comp_iterate_finRotate_eq_iff]
  refine ⟨fun h ↦ ?_, fun h d hd hdm hper ↦ ?_⟩
  swap
  · have := hper.minimalPeriod_le hd
    omega
  refine (hm.minimalPeriod_le (NeZero.pos m)).antisymm (not_lt.1 fun hlt ↦ ?_)
  exact h _ (hm.minimalPeriod_pos (NeZero.pos m)) hlt (isPeriodicPt_minimalPeriod _ _)

/-- The cyclically reduced sequences of length `m ≥ 1` are the locally reduced `m`-periodic maps
on `ℕ`. -/
private theorem cyclicallyReducedCount_eq_natCard {m : ℕ} [NeZero m] :
    G.cyclicallyReducedCount m =
      Nat.card {f : ℕ → V // IsPeriodicPt shift m f ∧ IsLocallyReduced G f} :=
  Nat.card_congr (((periodicEquiv m).subtypeEquiv fun _ ↦
    isCyclicallyReduced_iff_periodicEquiv).trans (Equiv.subtypeSubtypeEquivSubtypeInter _ _))

/-- The primitive sequences of length `m ≥ 1` are the locally reduced maps on `ℕ` of minimal
period `m`. -/
private def primitiveEquiv (m : ℕ) [NeZero m] :
    {a : Fin m → V // G.IsCyclicallyReduced m a ∧
      ∀ d, 0 < d → d < m → a ∘ (finRotate m)^[d] ≠ a} ≃
      {f : ℕ → V // minimalPeriod shift f = m ∧ IsLocallyReduced G f} where
  toFun a := ⟨(periodicEquiv m a.val).val, isPrimitive_iff_minimalPeriod.1 a.property.2,
    isCyclicallyReduced_iff_periodicEquiv.1 a.property.1⟩
  invFun f := ⟨(periodicEquiv m).symm ⟨f.val, by
      have h := isPeriodicPt_minimalPeriod shift f.val
      rwa [f.property.1] at h⟩, by
    rw [isCyclicallyReduced_iff_periodicEquiv, isPrimitive_iff_minimalPeriod,
      Equiv.apply_symm_apply]
    exact ⟨f.property.2, f.property.1⟩⟩
  left_inv a := Subtype.ext ((periodicEquiv m).symm_apply_apply a.val)
  right_inv f := Subtype.ext (by simp only [Equiv.apply_symm_apply])

/-- `P_m` counts the locally reduced maps on `ℕ` of minimal period `m`, for `m ≥ 1`. -/
private theorem primitiveCount_eq_natCard {m : ℕ} [NeZero m] :
    G.primitiveCount m = Nat.card {f : ℕ → V // minimalPeriod shift f = m ∧ IsLocallyReduced G f} :=
  Nat.card_congr (primitiveEquiv m)

/-- The rotations act freely on the primitive sequences of length `m`, so `m ∣ P_m`. -/
private theorem dvd_natCard_minimalPeriod {m : ℕ} (hm : 0 < m)
    [Finite {f : ℕ → V // minimalPeriod shift f = m ∧ IsLocallyReduced G f}] :
    m ∣ Nat.card {f : ℕ → V // minimalPeriod shift f = m ∧ IsLocallyReduced G f} := by
  set T := {f : ℕ → V // minimalPeriod shift f = m ∧ IsLocallyReduced G f}
  have hper (f : T) : IsPeriodicPt shift m f.val := by
    have h := isPeriodicPt_minimalPeriod shift f.val
    rwa [f.property.1] at h
  have hmem (f : T) : f.val ∈ periodicPts shift := mk_mem_periodicPts hm (hper f)
  -- the shift restricted to `T`
  let σ : T → T := fun f ↦ ⟨shift f.val, (minimalPeriod_apply (hmem f)).trans f.property.1,
    fun i ↦ f.property.2 (i + 1)⟩
  have hσ : ∀ n (f : T), (σ^[n] f).val = shift^[n] f.val :=
    fun n ↦ (Semiconj.iterate_right (f := Subtype.val) (fun _ ↦ rfl) n).eq
  let τ : Equiv.Perm T :=
    { toFun := σ
      invFun := σ^[m - 1]
      left_inv f := Subtype.ext (by
        rw [← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hm, hσ]
        exact hper f)
      right_inv f := Subtype.ext (by
        rw [← iterate_succ_apply' σ, Nat.succ_eq_add_one, Nat.sub_add_cancel hm, hσ]
        exact hper f) }
  have horbit (f : T) : Nat.card (MulAction.orbit (Subgroup.zpowers τ) f) = m := by
    rw [Nat.card_congr (MulAction.orbitZPowersEquiv τ f), Nat.card_zmod]
    refine (minimalPeriod_eq_minimalPeriod_iff.2 fun n ↦ ?_).trans f.property.1
    -- the permutation `τ` acts on `T` as the restricted shift `σ`
    rw [IsPeriodicPt, IsFixedPt, IsPeriodicPt, IsFixedPt, ← hσ, ← Subtype.ext_iff]
    rfl
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient (Subgroup.zpowers τ) T)
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits (Subgroup.zpowers τ) T), Nat.card_sigma]
  exact Finset.dvd_sum fun ω _ ↦ (horbit _).symm.dvd

/-- **Primitive sequences.** On a finite vertex type, for `m ≥ 1`, the number of cyclically
reduced sequences of length `m` is `∑_{d ∣ m} P_d`, since every one is the repetition of a
unique primitive sequence whose length `d` is its least period; and `m ∣ P_m`, since the rotations
act freely on the primitive sequences. -/
theorem cyclicallyReducedCount_eq_sum_primitiveCount [Finite V] {m : ℕ} (hm : 0 < m) :
    G.cyclicallyReducedCount m = ∑ d ∈ m.divisors, G.primitiveCount d ∧
      m ∣ G.primitiveCount m := by
  have : NeZero m := ⟨hm.ne'⟩
  have hfin (d : ℕ) [NeZero d] :
      Finite {f : ℕ → V // minimalPeriod shift f = d ∧ IsLocallyReduced G f} :=
    Finite.of_equiv _ (primitiveEquiv d)
  refine ⟨?_, by rw [primitiveCount_eq_natCard]; exact dvd_natCard_minimalPeriod hm⟩
  rw [cyclicallyReducedCount_eq_natCard]
  have hd {d : ℕ} (hd : d ∈ m.divisors) : NeZero d := ⟨Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)⟩
  -- a periodic map is sorted by its minimal period, a divisor of `m`
  let e : {f : ℕ → V // IsPeriodicPt shift m f ∧ IsLocallyReduced G f} ≃
      Σ d : m.divisors, {f : ℕ → V // minimalPeriod shift f = d ∧ IsLocallyReduced G f} :=
    { toFun f := ⟨⟨minimalPeriod shift f.val,
          Nat.mem_divisors.2 ⟨f.property.1.minimalPeriod_dvd, hm.ne'⟩⟩, ⟨f.val, rfl, f.property.2⟩⟩
      invFun x := ⟨x.snd.val, isPeriodicPt_iff_minimalPeriod_dvd.2
        (by rw [x.snd.property.1]; exact Nat.dvd_of_mem_divisors x.fst.property),
        x.snd.property.2⟩
      left_inv _ := rfl
      right_inv := by
        rintro ⟨⟨d, hd⟩, ⟨f, hfd, hf⟩⟩
        dsimp only at hfd
        subst hfd
        rfl }
  have (d : m.divisors) :
      Finite {f : ℕ → V // minimalPeriod shift f = d ∧ IsLocallyReduced G f} :=
    have := hd d.property
    hfin d
  rw [Nat.card_congr e, Nat.card_sigma, ← Finset.sum_coe_sort m.divisors]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have := hd d.property
  exact primitiveCount_eq_natCard.symm

end SimpleGraph
