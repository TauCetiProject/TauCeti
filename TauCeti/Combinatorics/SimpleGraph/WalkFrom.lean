/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.List.ChainOfFn
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Walks recorded as vertex sequences

A walk in a simple graph `G` with `m` steps starting at `v₀` can be recorded by its sequence of
`m + 1` vertices `s : Fin (m + 1) → V`: the sequence starts at `v₀` and consecutive vertices are
adjacent. This encoding is convenient when walks index the basis of a vector space, as in the path
models of the Temperley–Lieb algebras, since the walks with a fixed number of steps then form a
decidable subset of a finite function type.

## Main definitions

* `SimpleGraph.IsWalkFrom`: a vertex sequence is a walk in `G` from `v₀`.

## Main results

* `SimpleGraph.isWalkFrom_snoc`: a walk extended by one vertex is a walk exactly when the new
  vertex is adjacent to the old endpoint.
* `SimpleGraph.IsWalkFrom.take`: any prefix of a walk from `v₀` is a walk from `v₀`.
* `SimpleGraph.IsWalkFrom.exists_walk`: a vertex sequence that is a walk from `v₀` is the vertex
  sequence of a walk `G.Walk` of the same length.
* `SimpleGraph.IsWalkFrom.update`: moving an interior vertex of a walk whose neighbouring positions
  carry the same vertex to another neighbour of that vertex gives a walk.
* `SimpleGraph.IsWalkFrom.le_add_nsmul_of_adj_le_add`: if each step increases a function with
  values in an ordered additive commutative monoid by at most `d`, then `i` steps increase it by at
  most `i • d`.
* `SimpleGraph.Walk.ofFnCyclic`, `SimpleGraph.Walk.getVert_ofFnCyclic`,
  `SimpleGraph.Walk.length_ofFnCyclic`: a sequence `a : Fin (k + 1) → V` whose consecutive
  entries are adjacent, cyclically, is the vertex sequence of the closed walk
  `a 0, a 1, …, a k, a 0` of length `k + 1`.
* `SimpleGraph.Walk.getVert_finRotate`, `SimpleGraph.Walk.sigma_eq_of_getVert_eq`: along a closed
  walk of length `k + 1`, the vertex after position `i` is the one at the rotated position, and
  such a walk is determined by its first `k + 1` vertices.
* `SimpleGraph.card_isWalkFrom_eq_adjMatrix_pow_apply`: the walks from `v₀` to `v` with `n` steps
  are counted by the entry of the `n`-th power of the adjacency matrix.
* `SimpleGraph.card_closedWalk_eq_trace_adjMatrix_pow`: the closed walks of length `n + 1` are
  counted by the trace of the `(n + 1)`-st power of the adjacency matrix.
-/

public section

open Function

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) (v₀ : V)

/-- `s` is a walk in `G` with `m` steps starting at `v₀`, recorded by its sequence of `m + 1`
vertices. -/
def IsWalkFrom {m : ℕ} (s : Fin (m + 1) → V) : Prop :=
  s 0 = v₀ ∧ ∀ i : Fin m, G.Adj (s i.castSucc) (s i.succ)

instance [DecidableEq V] [DecidableRel G.Adj] {m : ℕ} (s : Fin (m + 1) → V) :
    Decidable (IsWalkFrom G v₀ s) :=
  inferInstanceAs (Decidable (s 0 = v₀ ∧ ∀ i : Fin m, G.Adj (s i.castSucc) (s i.succ)))

variable {G v₀}

/-- A vertex sequence is a walk from `v₀` exactly when it starts at `v₀` and consecutive vertices
are adjacent. -/
theorem isWalkFrom_iff {m : ℕ} (s : Fin (m + 1) → V) :
    IsWalkFrom G v₀ s ↔ s 0 = v₀ ∧ ∀ i : Fin m, G.Adj (s i.castSucc) (s i.succ) :=
  (Iff.rfl)

/-- A walk with no steps is just its starting vertex. -/
@[simp]
theorem isWalkFrom_zero (s : Fin 1 → V) : IsWalkFrom G v₀ s ↔ s 0 = v₀ := by
  simp [isWalkFrom_iff]

/-- A walk from `v₀` starts at `v₀`. -/
theorem IsWalkFrom.apply_zero {m : ℕ} {s : Fin (m + 1) → V} (hs : IsWalkFrom G v₀ s) :
    s 0 = v₀ :=
  ((isWalkFrom_iff s).1 hs).1

/-- A walk extended by one vertex is a walk exactly when the new vertex is adjacent to the old
endpoint. -/
@[simp]
theorem isWalkFrom_snoc {m : ℕ} (s : Fin (m + 1) → V) (y : V) :
    IsWalkFrom G v₀ (Fin.snoc s y : Fin (m + 2) → V) ↔
      IsWalkFrom G v₀ s ∧ G.Adj (s (Fin.last m)) y := by
  rw [IsWalkFrom, IsWalkFrom, Fin.forall_fin_succ']
  simp [and_assoc, Fin.succ_castSucc, -Fin.castSucc_succ]

/-- A vertex sequence is a walk exactly when its initial segment is a walk whose endpoint is
adjacent to the last vertex. -/
theorem isWalkFrom_iff_init {m : ℕ} (s : Fin (m + 2) → V) :
    IsWalkFrom G v₀ s ↔
      IsWalkFrom G v₀ (Fin.init s) ∧ G.Adj (Fin.init s (Fin.last m)) (s (Fin.last (m + 1))) := by
  conv_lhs => rw [← Fin.snoc_init_self s]
  exact isWalkFrom_snoc _ _

/-- Dropping the last step of a walk from `v₀` leaves a walk from `v₀`. -/
theorem IsWalkFrom.init {m : ℕ} {s : Fin (m + 2) → V} (hs : IsWalkFrom G v₀ s) :
    IsWalkFrom G v₀ (Fin.init s) :=
  ((isWalkFrom_iff_init s).1 hs).1

/-- Consecutive vertices of a walk are adjacent. -/
theorem IsWalkFrom.adj {m : ℕ} {s : Fin (m + 1) → V} (hs : IsWalkFrom G v₀ s)
    {a b : Fin (m + 1)} (hab : a.val + 1 = b.val) : G.Adj (s a) (s b) := by
  have h := hs.2 ⟨a, by omega⟩
  rwa [show (⟨a, _⟩ : Fin m).castSucc = a from Fin.ext rfl,
    show (⟨a, _⟩ : Fin m).succ = b from Fin.ext (by simp [hab])] at h

/-- The prefix of length `k ≤ m` of an `m`-step walk from `v₀` is a `k`-step walk from `v₀`. -/
theorem IsWalkFrom.take {m k : ℕ} (hk : k ≤ m) {s : Fin (m + 1) → V} (hs : IsWalkFrom G v₀ s) :
    IsWalkFrom G v₀ (Fin.take (k + 1) (Nat.add_le_add_right hk 1) s) := by
  refine ⟨by simpa [Fin.take_apply] using hs.1, fun i ↦ ?_⟩
  simp only [Fin.take_apply]
  exact hs.adj rfl

/-- Moving the vertex at an interior position `b` of a walk, whose two neighbouring positions
carry the same vertex, to another neighbour of that vertex gives a walk. -/
theorem IsWalkFrom.update {m : ℕ} {s : Fin (m + 1) → V} (hs : IsWalkFrom G v₀ s)
    {a b c : Fin (m + 1)} (hab : a.val + 1 = b.val) (hbc : b.val + 1 = c.val) (hac : s a = s c)
    {x : V} (hx : G.Adj (s a) x) : IsWalkFrom G v₀ (update s b x) := by
  refine ⟨by rw [update_of_ne (Fin.ne_of_val_ne (by rw [Fin.val_zero]; omega))]; exact hs.1,
    fun i ↦ ?_⟩
  by_cases h₁ : i.succ = b
  · have ha : i.castSucc = a := Fin.ext (by simp [← h₁] at hab ⊢; omega)
    rw [h₁, update_self, update_of_ne (by rw [ha]; exact Fin.ne_of_val_ne (by omega)), ha]
    exact hx
  by_cases h₂ : i.castSucc = b
  · have hc : i.succ = c := Fin.ext (by simp [← h₂] at hbc ⊢; omega)
    rw [h₂, update_self, update_of_ne (by rw [hc]; exact Fin.ne_of_val_ne (by omega)), hc,
      ← hac]
    exact hx.symm
  · rw [update_of_ne h₁, update_of_ne h₂]
    exact hs.2 i

/-- If every step in `G` increases a function `f` with values in an ordered additive commutative
monoid by at most `d`, then after `i` steps a walk from `v₀` reaches at most `f v₀ + i • d`. -/
theorem IsWalkFrom.le_add_nsmul_of_adj_le_add {A : Type*} [AddCommMonoid A] [Preorder A]
    [IsOrderedAddMonoid A] {m : ℕ} {s : Fin (m + 1) → V} (hs : IsWalkFrom G v₀ s) (f : V → A)
    (d : A) (hf : ∀ ⦃u v⦄, G.Adj u v → f v ≤ f u + d) (i : Fin (m + 1)) :
    f (s i) ≤ f v₀ + i.val • d := by
  induction i using Fin.induction with
  | zero => simp [hs.1]
  | succ j ih =>
    calc f (s j.succ) ≤ f (s j.castSucc) + d := hf (hs.2 j)
      _ ≤ f v₀ + j.castSucc.val • d + d := by gcongr
      _ = f v₀ + j.succ.val • d := by rw [Fin.val_castSucc, Fin.val_succ, succ_nsmul, add_assoc]

/-- A vertex sequence that is a walk from `v₀` with `m` steps is the vertex sequence of a walk
`G.Walk v₀ (s (Fin.last m))` of length `m`. -/
theorem IsWalkFrom.exists_walk {m : ℕ} {s : Fin (m + 1) → V} (hs : IsWalkFrom G v₀ s) :
    ∃ p : G.Walk v₀ (s (Fin.last m)), p.length = m ∧ ∀ i : Fin (m + 1), p.getVert i = s i := by
  -- the walk through the list of the vertices of `s`
  let p := Walk.ofSupport (List.ofFn s) (by simp)
    (List.isChain_ofFn.2 fun i hi => hs.2 ⟨i, by omega⟩)
  have hl : p.length = m := by simp [p, Walk.length_ofSupport]
  refine ⟨p.copy (by simp [hs.1]) (by rw [List.getLast_ofFn]; congr 1), by simp [hl], fun i => ?_⟩
  rw [Walk.getVert_copy, Walk.getVert_eq_support_getElem _ (by omega)]
  simp only [p, Walk.support_ofSupport, List.getElem_ofFn]

namespace Walk

/-- Along a closed walk of length `k + 1`, the vertex after position `i` is the vertex at the
rotated position. -/
theorem getVert_finRotate {u : V} {k : ℕ} {p : G.Walk u u} (hp : p.length = k + 1)
    (i : Fin (k + 1)) : p.getVert (finRotate (k + 1) i) = p.getVert (i + 1) := by
  rw [coe_finRotate]
  split_ifs with h
  · rw [h, Fin.val_last, ← hp, Walk.getVert_length, Walk.getVert_zero]
  · rfl

/-- The closed walk through the vertices `a 0, a 1, …, a k, a 0` of a sequence whose consecutive
entries are adjacent, cyclically. -/
def ofFnCyclic {k : ℕ} (a : Fin (k + 1) → V)
    (ha : ∀ i, G.Adj (a i) (a (finRotate (k + 1) i))) : G.Walk (a 0) (a 0) :=
  (Walk.ofSupport (List.ofFn fun j : Fin (k + 2) ↦ a ⟨j % (k + 1), Nat.mod_lt _ k.succ_pos⟩)
    (mt List.ofFn_eq_nil_iff.1 (Nat.succ_ne_zero _)) (List.isChain_iff_getElem.2 fun j hj ↦ by
      rw [List.length_ofFn] at hj
      rw [List.getElem_ofFn, List.getElem_ofFn]
      convert ha ⟨j, by omega⟩ using 1
      · simp only [Nat.mod_eq_of_lt (by omega : j < k + 1)]
      · exact congrArg a (Fin.iterate_finRotate_apply 1 ⟨j, by omega⟩).symm)).copy
    (by rw [List.head_ofFn]; exact congrArg a (Fin.ext (by simp)))
    (by rw [List.getLast_ofFn]; exact congrArg a (Fin.ext (by simp)))

/-- The vertex at position `i ≤ k` of `Walk.ofFnCyclic a` is `a i`. -/
@[simp]
theorem getVert_ofFnCyclic {k : ℕ} (a : Fin (k + 1) → V)
    (ha : ∀ i, G.Adj (a i) (a (finRotate (k + 1) i))) (i : Fin (k + 1)) :
    (ofFnCyclic a ha).getVert i = a i := by
  rw [ofFnCyclic, Walk.getVert_copy, Walk.getVert_eq_support_getElem _
    (by rw [Walk.length_ofSupport, List.length_ofFn]; omega)]
  simp only [Walk.support_ofSupport, List.getElem_ofFn, Nat.mod_eq_of_lt i.isLt]

/-- The walk `Walk.ofFnCyclic a` has length `k + 1`. -/
@[simp]
theorem length_ofFnCyclic {k : ℕ} (a : Fin (k + 1) → V)
    (ha : ∀ i, G.Adj (a i) (a (finRotate (k + 1) i))) : (ofFnCyclic a ha).length = k + 1 := by
  rw [ofFnCyclic, Walk.length_copy, Walk.length_ofSupport, List.length_ofFn]
  omega

/-- A closed walk of length `k + 1` is determined, together with its base vertex, by its first
`k + 1` vertices. -/
theorem sigma_eq_of_getVert_eq {k : ℕ} {u u' : V} {p : G.Walk u u} {q : G.Walk u' u'}
    (hp : p.length = k + 1) (hq : q.length = k + 1)
    (h : ∀ i : Fin (k + 1), p.getVert i = q.getVert i) :
    (⟨u, p⟩ : Σ w, G.Walk w w) = ⟨u', q⟩ := by
  obtain rfl : u = u' := by simpa using h 0
  refine congrArg (Sigma.mk u) (Walk.ext_getVert_le_length (hp.trans hq.symm) ?_)
  intro j hj
  by_cases hjk : j < k + 1
  · exact h ⟨j, hjk⟩
  · rw [p.getVert_of_length_le (by omega), q.getVert_of_length_le (by omega)]

end Walk

/-- **Counting walks by powers of the adjacency matrix.** The number of walks in `G` from `v₀`
with `n` steps that end at `v` is the entry at `v₀` and `v` of the `n`-th power of the adjacency
matrix. -/
theorem card_isWalkFrom_eq_adjMatrix_pow_apply [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (n : ℕ) (v : V) :
    Fintype.card {s : Fin (n + 1) → V // IsWalkFrom G v₀ s ∧ s (Fin.last n) = v} =
      (G.adjMatrix ℕ ^ n) v₀ v := by
  rw [Fintype.card_subtype, Finset.card_filter]
  induction n generalizing v with
  | zero =>
    rw [Fintype.sum_eq_single (fun _ ↦ v₀) fun s hs ↦ ite_eq_right_iff.2 fun h ↦
      (hs (funext fun i ↦ by rw [Fin.fin_one_eq_zero i, ((isWalkFrom_zero s).1 h.1)])).elim]
    simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, ← (Fin.snocEquiv fun _ ↦ V).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.snocEquiv_apply, isWalkFrom_snoc, Fin.snoc_last]
    rw [Fintype.sum_eq_single v fun y hy ↦ Finset.sum_eq_zero fun q _ ↦ by simp [hy]]
    simp_rw [← ih, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : G.IsWalkFrom v₀ q <;> simp [hq, adjMatrix_apply]

variable (G) in
/-- **Counting closed walks by the trace.** The number of closed walks `s 0, s 1, …, s n, s 0` of
length `n + 1` in `G` is the trace of the `(n + 1)`-st power of the adjacency matrix. -/
theorem card_closedWalk_eq_trace_adjMatrix_pow [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (n : ℕ) :
    Fintype.card {s : Fin (n + 1) → V //
        (∀ i : Fin n, G.Adj (s i.castSucc) (s i.succ)) ∧ G.Adj (s (Fin.last n)) (s 0)} =
      (G.adjMatrix ℕ ^ (n + 1)).trace := by
  rw [Fintype.card_subtype]
  -- sort the closed walks by their first vertex `v` and their last vertex `u` before closing up
  rw [Finset.card_eq_sum_card_fiberwise (f := fun s ↦ (s 0, s (Fin.last n)))
    (t := (Finset.univ : Finset (V × V))) fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _),
    Fintype.sum_prod_type, Matrix.trace]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Matrix.diag_apply, pow_succ, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← card_isWalkFrom_eq_adjMatrix_pow_apply, Fintype.card_subtype, adjMatrix_apply,
    Finset.filter_filter]
  -- the fibre over `(v, u)` is the set of walks from `v` to `u` if `u` is adjacent to `v`
  by_cases huv : G.Adj u v
  · rw [ite_eq_left huv, mul_one]
    congr 1
    refine Finset.filter_congr fun s _ ↦ ?_
    rw [isWalkFrom_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hs, -⟩, h0, hl⟩
      exact ⟨⟨h0, hs⟩, hl⟩
    · rintro ⟨⟨h0, hs⟩, hl⟩
      exact ⟨⟨hs, by rwa [h0, hl]⟩, h0, hl⟩
  · rw [ite_eq_right huv, mul_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro s - ⟨⟨-, hs⟩, h⟩
    obtain ⟨h0, hl⟩ := Prod.mk.inj h
    exact huv (by rwa [h0, hl] at hs)

end SimpleGraph
