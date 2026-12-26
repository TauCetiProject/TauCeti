/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.Preorder.Chain

/-!
# Closures of relations: totality, local agreement and monotone functions

Read `r : α → α → Prop` as the edge relation of a directed graph. Saying that
`Relation.ReflTransGen r` relates every pair of points is the "any two points are joined by a
chain" form of connectedness; saying that every nonempty proper subset of `α` has an edge leaving
it is the "no disconnecting cut" form. `Relation.forall_reflTransGen_iff` is the translation
between the two, for an arbitrary relation on an arbitrary type; it is the all-points form of
`Relation.forall_reflTransGen_left_iff`, which says the same about the chains starting at one
point.

The class of a point under the equivalence relation `Relation.EqvGen r` only depends on the edges
of `r` at the points of that class: two relations with the same edges, in either direction, at
every point of the class generate the same class (`Relation.eqvGen_iff_of_forall_symmGen_iff`).

A function that strictly decreases along every edge of `r` between distinct points strictly
decreases along every chain of edges between distinct points
(`Relation.ReflTransGen.lt_of_forall_ne`), and a chain of edges leaving its starting point begins
with an edge to a different point (`Relation.ReflTransGen.exists_ne_head`). A chain of edges is a
sequence `x : ℕ → α` with an edge from each `x i` to `x (i + 1)` up to its length
(`Relation.ReflTransGen.exists_seq`).

Adjoining one edge from `a` to `b` to `r` creates new chains of edges only through that edge
(`Relation.transGen_or_eq_and_eq_iff`), and a chain of edges taken from the union of a chain of
relations lies in one of them (`Relation.TransGen.exists_mem_of_isChain`). Together these let Zorn's
lemma produce maximal subrelations without cycles, in which every omitted edge closes a cycle.

Read `R k x` as saying that the block `k` is incident to the point `x`, and join two points when
a block is incident to both. Two points joined by a chain of such steps are joined by a reduced
one, whose points and blocks are pairwise distinct
(`Relation.reflTransGen_iff_exists_injective_chain`); a shortest chain is reduced, since a
repeated point or block gives a shortcut. With the simple images of a configuration of
pseudoholomorphic spheres as blocks and its marked values as points, this is the reduction of an
image-incidence graph to a chain of distinct simple images used in excluding sphere bubbles by a
dimension count.

Successively applying partial maps `g i : α → Option α` along a word reaches exactly the points
joined by a chain of single defined steps (`List.exists_foldlM_eq_some_iff_reflTransGen`).

The `n`-fold relational power `Relation.relPow r n` relates the points joined by a chain of exactly
`n` edges. `Relation.relPow_succ_iff` and `Relation.relPow_succ_iff'` split off the first and the
last edge, and `Relation.relPow_add` splits a chain at any point. Finally, the equivalence
relations are exactly the reflexive euclidean relations
(`Relation.equivalence_iff_refl_and_euclidean`), and an element accessible for `r` is not related
to itself (`Acc.not_rel_self`).

## Main results

* `Relation.forall_reflTransGen_left_iff`: every point is reachable from `i` exactly when every
  proper subset containing `i` has an outgoing edge.
* `Relation.forall_reflTransGen_iff`: totality of `Relation.ReflTransGen r` is exactly the absence
  of a nonempty proper subset with no outgoing edge.
* `Relation.eqvGen_iff_of_forall_symmGen_iff`: relations agreeing at every point of an
  equivalence class of one of them generate the same class.
* `Relation.eqvGen_iff_reflTransGen_or`: in a relation with unique predecessors and successors,
  equivalence classes are totally comparable by directed reachability.
* `Relation.ReflTransGen.lt_of_forall_ne`: a function strictly decreasing along the edges of `r`
  between distinct points strictly decreases along chains of edges between distinct points.
* `Relation.ReflTransGen.exists_ne_head`: a chain of edges from `a` to some `b ≠ a` begins with an
  edge from `a` to some `c ≠ a`.
* `Relation.ReflTransGen.exists_seq`: a chain of edges is a sequence indexed by `ℕ` with an edge
  between consecutive points up to its length.
* `Relation.transGen_or_eq_and_eq_iff`: the chains of edges after adjoining one edge to `r`.
* `Relation.TransGen.exists_mem_of_isChain`: a chain of edges along a chain of relations lies in a
  single member.
* `Relation.reflTransGen_iff_exists_injective_chain`: points joined by a chain through common
  blocks are joined by one with pairwise distinct points and pairwise distinct blocks.
* `List.exists_foldlM_eq_some_iff_reflTransGen`: a defined word of partial maps is a chain of
  single defined steps.
* `Relation.relPow_add`: a chain of `m + n` edges is a chain of `m` edges followed by one of `n`.
* `Relation.equivalence_iff_refl_and_euclidean`: the equivalence relations are the reflexive
  euclidean relations.
-/

public section

namespace Relation

/-- **Reachability from a point is the absence of a cut around it.** Every point is reached from
`i` by an `r`-chain exactly when every proper subset `s` containing `i` carries an edge from a
point of `s` to a point outside `s`. -/
theorem forall_reflTransGen_left_iff {α : Type*} (r : α → α → Prop) (i : α) :
    (∀ j, ReflTransGen r i j) ↔
      ∀ s : Set α, i ∈ s → s ≠ Set.univ → ∃ a ∈ s, ∃ b ∉ s, r a b := by
  refine ⟨fun h s hi hs ↦ ?_, fun h j ↦ ?_⟩
  · obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem s).1 hs
    by_contra hcut
    -- With no edge leaving `s`, every point reachable from `i ∈ s` stays in `s`.
    have hmem : ∀ c, ReflTransGen r i c → c ∈ s := fun c hc ↦ by
      induction hc with
      | refl => exact hi
      | tail _ hcd ih => by_contra hd; exact hcut ⟨_, ih, _, hd, hcd⟩
    exact hb (hmem b (h b))
  · by_contra hij
    obtain ⟨a, ha, b, hb, hab⟩ := h {k | ReflTransGen r i k} .refl
      ((Set.ne_univ_iff_exists_notMem _).2 ⟨j, hij⟩)
    exact hb (ha.tail hab)

/-- **Totality of a reflexive transitive closure is the absence of a disconnecting cut.** Every
pair of points is joined by an `r`-chain exactly when every nonempty proper subset `s` carries an
edge from a point of `s` to a point outside `s`. This is `Relation.forall_reflTransGen_left_iff`
at every starting point. -/
theorem forall_reflTransGen_iff {α : Type*} (r : α → α → Prop) :
    (∀ i j, ReflTransGen r i j) ↔
      ∀ s : Set α, s.Nonempty → s ≠ Set.univ → ∃ i ∈ s, ∃ j ∉ s, r i j :=
  ⟨fun h s ⟨i, hi⟩ ↦ (forall_reflTransGen_left_iff r i).1 (h i) s hi,
    fun h i ↦ (forall_reflTransGen_left_iff r i).2 fun s hi ↦ h s ⟨i, hi⟩⟩

/-- **Equivalence classes only depend on the edges at their points.** If `r` and `r'` have the same
edges, in either direction, at every point of the `Relation.EqvGen r`-class of `x`, then the two
relations generate the same class of `x`. -/
theorem eqvGen_iff_of_forall_symmGen_iff {α : Type*} {r r' : α → α → Prop} {x : α}
    (h : ∀ y, EqvGen r x y → ∀ z, SymmGen r y z ↔ SymmGen r' y z) {y : α} :
    EqvGen r x y ↔ EqvGen r' x y := by
  simp only [← reflTransGen_symmGen] at h ⊢
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · induction hy with
    | refl => exact .refl
    | tail hab hbc ih => exact ih.tail ((h _ hab _).1 hbc)
  · induction hy with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail ((h _ ih _).2 hbc)

/-- For a relation with at most one predecessor and one successor at each point, two points
in the same equivalence class are connected by a directed chain in one direction. -/
theorem eqvGen_iff_reflTransGen_or {α : Type*} {r : α → α → Prop} (hr : Relator.BiUnique r)
    {a b : α} : EqvGen r a b ↔ ReflTransGen r a b ∨ ReflTransGen r b a := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => exact Or.inl (.single h)
    | refl => exact Or.inl .refl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with hab | hab <;> rcases ih₂ with hbc | hbc
      · exact Or.inl (hab.trans hbc)
      · have h := ReflTransGen.total_of_right_unique hr.1.flip
          (reflTransGen_swap.mpr hab) (reflTransGen_swap.mpr hbc)
        exact h.elim (fun hca ↦ Or.inr (reflTransGen_swap.mp hca))
          (fun hac ↦ Or.inl (reflTransGen_swap.mp hac))
      · exact ReflTransGen.total_of_right_unique hr.2 hab hbc
      · exact Or.inr (hbc.trans hab)
  · rintro (h | h)
    · exact reflTransGen_le_eqvGen r a b h
    · exact (reflTransGen_le_eqvGen r b a h).symm _ _

/-- **Strict decrease along chains.** A function that strictly decreases along every edge of `r`
between distinct points strictly decreases along every `r`-chain between distinct points. -/
theorem ReflTransGen.lt_of_forall_ne {α β : Type*} [Preorder β] {r : α → α → Prop}
    {g : α → β} (hr : ∀ b c, r b c → b ≠ c → g c < g b) {p q : α}
    (hpq : ReflTransGen r p q) (hqp : q ≠ p) :
    g q < g p := by
  suffices q = p ∨ g q < g p from this.resolve_left hqp
  clear hqp
  induction hpq with
  | refl => exact Or.inl rfl
  | @tail b c _ hbc ih =>
    rcases eq_or_ne b c with rfl | hbc'
    · exact ih
    rcases ih with rfl | ih
    · exact Or.inr (hr _ _ hbc hbc')
    · exact Or.inr ((hr _ _ hbc hbc').trans ih)

/-- **The first step off the starting point.** A chain of edges from `a` to a different point `b`
begins with an edge from `a` to a point `c ≠ a`, followed by a chain of edges from `c` to `b`: the
loops at `a` at its start can be dropped. -/
theorem ReflTransGen.exists_ne_head {α : Type*} {r : α → α → Prop} {a b : α}
    (hab : ReflTransGen r a b) (hne : a ≠ b) : ∃ c, c ≠ a ∧ r a c ∧ ReflTransGen r c b := by
  induction hab using ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hne
  | @head a c hac hcb ih =>
    by_cases hca : c = a
    · subst hca
      exact ih hne
    · exact ⟨c, hca, hac, hcb⟩

/-- **Chains through one new edge.** After adjoining an edge from `a` to `b` to a relation `r`, two
points are joined by a chain of edges exactly when an `r`-chain joins them, or `r`-chains run from
the first point to `a` and from `b` to the second, so that a chain through the new edge joins
them. -/
theorem transGen_or_eq_and_eq_iff {α : Type*} {r : α → α → Prop} {a b x y : α} :
    TransGen (fun u v ↦ r u v ∨ u = a ∧ v = b) x y ↔
      TransGen r x y ∨ ReflTransGen r x a ∧ ReflTransGen r b y := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | single h =>
      rcases h with h | ⟨rfl, rfl⟩
      exacts [.inl (.single h), .inr ⟨.refl, .refl⟩]
    | tail _ h ih =>
      rcases h with h | ⟨rfl, rfl⟩ <;> rcases ih with ih | ⟨hxa, hby⟩
      exacts [.inl (ih.tail h), .inr ⟨hxa, hby.tail h⟩, .inr ⟨ih.to_reflTransGen, .refl⟩,
        .inr ⟨hxa, .refl⟩]
  · have hle : r ≤ fun u v ↦ r u v ∨ u = a ∧ v = b := fun _ _ ↦ .inl
    rintro (h | ⟨hxa, hby⟩)
    · exact TransGen.mono hle _ _ h
    · exact TransGen.trans_right (ReflTransGen.mono hle _ _ hxa)
        ((TransGen.single (.inr ⟨rfl, rfl⟩)).trans_left (ReflTransGen.mono hle _ _ hby))

/-- **Chains along a chain of relations.** If `c` is a chain of relations, ordered by inclusion, a
chain of edges each of which lies in some member of `c` lies entirely in a single member. -/
theorem TransGen.exists_mem_of_isChain {α : Type*} {c : Set (α → α → Prop)}
    (hc : IsChain (· ≤ ·) c) {x y : α} (h : TransGen (fun u v ↦ ∃ r ∈ c, r u v) x y) :
    ∃ r ∈ c, TransGen r x y := by
  induction h with
  | single h =>
    obtain ⟨r, hr, h⟩ := h
    exact ⟨r, hr, .single h⟩
  | tail _ h ih =>
    obtain ⟨r, hr, ih⟩ := ih
    obtain ⟨s, hs, h⟩ := h
    rcases hc.total hr hs with hrs | hsr
    · exact ⟨s, hs, (TransGen.mono hrs _ _ ih).tail h⟩
    · exact ⟨r, hr, ih.tail (hsr _ _ h)⟩

/-! ### Reduced chains through common blocks -/

section IncidenceChain

variable {α : Type*} {r : α → α → Prop} {a b : α}

/-- A chain of `n` edges of `r` from `a` to `b`, with its points indexed by `ℕ`. -/
private def IsChainOfLength (r : α → α → Prop) (a b : α) (n : ℕ) (x : ℕ → α) : Prop :=
  x 0 = a ∧ x n = b ∧ ∀ i < n, r (x i) (x (i + 1))

/-- **Chains as sequences.** A chain of edges of `r` from `a` to `b` is given by a sequence
`x : ℕ → α` and a length `n` with `x 0 = a`, `x n = b` and an edge from `x i` to `x (i + 1)` for
every `i < n`. -/
theorem ReflTransGen.exists_seq (h : ReflTransGen r a b) :
    ∃ (n : ℕ) (x : ℕ → α), x 0 = a ∧ x n = b ∧ ∀ i < n, r (x i) (x (i + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ ↦ a, rfl, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | @tail c d _ hcd ih =>
    obtain ⟨n, x, hx0, hxn, hx⟩ := ih
    refine ⟨n + 1, fun i ↦ if i ≤ n then x i else d, by simpa using hx0, by simp, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · simpa [hi.le, Nat.succ_le_of_lt hi] using hx i hi
    · simpa [hxn, Nat.not_succ_le_self] using hcd

/-- Cutting out the points strictly between two equal points of a chain shortens it. -/
private theorem isChainOfLength_cut_of_eq {n : ℕ} {x : ℕ → α} (h : IsChainOfLength r a b n x)
    {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) (hx : x i = x j) :
    ∃ y, IsChainOfLength r a b (n - (j - i)) y := by
  obtain ⟨hx0, hxn, hstep⟩ := h
  refine ⟨fun m ↦ if m ≤ i then x m else x (m + (j - i)), by simpa using hx0, ?_,
    fun m hm ↦ ?_⟩
  · by_cases hn : n - (j - i) ≤ i
    · have : n = j := by omega
      simp only [hn, ↓reduceIte]
      rw [show n - (j - i) = i by omega, hx, ← this, hxn]
    · simp only [hn, ↓reduceIte]
      rw [show n - (j - i) + (j - i) = n by omega, hxn]
  · rcases lt_trichotomy m i with hmi | rfl | hmi
    · simpa [hmi.le, Nat.succ_le_of_lt hmi] using hstep m (by omega)
    · simpa [hx, Nat.not_succ_le_self, show m + 1 + (j - m) = j + 1 by omega] using
        hstep j (by omega)
    · simpa [show ¬m ≤ i by omega, show ¬m + 1 ≤ i by omega,
        show m + 1 + (j - i) = m + (j - i) + 1 by omega] using hstep (m + (j - i)) (by omega)

/-- Replacing the edges between two points of a chain joined by an edge of `r` by that edge
shortens it. -/
private theorem isChainOfLength_cut_of_rel {n : ℕ} {x : ℕ → α} (h : IsChainOfLength r a b n x)
    {i j : ℕ} (hij : i < j) (hjn : j ≤ n) (hx : r (x i) (x j)) :
    ∃ y, IsChainOfLength r a b (n - (j - i) + 1) y := by
  obtain ⟨hx0, hxn, hstep⟩ := h
  refine ⟨fun m ↦ if m ≤ i then x m else x (m + (j - i) - 1), by simpa using hx0, ?_,
    fun m hm ↦ ?_⟩
  · simp only [show ¬n - (j - i) + 1 ≤ i by omega, ↓reduceIte]
    rw [show n - (j - i) + 1 + (j - i) - 1 = n by omega, hxn]
  · rcases lt_trichotomy m i with hmi | rfl | hmi
    · simpa [hmi.le, Nat.succ_le_of_lt hmi] using hstep m (by omega)
    · simpa [Nat.not_succ_le_self, show m + 1 + (j - m) - 1 = j by omega] using hx
    · simpa [show ¬m ≤ i by omega, show ¬m + 1 ≤ i by omega,
        show m + 1 + (j - i) - 1 = m + (j - i) - 1 + 1 by omega] using
        hstep (m + (j - i) - 1) (by omega)

/-- **Reduced chains through common blocks.** Read `R k x` as saying that the block `k` is incident
to the point `x`, and join two points by an edge when some block is incident to both. Then `a`
and `b` are joined by a chain of such edges exactly when they are joined by a chain
`a = x₀, x₁, …, xₙ = b` of pairwise distinct points through pairwise distinct blocks
`k₁, …, kₙ`, the block `kᵢ` being incident to `xᵢ₋₁` and `xᵢ`. In particular each block of the
chain is incident to two distinct points of it. A shortest chain has this form: a repeated point
or a repeated block would give a shortcut. -/
theorem reflTransGen_iff_exists_injective_chain {κ : Type*} (R : κ → α → Prop) :
    ReflTransGen (fun x y ↦ ∃ k, R k x ∧ R k y) a b ↔
      ∃ (n : ℕ) (x : Fin (n + 1) → α) (k : Fin n → κ), Function.Injective x ∧
        Function.Injective k ∧ x 0 = a ∧ x (Fin.last n) = b ∧
          ∀ i : Fin n, R (k i) (x i.castSucc) ∧ R (k i) (x i.succ) := by
  classical
  constructor
  · intro h
    have hex : ∃ n x, IsChainOfLength (fun x y ↦ ∃ k, R k x ∧ R k y) a b n x := h.exists_seq
    obtain ⟨x, hx⟩ := Nat.find_spec hex
    have hmin (m : ℕ) (hm : m < Nat.find hex) : ¬∃ y, IsChainOfLength _ a b m y :=
      Nat.find_min hex hm
    generalize Nat.find hex = n at hx hmin
    obtain ⟨hx0, hxn, hstep⟩ := id hx
    choose k hk using hstep
    -- A repeated point gives a shorter chain.
    have hxinj (i j : ℕ) (hij : i < j) (hjn : j ≤ n) : x i ≠ x j := fun heq ↦
      hmin _ (by omega) (isChainOfLength_cut_of_eq hx hij.le hjn heq)
    -- A repeated block is incident to two points further apart, which gives a shorter chain.
    have hkinj (i j : ℕ) (hij : i < j) (hjn : j < n) : k i (hij.trans hjn) ≠ k j hjn := by
      intro heq
      refine hmin (n - (j + 1 - i) + 1) (by omega) (isChainOfLength_cut_of_rel hx (by omega) hjn ?_)
      exact ⟨k i (hij.trans hjn), (hk i _).1, heq ▸ (hk j hjn).2⟩
    refine ⟨n, fun i ↦ x i, fun i ↦ k i i.isLt, fun i j hij ↦ ?_, fun i j hij ↦ ?_, hx0, hxn,
      fun i ↦ hk i i.isLt⟩
    · by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      exacts [hxinj i j h (by omega) hij, hxinj j i h (by omega) hij.symm]
    · by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      exacts [hkinj i j h j.isLt hij, hkinj j i h i.isLt hij.symm]
  · rintro ⟨n, x, k, -, -, rfl, rfl, hk⟩
    have hreach (m : ℕ) (hm : m ≤ n) :
        ReflTransGen (fun x y ↦ ∃ k, R k x ∧ R k y) (x 0) (x ⟨m, by omega⟩) := by
      induction m with
      | zero => exact .refl
      | succ m ih => exact (ih (by omega)).tail ⟨k ⟨m, by omega⟩, hk ⟨m, by omega⟩⟩
    exact hreach n le_rfl

end IncidenceChain

section Pow

variable {α : Type*}

/-- The `n`-fold relational power of `r`: `relPow r 0` is equality and `relPow r (n + 1) a c`
holds when `r a b` and `relPow r n b c` for some `b`. So `relPow r n a b` says that `b` is
reached from `a` in exactly `n` steps of `r`. -/
def relPow (r : α → α → Prop) : ℕ → α → α → Prop
  | 0 => Eq
  | n + 1 => Comp r (relPow r n)

variable {r : α → α → Prop} {n : ℕ} {a c : α}

/-- Zero steps relate a point only to itself. -/
@[simp] theorem relPow_zero (r : α → α → Prop) : relPow r 0 = Eq := (rfl)

/-- A chain of `n + 1` steps splits off its first step: it is `r` composed with `relPow r n`. -/
theorem relPow_succ (r : α → α → Prop) (n : ℕ) : relPow r (n + 1) = Comp r (relPow r n) := (rfl)

/-- A chain of `n + 1` steps is a first step to an intermediate point `b`, followed by a chain of
`n` steps from `b`. -/
theorem relPow_succ_iff : relPow r (n + 1) a c ↔ ∃ b, r a b ∧ relPow r n b c := Iff.rfl

/-- One step of the power is one step of the relation. -/
@[simp] theorem relPow_one (r : α → α → Prop) : relPow r 1 = r := by
  rw [relPow_succ, relPow_zero]
  exact comp_eq

/-- A chain of `m + n` steps splits into a chain of `m` steps followed by one of `n` steps. -/
theorem relPow_add (r : α → α → Prop) (m n : ℕ) :
    relPow r (m + n) = Comp (relPow r m) (relPow r n) := by
  induction m with
  | zero => simp [eq_comp]
  | succ m ih => simp [Nat.succ_add, relPow_succ, ih, comp_assoc]

/-- A chain of `n + 1` steps splits off its last step: it is `relPow r n` composed with `r`. -/
theorem relPow_succ' (r : α → α → Prop) (n : ℕ) : relPow r (n + 1) = Comp (relPow r n) r := by
  rw [relPow_add, relPow_one]

/-- A chain of `n + 1` steps is a chain of `n` steps to an intermediate point `b`, followed by a
last step from `b`. -/
theorem relPow_succ_iff' : relPow r (n + 1) a c ↔ ∃ b, relPow r n a b ∧ r b c := by
  rw [relPow_succ', Comp]

/-- The equivalence relations are exactly the reflexive euclidean relations. -/
theorem equivalence_iff_refl_and_euclidean :
    Equivalence r ↔ (∀ a, r a a) ∧ ∀ a b c, r a b → r a c → r b c := by
  refine ⟨fun hr => ⟨hr.refl, fun a b c hab hac => hr.trans (hr.symm hab) hac⟩,
    fun ⟨hrefl, heucl⟩ => ?_⟩
  have hsymm {a b : α} (hab : r a b) : r b a := heucl a b a hab (hrefl a)
  exact ⟨hrefl, hsymm, fun hab hbc => heucl _ _ _ (hsymm hab) hbc⟩

end Pow

/-- Inclusion of predecessor-closed sets in reverse order implies inclusion of the
reflexive transitive closures after projecting both relations along any map. -/
theorem reflTransGen_map_le_of_lower {I Λ : Type*} (ρ : I → Λ) {r q : I → I → Prop}
    (h : ∀ s : Set I, (∀ i ∉ s, ∀ j ∈ s, ¬q i j) → ∀ i ∉ s, ∀ j ∈ s, ¬r i j) :
    ReflTransGen (Relation.Map r ρ ρ) ≤ ReflTransGen (Relation.Map q ρ ρ) := by
  refine reflTransGen_le_of_le ?_
  rintro _ _ ⟨i, j, hij, rfl, rfl⟩
  let s := {k | ReflTransGen (Relation.Map q ρ ρ) (ρ k) (ρ j)}
  have hs : ∀ a ∉ s, ∀ b ∈ s, ¬q a b := by
    intro a ha b hb hab
    exact ha (ReflTransGen.head ⟨a, b, hab, rfl, rfl⟩ hb)
  by_contra hn
  exact h s hs i hn j ReflTransGen.refl hij

end Relation

/-- An element accessible for `r` is not related to itself. -/
theorem Acc.not_rel_self {α : Type*} {r : α → α → Prop} {a : α} (h : Acc r a) : ¬ r a a := by
  induction h with
  | intro a _ ih => exact fun hr ↦ ih a hr hr

/-- **Words of partial maps are chains of single steps.** Folding a word of partial maps
`g i : α → Option α` from `a` reaches `b` for some word exactly when `b` is joined to `a` by a
chain of single defined steps. -/
theorem List.exists_foldlM_eq_some_iff_reflTransGen {ι α : Type*} {g : ι → α → Option α}
    {a b : α} :
    (∃ w : List ι, w.foldlM (fun p i ↦ g i p) a = some b) ↔
      Relation.ReflTransGen (fun p q ↦ ∃ i, g i p = some q) a b := by
  constructor
  · rintro ⟨w, hw⟩
    induction w generalizing a with
    | nil => exact Option.some.inj hw ▸ .refl
    | cons i w ih =>
      obtain ⟨c, hc, hb⟩ := Option.bind_eq_some_iff.mp hw
      exact .head ⟨i, hc⟩ (ih hb)
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | tail _ hstep ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨i, hi⟩ := hstep
      exact ⟨w ++ [i], by simp [List.foldlM_append, hw, hi]⟩
