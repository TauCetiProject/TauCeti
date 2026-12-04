/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.RelationalConfiguration.BackAndForth
public import TauCeti.ModelTheory.RelationalConfiguration.Topology
public import TauCeti.SetTheory.Descriptive.WellFoundedTree

/-!
# The forced back-and-forth tree of two relational configurations

Fix a relational language `L`, a carrier `V` and an enumeration `enum : ℕ → V`. The **forced
back-and-forth tree** `TauCeti.RelationalConfiguration.bfTree enum c d` of two configurations `c`
and `d` is a descriptive tree on the alphabet `V × V`. A node is a finite list of pairs
`(xᵢ, yᵢ)` such that

* the schedule is respected: at an even step `i` the left entry is `enum (i / 2)`, and at an odd
  step `i` the right entry is `enum (i / 2)`; so the even steps query the elements of the left
  structure in the order of `enum` and the odd steps those of the right one;
* the tuples `(xᵢ)` and `(yᵢ)` have the same atomic type in the decoded structures
  `c.toStructure` and `d.toStructure`.

A branch answers every query of both sides, so when `enum` is surjective it is an isomorphism
between the decoded structures, and conversely every isomorphism gives a branch
(`body_bfTree_nonempty_iff`). Each node condition is an intersection of clopen conditions on the
pair of configurations, so it is closed for every relational language (`isClosed_setOf_mem_bfTree`)
and clopen when there are finitely many relation symbols (`isClopen_setOf_mem_bfTree`). When the
tree is well-founded, back-and-forth equivalence at level `γ` of the empty tuples forces its rank
above `γ` (`lt_rank_bfTree`), because the rank of a node bounds the back-and-forth level of its
tuples (`lt_rank_subAt_bfTree`).

These facts let the boundedness theorem for analytic families of well-founded trees with closed
node sets bound back-and-forth levels uniformly; this is how uniform back-and-forth separation is
proved in `TauCeti.ModelTheory.RelationalConfiguration.Separation`.

## Main definitions and results

* `TauCeti.RelationalConfiguration.bfTree`: the forced back-and-forth tree, with its membership
  lemma `mem_bfTree`, its root (`nil_mem_bfTree_iff`, `nil_mem_bfTree`) and the empty-tree criteria
  `bfTree_eq_bot_iff` and `bfTree_eq_bot_of_eval_ne`.
* `TauCeti.RelationalConfiguration.body_bfTree_nonempty_iff` and
  `TauCeti.RelationalConfiguration.isWellFounded_bfTree_iff`: the tree has a branch exactly when
  the configurations are isomorphic.
* `TauCeti.RelationalConfiguration.isClosed_setOf_mem_bfTree` and
  `TauCeti.RelationalConfiguration.isClopen_setOf_mem_bfTree`: node conditions are closed, and
  clopen for finitely many relation symbols.
* `TauCeti.RelationalConfiguration.lt_rank_bfTree`: back-and-forth equivalence of the empty tuples
  bounds the rank of a well-founded forced tree from below.

## References

* Alexander S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995, Theorem 31.1.
* David Marker, *Lectures on Infinitary Model Theory*, Cambridge University Press, 2016.
* The forced back-and-forth tree follows `InfinitaryLogic/Descriptive/BFSeparation.lean` in
  Cameron Freer's `cameronfreer/infinitary-logic` (checkpoint
  `518a366cba97b1ae8c4dc64a297a396939bc3e0b`, Apache-2.0), generalized here to arbitrary
  relational languages and carriers. The converse direction of `body_bfTree_nonempty_iff`, the
  root and empty-tree lemmas, and clopenness for finite languages are additions.
-/

public section

universe u v w

open Descriptive Descriptive.Tree FirstOrder FirstOrder.Language Set

namespace TauCeti.RelationalConfiguration

variable {L : Language.{u, v}} [L.IsRelational] {V : Type w}

/-! ### Projected tuples of a list of pairs -/

/-- Projection of a finite list of pairs along `g : V × V → V` as a tuple of length `w.length`. -/
private def tupleMap (g : V × V → V) (w : List (V × V)) (i : Fin w.length) : V :=
  g w[i]

private theorem tupleMap_eq (g : V × V → V) (w : List (V × V)) :
    tupleMap g w = fun i : Fin w.length => g w[i] :=
  (rfl)

@[simp]
private theorem tupleMap_nil (g : V × V → V) :
    tupleMap g ([] : List (V × V)) = Fin.elim0 :=
  funext fun i => Fin.elim0 i

private theorem tupleMap_append_singleton (g : V × V → V) (w : List (V × V)) (p : V × V) :
    tupleMap g (w ++ [p]) =
      Fin.snoc (tupleMap g w) (g p) ∘ Fin.cast (by simp : (w ++ [p]).length = w.length + 1) := by
  funext i
  rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa using i.isLt : i.val < w.length + 1) with hlt | heq
  · have hi : Fin.cast (by simp : (w ++ [p]).length = w.length + 1) i = Fin.castSucc ⟨i.val, hlt⟩ :=
      by ext; rfl
    rw [Function.comp_apply, hi, Fin.snoc_castSucc]
    simp [tupleMap, List.getElem_append_left hlt]
  · have hlast : Fin.cast (by simp : (w ++ [p]).length = w.length + 1) i = Fin.last w.length := by
      ext; exact heq
    rw [Function.comp_apply, hlast, Fin.snoc_last]
    simp [tupleMap, heq]

private theorem tupleMap_eq_comp_append_singleton (g : V × V → V) (w : List (V × V)) (p : V × V) :
    tupleMap g w = tupleMap g (w ++ [p]) ∘ fun i : Fin w.length => ⟨i.val, by simp⟩ := by
  funext i
  simp [tupleMap, List.getElem_append_left i.isLt]

private theorem tupleMap_ofFn_comp_cast (g : V × V → V) {N : ℕ} (f : Fin N → V × V) :
    tupleMap g (List.ofFn f) ∘ Fin.cast List.length_ofFn.symm = fun i => g (f i) := by
  funext i
  simp [tupleMap]

/-! ### The forced back-and-forth tree -/

/-- Schedule constraint along an enumeration `enum : ℕ → V`: even positions prescribe the left
entry `enum (i / 2)` and odd positions prescribe the right entry `enum (i / 2)`. -/
private def bfSchedule (enum : ℕ → V) (w : List (V × V)) : Prop :=
  ∀ i : Fin w.length, if Even i.val then (w[i]).1 = enum (i.val / 2) else (w[i]).2 = enum
      (i.val / 2)

/-- Membership condition for the forced back-and-forth tree of `(c, d)` along `enum`: the schedule
is respected and the projected tuples have the same atomic type in `c` and `d`. -/
private def bfNode (enum : ℕ → V) (c d : RelationalConfiguration L V) (w : List (V × V)) : Prop :=
  bfSchedule enum w ∧
    @SameAtomicType L w.length V V c.toStructure d.toStructure _
      (tupleMap Prod.fst w) (tupleMap Prod.snd w)

private theorem bfNode_of_append_singleton {enum : ℕ → V} {c d : RelationalConfiguration L V}
    {w : List (V × V)} {p : V × V} (h : bfNode enum c d (w ++ [p])) : bfNode enum c d w := by
  refine ⟨fun i => ?_, ?_⟩
  · have hi := h.1 ⟨i.val, by simp⟩
    simpa [List.getElem_append_left i.isLt] using hi
  · rw [tupleMap_eq_comp_append_singleton Prod.fst w p,
      tupleMap_eq_comp_append_singleton Prod.snd w p]
    exact @SameAtomicType.comp L (w ++ [p]).length V V c.toStructure d.toStructure _
      (tupleMap Prod.fst (w ++ [p])) (tupleMap Prod.snd (w ++ [p])) h.2 w.length
      fun i => ⟨i.val, by simp⟩

/-- The **forced back-and-forth tree** of the configurations `c` and `d` along `enum : ℕ → V`: the
finite lists of pairs `(xᵢ, yᵢ)` whose even steps answer the left query `xᵢ = enum (i / 2)`, whose
odd steps answer the right query `yᵢ = enum (i / 2)`, and whose tuples `(xᵢ)` and `(yᵢ)` have the
same atomic type in the decoded structures of `c` and `d`. -/
def bfTree (enum : ℕ → V) (c d : RelationalConfiguration L V) : Descriptive.tree (V × V) :=
  ⟨{w | bfNode enum c d w}, fun _ _ => bfNode_of_append_singleton⟩

variable {enum : ℕ → V} {c d : RelationalConfiguration L V}

private theorem mem_bfTree_iff_bfNode {w : List (V × V)} :
    w ∈ bfTree enum c d ↔ bfNode enum c d w :=
  Iff.rfl

/-- A list of pairs is a node of the forced back-and-forth tree when it follows the schedule of
`enum` and its two projected tuples have the same atomic type. -/
theorem mem_bfTree {w : List (V × V)} :
    w ∈ bfTree enum c d ↔
      (∀ i : Fin w.length,
        if Even i.val then (w[i]).1 = enum (i.val / 2) else (w[i]).2 = enum (i.val / 2)) ∧
      @SameAtomicType L w.length V V c.toStructure d.toStructure _
        (fun i => (w[i]).1) (fun i => (w[i]).2) := by
  rw [mem_bfTree_iff_bfNode, bfNode, bfSchedule, tupleMap_eq, tupleMap_eq]

/-- The root of the forced back-and-forth tree is present exactly when the empty tuples have the
same atomic type, that is, when the configurations agree on every nullary relation. -/
theorem nil_mem_bfTree_iff :
    [] ∈ bfTree enum c d ↔
      @SameAtomicType L 0 V V c.toStructure d.toStructure _ Fin.elim0 Fin.elim0 := by
  rw [mem_bfTree_iff_bfNode, bfNode, tupleMap_nil, tupleMap_nil]
  exact and_iff_right fun i => Fin.elim0 i

/-- In a language without nullary relation symbols, the root lies in every forced back-and-forth
tree. -/
@[simp]
theorem nil_mem_bfTree [IsEmpty (L.Relations 0)] : [] ∈ bfTree enum c d :=
  nil_mem_bfTree_iff.2 (@sameAtomicType_elim0 L V V c.toStructure d.toStructure _ _)

/-- The forced back-and-forth tree is empty exactly when the empty tuples differ in atomic type. -/
theorem bfTree_eq_bot_iff :
    bfTree enum c d = ⊥ ↔
      ¬ @SameAtomicType L 0 V V c.toStructure d.toStructure _ Fin.elim0 Fin.elim0 := by
  rw [tree_eq_bot, nil_mem_bfTree_iff]

/-- Two configurations disagreeing on a nullary relation symbol have an empty forced
back-and-forth tree. -/
theorem bfTree_eq_bot_of_eval_ne {R : L.Relations 0}
    (h : c.eval (atom R Fin.elim0) ≠ d.eval (atom R Fin.elim0)) : bfTree enum c d = ⊥ := by
  refine bfTree_eq_bot_iff.2 fun hc => h ?_
  have hR := @SameAtomicType.rel_iff L 0 V V c.toStructure d.toStructure _ _ _ hc 0 R Fin.elim0
  rw [toStructure_relMap, toStructure_relMap,
    Subsingleton.elim (Fin.elim0 ∘ Fin.elim0 : Fin 0 → V) Fin.elim0] at hR
  exact Bool.eq_iff_iff.2 hR

/-! ### Topology of the node conditions -/

/-- The pairs of configurations whose forced tree contains a fixed node are cut out by one
agreement condition for each atomic test and the schedule constraint. -/
private theorem setOf_mem_bfTree_eq (enum : ℕ → V) (w : List (V × V)) :
    {q : RelationalConfiguration L V × RelationalConfiguration L V | w ∈ bfTree enum q.1 q.2} =
      {_q | bfSchedule enum w} ∩
        ⋂ idx : AtomicIdx L w.length,
          {q | @AtomicIdx.Holds L w.length V q.1.toStructure idx (tupleMap Prod.fst w) ↔
            @AtomicIdx.Holds L w.length V q.2.toStructure idx (tupleMap Prod.snd w)} := by
  ext q
  simp [mem_bfTree_iff_bfNode, bfNode,
    @sameAtomicType_def L w.length V V q.1.toStructure q.2.toStructure]

/-- Each atomic test of a fixed node gives a clopen condition on the pair of configurations. -/
private theorem isClopen_setOf_holds_iff_holds (w : List (V × V)) (idx : AtomicIdx L w.length) :
    IsClopen {q : RelationalConfiguration L V × RelationalConfiguration L V |
      @AtomicIdx.Holds L w.length V q.1.toStructure idx (tupleMap Prod.fst w) ↔
        @AtomicIdx.Holds L w.length V q.2.toStructure idx (tupleMap Prod.snd w)} := by
  cases idx with
  | eq i j =>
    simp only [AtomicIdx.holds_eq]
    exact ⟨isClosed_const, isOpen_const⟩
  | rel R f =>
    simp only [AtomicIdx.holds_rel, toStructure_relMap, ← Bool.eq_iff_iff]
    exact (isClopen_discrete {p : Bool × Bool | p.1 = p.2}).preimage
      (((continuous_eval _).comp continuous_fst).prodMk ((continuous_eval _).comp continuous_snd))

/-- For any fixed finite list `w`, the set of pairs `(c, d)` whose forced back-and-forth tree
contains `w` is closed in the product topology, with no countability assumption on `L` or `V`. -/
theorem isClosed_setOf_mem_bfTree (enum : ℕ → V) (w : List (V × V)) :
    IsClosed {q : RelationalConfiguration L V × RelationalConfiguration L V |
      w ∈ bfTree enum q.1 q.2} := by
  rw [setOf_mem_bfTree_eq]
  exact isClosed_const.inter
    (isClosed_iInter fun idx => (isClopen_setOf_holds_iff_holds w idx).isClosed)

/-- With finitely many relation symbols, the set of pairs `(c, d)` whose forced back-and-forth tree
contains a fixed list `w` is clopen. -/
theorem isClopen_setOf_mem_bfTree [Finite (Σ k, L.Relations k)] (enum : ℕ → V)
    (w : List (V × V)) :
    IsClopen {q : RelationalConfiguration L V × RelationalConfiguration L V |
      w ∈ bfTree enum q.1 q.2} := by
  rw [setOf_mem_bfTree_eq]
  exact IsClopen.inter ⟨isClosed_const, isOpen_const⟩
    (isClopen_iInter_of_finite (isClopen_setOf_holds_iff_holds w))

/-! ### Branches and isomorphisms -/

/-- If every finite prefix of `f` belongs to `bfTree enum c d`, then for each `N` the first `N`
projected entries of `f` have the same atomic type in `c` and `d`. -/
private theorem sameAtomicType_ofFn_of_forall_mem_bfTree {f : ℕ → V × V}
    (hf : ∀ n, List.ofFn (fun i : Fin n => f i) ∈ bfTree enum c d) (N : ℕ) :
    @SameAtomicType L N V V c.toStructure d.toStructure _
      (fun i : Fin N => (f i).1) (fun i : Fin N => (f i).2) := by
  let w := List.ofFn (fun i : Fin N => f i)
  have hcomp := @SameAtomicType.comp L w.length V V c.toStructure d.toStructure _
    (tupleMap Prod.fst w) (tupleMap Prod.snd w) (mem_bfTree_iff_bfNode.mp (hf N)).2 N
    (Fin.cast List.length_ofFn.symm)
  rwa [tupleMap_ofFn_comp_cast, tupleMap_ofFn_comp_cast] at hcomp

/-- Reindexing an infinite branch of `bfTree enum c d` along any finite tuple of indices `idx`
preserves atomic type between `c` and `d`. -/
private theorem sameAtomicType_of_forall_mem_bfTree {f : ℕ → V × V}
    (hf : ∀ n, List.ofFn (fun i : Fin n => f i) ∈ bfTree enum c d) {k : ℕ} (idx : Fin k → ℕ) :
    @SameAtomicType L k V V c.toStructure d.toStructure _
      (fun m => (f (idx m)).1) (fun m => (f (idx m)).2) :=
  let N := Finset.univ.sup idx + 1
  @SameAtomicType.comp L N V V c.toStructure d.toStructure _
    (fun i : Fin N => (f i).1) (fun i : Fin N => (f i).2)
    (sameAtomicType_ofFn_of_forall_mem_bfTree hf N) k
    fun m => ⟨idx m, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ m))⟩

private theorem schedule_of_forall_mem_bfTree {f : ℕ → V × V}
    (hf : ∀ n, List.ofFn (fun i : Fin n => f i) ∈ bfTree enum c d) (i : ℕ) :
    if Even i then (f i).1 = enum (i / 2) else (f i).2 = enum (i / 2) := by
  let idx : Fin (List.ofFn fun j : Fin (i + 1) => f j).length :=
    ⟨i, by rw [List.length_ofFn]; exact Nat.lt_succ_self i⟩
  simpa only [Fin.getElem_fin, List.getElem_ofFn, idx] using
    (mem_bfTree_iff_bfNode.mp (hf (i + 1))).1 idx

private theorem exists_fst_eq_of_schedule (henum : Function.Surjective enum) {f : ℕ → V × V}
    (hsched : ∀ i, if Even i then (f i).1 = enum (i / 2) else (f i).2 = enum (i / 2)) (x : V) :
    ∃ i : ℕ, (f i).1 = x := by
  obtain ⟨m, rfl⟩ := henum x
  exact ⟨2 * m, by simpa [even_two_mul m] using hsched (2 * m)⟩

private theorem exists_snd_eq_of_schedule (henum : Function.Surjective enum) {f : ℕ → V × V}
    (hsched : ∀ i, if Even i then (f i).1 = enum (i / 2) else (f i).2 = enum (i / 2)) (y : V) :
    ∃ j : ℕ, (f j).2 = y := by
  obtain ⟨m, rfl⟩ := henum y
  have hdiv : (2 * m + 1) / 2 = m := by omega
  exact ⟨2 * m + 1, by simpa [hdiv] using hsched (2 * m + 1)⟩

/-- Along a surjective enumeration, a branch of the forced back-and-forth tree assembles into an
isomorphism of the decoded structures. -/
theorem isoSetoid_of_mem_body_bfTree (henum : Function.Surjective enum) {f : ℕ → V × V}
    (hf : f ∈ body (bfTree enum c d)) : isoSetoid L V c d := by
  replace hf (n : ℕ) : List.ofFn (fun i : Fin n => f i) ∈ bfTree enum c d := by
    rw [← initialSegment_def]
    exact mem_body.1 hf n
  -- Choose preimages on each side from the schedule.
  have hsched := schedule_of_forall_mem_bfTree hf
  choose idx₁ hidx₁ using exists_fst_eq_of_schedule henum hsched
  choose idx₂ hidx₂ using exists_snd_eq_of_schedule henum hsched
  -- Equality agreement along `f` makes the chosen correspondences mutually inverse.
  have heq (i j : ℕ) : (f i).1 = (f j).1 ↔ (f i).2 = (f j).2 := by
    simpa using @SameAtomicType.eq_iff L 2 V V c.toStructure d.toStructure _ _ _
      (sameAtomicType_of_forall_mem_bfTree hf ![i, j]) 0 1
  let toFun : V → V := fun x => (f (idx₁ x)).2
  let invFun : V → V := fun y => (f (idx₂ y)).1
  -- Assemble the `L`-isomorphism using relation agreement on finite index tuples.
  refine isoSetoid_apply.mpr ⟨@Language.Equiv.mk L V V c.toStructure d.toStructure
    { toFun := toFun
      invFun := invFun
      left_inv := fun x => ((heq _ _).mpr (hidx₂ (toFun x))).trans (hidx₁ x)
      right_inv := fun y => ((heq _ _).mp (hidx₁ (invFun y))).trans (hidx₂ y) }
    (fun {n} fn => IsEmpty.elim (inferInstance : IsEmpty (L.Functions n)) fn)
    (fun R x => by
      dsimp [toFun, Function.comp_def]
      conv_rhs => rw [funext fun m => (hidx₁ (x m)).symm]
      exact (@SameAtomicType.rel_iff L _ V V c.toStructure d.toStructure _ _ _
        (sameAtomicType_of_forall_mem_bfTree hf fun m => idx₁ (x m)) _ R id).symm)⟩

/-- An isomorphism of the decoded structures gives a branch of the forced back-and-forth tree
along any enumeration: each left query is answered by its image and each right query by its
preimage. -/
theorem body_bfTree_nonempty_of_isoSetoid (enum : ℕ → V) (h : isoSetoid L V c d) :
    (body (bfTree enum c d)).Nonempty := by
  obtain ⟨e⟩ := isoSetoid_apply.1 h
  let f : ℕ → V × V := fun i =>
    if Even i then (enum (i / 2), e (enum (i / 2)))
    else (@Language.Equiv.symm L V V c.toStructure d.toStructure e (enum (i / 2)), enum (i / 2))
  have hf (i : ℕ) : (f i).2 = e (f i).1 := by
    by_cases hi : Even i
    · simp [f, hi]
    · simp only [f, hi, ite_false]
      exact (@Language.Equiv.apply_symm_apply L V V c.toStructure d.toStructure e _).symm
  refine ⟨f, mem_body.2 fun n => mem_bfTree.2 ⟨fun i => ?_, ?_⟩⟩
  · by_cases hi : Even i.val <;> simp [f, initialSegment_def, hi]
  · -- The right tuple is the image of the left one under `e`.
    have h0 := (@BFEquiv.zero L _ V V c.toStructure d.toStructure _ _ _).1
      (@Language.Equiv.bfEquiv L _ V V c.toStructure d.toStructure e (0 : Ordinal.{0}) _
        fun i : Fin (initialSegment f n).length => ((initialSegment f n)[i]).1)
    convert h0 using 1
    funext i
    have hi : (initialSegment f n)[i] = f i := by simp [initialSegment_def]
    rw [Function.comp_apply, hi]
    exact hf i

/-- **Branches of the forced tree are isomorphisms.** Along a surjective enumeration, the forced
back-and-forth tree of two configurations has a branch exactly when they are isomorphic. -/
theorem body_bfTree_nonempty_iff (henum : Function.Surjective enum) :
    (body (bfTree enum c d)).Nonempty ↔ isoSetoid L V c d :=
  ⟨fun ⟨_, hf⟩ => isoSetoid_of_mem_body_bfTree henum hf,
    body_bfTree_nonempty_of_isoSetoid enum⟩

/-- Along a surjective enumeration, the forced back-and-forth tree of two configurations is
well-founded exactly when they are not isomorphic. -/
theorem isWellFounded_bfTree_iff (henum : Function.Surjective enum) :
    IsWellFounded (bfTree enum c d) ↔ ¬ isoSetoid L V c d := by
  rw [isWellFounded_iff_body_eq_empty, ← body_bfTree_nonempty_iff henum,
    not_nonempty_iff_eq_empty]

/-! ### Ranks and back-and-forth levels -/

/-- One step of the forced game: if the tuples of a node are back-and-forth equivalent at level
`δ + 1`, the forth or back clause, as the schedule dictates, extends the node by one pair to a node
whose tuples are equivalent at level `δ`. -/
private theorem exists_append_mem_bfTree {w : List (V × V)} (hw : w ∈ bfTree enum c d)
    {δ : Ordinal.{w}}
    (hbf : @BFEquiv L _ V V c.toStructure d.toStructure (δ + 1) w.length
      (tupleMap Prod.fst w) (tupleMap Prod.snd w)) :
    ∃ p : V × V, w ++ [p] ∈ bfTree enum c d ∧
      @BFEquiv L _ V V c.toStructure d.toStructure δ (w ++ [p]).length
        (tupleMap Prod.fst (w ++ [p])) (tupleMap Prod.snd (w ++ [p])) := by
  obtain ⟨_, hforth, hback⟩ :=
    (@BFEquiv.add_one L _ V V c.toStructure d.toStructure w.length δ
      (tupleMap Prod.fst w) (tupleMap Prod.snd w)).mp hbf
  have hex : ∃ p : V × V,
      (if Even w.length then p.1 = enum (w.length / 2) else p.2 = enum (w.length / 2)) ∧
      @BFEquiv L _ V V c.toStructure d.toStructure δ (w.length + 1)
        (Fin.snoc (tupleMap Prod.fst w) p.1) (Fin.snoc (tupleMap Prod.snd w) p.2) := by
    by_cases heven : Even w.length
    · obtain ⟨y, hy⟩ := hforth (enum (w.length / 2))
      exact ⟨(enum (w.length / 2), y), by simp [heven], hy⟩
    · obtain ⟨x, hx⟩ := hback (enum (w.length / 2))
      exact ⟨(x, enum (w.length / 2)), by simp [heven], hx⟩
  obtain ⟨p, hpsched, hpbf⟩ := hex
  have hpbf' : @BFEquiv L _ V V c.toStructure d.toStructure δ (w ++ [p]).length
      (tupleMap Prod.fst (w ++ [p])) (tupleMap Prod.snd (w ++ [p])) := by
    rw [tupleMap_append_singleton, tupleMap_append_singleton]
    exact @BFEquiv.comp L _ V V c.toStructure d.toStructure (w.length + 1)
      (Fin.snoc (tupleMap Prod.fst w) p.1) (Fin.snoc (tupleMap Prod.snd w) p.2) δ hpbf
      (w ++ [p]).length (Fin.cast (by simp))
  refine ⟨p, mem_bfTree_iff_bfNode.2 ⟨fun i => ?_, ?_⟩, hpbf'⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa using i.isLt : i.val < w.length + 1) with hlt | heq
    · simpa [List.getElem_append_left hlt] using (mem_bfTree_iff_bfNode.1 hw).1 ⟨i.val, hlt⟩
    · simpa [heq] using hpsched
  · exact @BFEquiv.sameAtomicType L _ V V c.toStructure d.toStructure (w ++ [p]).length
      (tupleMap Prod.fst (w ++ [p])) (tupleMap Prod.snd (w ++ [p])) δ hpbf'

/-- In a well-founded forced back-and-forth tree, the rank of the subtree at a node is strictly
above every back-and-forth level at which the two projected tuples of the node are equivalent. -/
theorem lt_rank_subAt_bfTree (hwf : IsWellFounded (bfTree enum c d)) {γ : Ordinal.{w}} :
    ∀ {w : List (V × V)}, w ∈ bfTree enum c d →
      @BFEquiv L _ V V c.toStructure d.toStructure γ w.length
        (fun i => (w[i]).1) (fun i => (w[i]).2) →
      γ < Tree.rank (Tree.subAt (bfTree enum c d) w) := by
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    intro w hw hbf
    rw [← tupleMap_eq, ← tupleMap_eq] at hbf
    -- If the rank `δ + 1` of the subtree at `w` were at most `γ`, the equivalence would step down
    -- to level `δ + 1` and extend `w` to a child whose subtree has rank at most `δ < γ`, against
    -- the induction hypothesis at `δ`.
    by_contra hrank
    rw [not_lt, hwf.rank_subAt_eq_succ_iSup hw, Order.succ_eq_add_one] at hrank
    set δ : Ordinal.{w} := ⨆ p : V × V, Tree.rank (Tree.subAt (bfTree enum c d) (w ++ [p]))
    have hδlt : δ < γ := (Order.lt_add_one_iff.mpr le_rfl).trans_le hrank
    obtain ⟨p, hmem, hpbf⟩ := exists_append_mem_bfTree hw
      (@BFEquiv.mono L _ V V c.toStructure d.toStructure w.length
        (tupleMap Prod.fst w) (tupleMap Prod.snd w) (δ + 1) γ hbf hrank)
    have hple : Tree.rank (Tree.subAt (bfTree enum c d) (w ++ [p])) ≤ δ :=
      Ordinal.le_iSup (fun q : V × V => Tree.rank (Tree.subAt (bfTree enum c d) (w ++ [q]))) p
    rw [tupleMap_eq, tupleMap_eq] at hpbf
    exact (ih δ hδlt hmem hpbf).not_ge hple

/-- **Back-and-forth levels lie below the rank of the forced tree.** If the forced back-and-forth
tree of `c` and `d` is well-founded and `c` and `d` are back-and-forth equivalent at level `γ`,
then `γ` is strictly below the rank of the tree. -/
theorem lt_rank_bfTree (hwf : IsWellFounded (bfTree enum c d)) {γ : Ordinal.{w}}
    (h : bfEquivSetoid L V γ c d) : γ < Tree.rank (bfTree enum c d) := by
  have h0 := bfEquivSetoid_apply.1 h
  have hnil : [] ∈ bfTree enum c d := nil_mem_bfTree_iff.2
    (@BFEquiv.sameAtomicType L _ V V c.toStructure d.toStructure 0 Fin.elim0 Fin.elim0 γ h0)
  have hγ := lt_rank_subAt_bfTree hwf hnil (γ := γ) (w := []) (by
    convert h0 using 1 <;> exact funext fun i => Fin.elim0 i)
  rwa [Tree.subAt_nil] at hγ

end TauCeti.RelationalConfiguration
