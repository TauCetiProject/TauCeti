/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Good, excellent and uniform sets of vertices

These are the notions of Malliaris and Shelah's stable regularity lemma. For a finite set `P` of
vertices, a vertex `b` and `v : Bool`, `disagree G P b v` is the set of `a ∈ P` whose adjacency to
`b` differs from `v`. A **vote** of `b` on `P` at tolerance `η` is a `v` with fewer than `η · #P`
disagreements.

* `P` is `η`-**good** when every vertex of the graph has a vote on `P` at tolerance `η`.
* `A` and `B` form an `ε`-**uniform pair** when, for some `σ`, fewer than `ε · #A` vertices of `A`
  fail to have the vote `σ` on `B` at tolerance `ε`.
* `A` is `ε`-**excellent** when it is `ε`-good and forms an `ε`-uniform pair with every `ε`-good
  set.

A singleton is excellent at every positive tolerance. On a nonempty vertex type a good set is
nonempty, so its tolerance is positive. The **bridge** from goodness to excellence: on a nonempty
vertex type, for `η ≤ δ (1 - 2 δ)`, every `η`-good set is `δ`-excellent. The tolerance `η` is
then positive, which forces `0 < δ < 1/2`.

Given a `δ`-good test set `B`, let `B₀` be the larger class of `B` by vote on `A`, with common
vote `σ`. A vertex of `A` failing the vote `σ` on `B` has the vote `!σ` on `B`, so it disagrees
with `σ` on more than a `1 - 2 δ` fraction of `B₀`, while each vertex of `B₀` has fewer than
`η · #A` disagreements on `A`. Double counting the disagreeing pairs in `A × B₀` bounds the failing
vertices by `η · #A / (1 - 2 δ) ≤ δ · #A`.

On an empty vertex type the empty set is good at every tolerance, and it forms no uniform pair with
itself, so the bridge needs a vertex.

## Main definitions

* `SimpleGraph.disagree G P b v`: the vertices of `P` whose adjacency to `b` differs from `v`.
* `SimpleGraph.IsGood G η P`: every vertex has a vote on `P` at tolerance `η`.
* `SimpleGraph.IsUniformPair G ε A B`: for some `σ`, fewer than `ε · #A` vertices of `A` fail to
  have the vote `σ` on `B`.
* `SimpleGraph.IsExcellent G ε A`: `A` is `ε`-good and forms an `ε`-uniform pair with every
  `ε`-good set.

## Main results

* `SimpleGraph.card_disagree_add_card_disagree_not` and `SimpleGraph.eq_of_card_disagree_lt`:
  each vertex of `P` disagrees with exactly one vote, so votes at tolerance at most `1/2` are
  unique.
* `SimpleGraph.IsExcellent.isGood` and `SimpleGraph.IsExcellent.isUniformPair`: an excellent set is
  good, and forms a uniform pair with every good set.
* `SimpleGraph.isExcellent_singleton`: a singleton is excellent at every positive tolerance.
* `SimpleGraph.IsGood.pos`: on a nonempty vertex type the tolerance of a good set is positive.
* `SimpleGraph.card_disagree_union_lt` and `SimpleGraph.IsGood.union`: adding a set `L` to `P`
  costs a vote on `P` at most `#L` disagreements, so if `P` is `η`-good then `P ∪ L` is
  `(η + #L / #P)`-good.
* `SimpleGraph.IsUniformPair.pos` and `SimpleGraph.IsUniformPair.nonempty`: the tolerance of a
  uniform pair is positive and its first set is nonempty.
* `SimpleGraph.exists_le_card_of_not_isGood`: a set that is not `η`-good has a vertex whose
  neighbours and non-neighbours in it both number at least `η · #X`.
* `SimpleGraph.IsGood.isExcellent`: on a nonempty vertex type, for `η ≤ δ (1 - 2 δ)`, every
  `η`-good set is `δ`-excellent.

## References

* M. Malliaris and S. Shelah, *Regularity lemmas for stable graphs*, Trans. Amer. Math. Soc. 366
  (2014), no. 3, 1551–1585, Definition 5.2, Remark 5.3 and Claim 5.6.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The vertices of `P` whose adjacency to `b` differs from the vote `v`. -/
def disagree (P : Finset V) (b : V) (v : Bool) : Finset V :=
  P.filter fun a => decide (G.Adj a b) ≠ v

/-- `P` is `η`-**good** (Malliaris–Shelah, Definition 5.2(1)): every vertex `b` has a vote on `P`
at tolerance `η`, a `v` with fewer than `η · #P` disagreements. -/
def IsGood (η : ℝ) (P : Finset V) : Prop :=
  ∀ b : V, ∃ v : Bool, (#(G.disagree P b v) : ℝ) < η * #P

/-- `A` and `B` form an `ε`-**uniform pair** (Malliaris–Shelah, Claim 5.6 with equal tolerances):
for some `σ`, fewer than `ε · #A` vertices of `A` fail to have the vote `σ` on `B` at tolerance
`ε`. -/
def IsUniformPair (ε : ℝ) (A B : Finset V) : Prop :=
  ∃ σ : Bool, (#(A.filter fun a => ¬ ((#(G.disagree B a σ) : ℝ) < ε * #B)) : ℝ) < ε * #A

/-- `A` is `ε`-**excellent** (Malliaris–Shelah, Definition 5.2(2) with equal tolerances): it is
`ε`-good and forms an `ε`-uniform pair with every `ε`-good set. -/
def IsExcellent (ε : ℝ) (A : Finset V) : Prop :=
  G.IsGood ε A ∧ ∀ B : Finset V, G.IsGood ε B → G.IsUniformPair ε A B

variable {G}

/-- The disagreement set, unfolded. -/
theorem disagree_def (P : Finset V) (b : V) (v : Bool) :
    G.disagree P b v = P.filter fun a => decide (G.Adj a b) ≠ v :=
  (rfl)

/-- Membership in the disagreement set. -/
@[simp]
theorem mem_disagree {P : Finset V} {a b : V} {v : Bool} :
    a ∈ G.disagree P b v ↔ a ∈ P ∧ decide (G.Adj a b) ≠ v :=
  mem_filter

/-- The vertices disagreeing with the vote `false` are those adjacent to `b`. -/
@[simp]
theorem disagree_false (P : Finset V) (b : V) : G.disagree P b false = {a ∈ P | G.Adj a b} :=
  filter_congr fun _ _ => by simp

/-- The vertices disagreeing with the vote `true` are those not adjacent to `b`. -/
@[simp]
theorem disagree_true (P : Finset V) (b : V) : G.disagree P b true = {a ∈ P | ¬ G.Adj a b} :=
  filter_congr fun _ _ => by simp

/-- The disagreement set lies in the set. -/
theorem disagree_subset (P : Finset V) (b : V) (v : Bool) : G.disagree P b v ⊆ P :=
  filter_subset _ _

/-- The disagreement set is monotone in the set. -/
theorem disagree_mono {P Q : Finset V} (h : P ⊆ Q) (b : V) (v : Bool) :
    G.disagree P b v ⊆ G.disagree Q b v :=
  filter_subset_filter _ h

/-- The disagreement set of a union is the union of the disagreement sets. -/
theorem disagree_union [DecidableEq V] (P Q : Finset V) (b : V) (v : Bool) :
    G.disagree (P ∪ Q) b v = G.disagree P b v ∪ G.disagree Q b v :=
  filter_union _ _ _

/-- **A vote survives the addition of vertices**: a vote `v` of `b` on `P` at tolerance `η` has
fewer than `η · #P + #L` disagreements on `P ∪ L`. -/
theorem card_disagree_union_lt [DecidableEq V] {η : ℝ} {P : Finset V} {b : V} {v : Bool}
    (hv : (#(G.disagree P b v) : ℝ) < η * #P) (L : Finset V) :
    (#(G.disagree (P ∪ L) b v) : ℝ) < η * #P + #L := by
  have h : #(G.disagree (P ∪ L) b v) ≤ #(G.disagree P b v) + #L := by
    rw [disagree_union]
    exact (card_union_le _ _).trans (Nat.add_le_add_left (card_le_card (disagree_subset _ _ _)) _)
  calc (#(G.disagree (P ∪ L) b v) : ℝ) ≤ #(G.disagree P b v) + #L := by exact_mod_cast h
    _ < η * #P + #L := by linarith

/-- Each vertex of `P` disagrees with exactly one of the two votes. -/
theorem card_disagree_add_card_disagree_not (P : Finset V) (b : V) (v : Bool) :
    #(G.disagree P b v) + #(G.disagree P b !v) = #P := by
  rw [← card_filter_add_card_filter_not (s := P) fun a => decide (G.Adj a b) ≠ v]
  unfold disagree
  congr 2
  exact filter_congr fun a _ => by cases v <;> simp

/-- **Votes are unique** at a tolerance of at most `1/2`: the two votes have disagreement sets
partitioning `P`, so they cannot both have fewer than `#P / 2` disagreements. -/
theorem eq_of_card_disagree_lt {η : ℝ} (hη : η ≤ 1 / 2) {P : Finset V} {b : V} {v w : Bool}
    (hv : (#(G.disagree P b v) : ℝ) < η * #P) (hw : (#(G.disagree P b w) : ℝ) < η * #P) :
    v = w := by
  by_contra h
  obtain rfl : w = !v := by cases v <;> cases w <;> simp_all
  have hsum : (#(G.disagree P b v) : ℝ) + #(G.disagree P b !v) = #P := by
    exact_mod_cast card_disagree_add_card_disagree_not P b v
  nlinarith [(Nat.cast_nonneg #P : (0 : ℝ) ≤ #P)]

/-- Goodness, unfolded. -/
theorem isGood_iff {η : ℝ} {P : Finset V} :
    G.IsGood η P ↔ ∀ b : V, ∃ v : Bool, (#(G.disagree P b v) : ℝ) < η * #P :=
  Iff.rfl

/-- Uniform pairs, unfolded. -/
theorem isUniformPair_iff {ε : ℝ} {A B : Finset V} :
    G.IsUniformPair ε A B ↔
      ∃ σ : Bool, (#(A.filter fun a => ¬ ((#(G.disagree B a σ) : ℝ) < ε * #B)) : ℝ) < ε * #A :=
  Iff.rfl

/-- Excellence, unfolded; read right to left, it introduces excellence. -/
theorem isExcellent_iff {ε : ℝ} {A : Finset V} :
    G.IsExcellent ε A ↔ G.IsGood ε A ∧ ∀ B : Finset V, G.IsGood ε B → G.IsUniformPair ε A B :=
  Iff.rfl

/-- Goodness is monotone in the tolerance. -/
theorem IsGood.mono {η η' : ℝ} {P : Finset V} (h : G.IsGood η P) (hη : η ≤ η') :
    G.IsGood η' P :=
  fun b => (h b).imp fun _ hv => hv.trans_le (mul_le_mul_of_nonneg_right hη (by positivity))

/-- A set `X` that is not `η`-good has a vertex `b` without a vote: both its neighbours and its
non-neighbours in `X` number at least `η · #X`. -/
theorem exists_le_card_of_not_isGood {η : ℝ} {X : Finset V} (h : ¬ G.IsGood η X) :
    ∃ b, η * #X ≤ #{a ∈ X | G.Adj b a} ∧ η * #X ≤ #{a ∈ X | ¬ G.Adj b a} := by
  simp only [isGood_iff, not_forall, not_exists, not_lt] at h
  obtain ⟨b, hb⟩ := h
  refine ⟨b, ?_, ?_⟩
  · simpa [G.adj_comm] using hb false
  · simpa [G.adj_comm] using hb true

/-- On a nonempty vertex type a good set is nonempty: a vote on the empty set would need fewer than
`0` disagreements. -/
theorem IsGood.nonempty [Nonempty V] {η : ℝ} {P : Finset V} (h : G.IsGood η P) : P.Nonempty := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · obtain ⟨v, hv⟩ := h (Classical.arbitrary V)
    simp only [card_empty, Nat.cast_zero, mul_zero] at hv
    exact absurd hv (not_lt.2 (Nat.cast_nonneg _))
  · exact hP

/-- On a nonempty vertex type the tolerance of a good set is positive: a vote on the nonempty set
has fewer than `η · #P` disagreements. -/
theorem IsGood.pos [Nonempty V] {η : ℝ} {P : Finset V} (h : G.IsGood η P) : 0 < η := by
  obtain ⟨v, hv⟩ := h (Classical.arbitrary V)
  have hP : (0 : ℝ) < #P := by exact_mod_cast h.nonempty.card_pos
  have h0 : (0 : ℝ) ≤ #(G.disagree P (Classical.arbitrary V) v) := Nat.cast_nonneg _
  by_contra hη
  nlinarith [hP, h0]

/-- **Goodness survives the addition of vertices**: if `P` is `η`-good, then `P ∪ L` is
`(η + #L / #P)`-good. -/
theorem IsGood.union [DecidableEq V] {η : ℝ} {P : Finset V} (h : G.IsGood η P) (L : Finset V) :
    G.IsGood (η + #L / #P) (P ∪ L) := by
  intro b
  have : Nonempty V := ⟨b⟩
  have hη := h.pos
  have hP : (0 : ℝ) < #P := by exact_mod_cast h.nonempty.card_pos
  obtain ⟨v, hv⟩ := h b
  refine ⟨v, (card_disagree_union_lt hv L).trans_le ?_⟩
  calc η * #P + #L = (η + #L / #P) * #P := by field_simp
    _ ≤ (η + #L / #P) * #(P ∪ L) := by gcongr; exact subset_union_left

/-- The tolerance of a uniform pair is positive. -/
theorem IsUniformPair.pos {ε : ℝ} {A B : Finset V} (h : G.IsUniformPair ε A B) : 0 < ε := by
  obtain ⟨σ, hσ⟩ := h
  exact pos_of_mul_pos_left ((Nat.cast_nonneg _).trans_lt hσ) (Nat.cast_nonneg _)

/-- The first set of a uniform pair is nonempty. -/
theorem IsUniformPair.nonempty {ε : ℝ} {A B : Finset V} (h : G.IsUniformPair ε A B) :
    A.Nonempty := by
  obtain ⟨σ, hσ⟩ := id h
  have : (0 : ℝ) < #A := pos_of_mul_pos_right ((Nat.cast_nonneg _).trans_lt hσ) h.pos.le
  exact card_pos.1 (mod_cast this)

/-- An excellent set is good. -/
theorem IsExcellent.isGood {ε : ℝ} {A : Finset V} (hA : G.IsExcellent ε A) : G.IsGood ε A :=
  hA.1

/-- An excellent set and a good set form a uniform pair (Malliaris–Shelah, Claim 5.6 with equal
tolerances). -/
theorem IsExcellent.isUniformPair {ε : ℝ} {A B : Finset V} (hA : G.IsExcellent ε A)
    (hB : G.IsGood ε B) : G.IsUniformPair ε A B :=
  hA.2 B hB

/-- A singleton is good at every positive tolerance: each vertex votes its adjacency to the
element. -/
theorem isGood_singleton {ε : ℝ} (hε : 0 < ε) (a : V) : G.IsGood ε {a} := fun b =>
  ⟨decide (G.Adj a b), by simpa [disagree, filter_singleton] using hε⟩

/-- A singleton is excellent at every positive tolerance (Malliaris–Shelah, Remark 5.3). -/
theorem isExcellent_singleton {ε : ℝ} (hε : 0 < ε) (a : V) : G.IsExcellent ε {a} := by
  refine ⟨isGood_singleton hε a, fun B hB => ?_⟩
  obtain ⟨σ, hσ⟩ := hB a
  have hσ' : ¬ ε * #B ≤ #(G.disagree B a σ) := not_le.2 hσ
  exact ⟨σ, by simpa [filter_singleton, hσ'] using hε⟩

/-- A vertex `a` without the vote `σ` on a `δ`-good set `B` has the vote `!σ`, so on any `B₀ ⊆ B`
it disagrees with `σ` at all but at most `δ · #B` vertices. -/
private theorem sub_le_card_disagree_of_not_vote {δ : ℝ} {B B₀ : Finset V} (hB : G.IsGood δ B)
    (hB₀ : B₀ ⊆ B) {a : V} {σ : Bool} (ha : ¬ (#(G.disagree B a σ) : ℝ) < δ * #B) :
    (#B₀ : ℝ) - δ * #B ≤ #(G.disagree B₀ a σ) := by
  obtain ⟨u, hu⟩ := hB a
  obtain rfl : u = !σ := by cases u <;> cases σ <;> first | rfl | exact absurd hu ha
  have h1 : (#(G.disagree B₀ a !σ) : ℝ) ≤ #(G.disagree B a !σ) := by
    exact_mod_cast card_le_card (disagree_mono hB₀ a _)
  have h2 : (#(G.disagree B₀ a σ) : ℝ) + #(G.disagree B₀ a !σ) = #B₀ := by
    exact_mod_cast card_disagree_add_card_disagree_not B₀ a σ
  linarith

/-- **The bridge from goodness to excellence.** On a nonempty vertex type, for `η ≤ δ (1 - 2 δ)`,
every `η`-good set is `δ`-excellent. The usual restrictions on the tolerances follow from the
hypotheses: goodness makes `η` positive, which forces `0 < δ < 1/2`. -/
theorem IsGood.isExcellent [Nonempty V] {δ η : ℝ} (hη : η ≤ δ * (1 - 2 * δ)) {A : Finset V}
    (hA : G.IsGood η A) : G.IsExcellent δ A := by
  have hpos : 0 < δ * (1 - 2 * δ) := hA.pos.trans_le hη
  have hδ : 0 < δ := by nlinarith
  have h12 : 0 < 1 - 2 * δ := by nlinarith
  refine ⟨hA.mono (hη.trans (by nlinarith)), fun B hB => ?_⟩
  -- each vertex votes on `A`; let `B₀` be the larger vote class of `B`, with common vote `σ`
  choose w hw using hA
  obtain ⟨σ, -, hσ⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := B) (t := univ)
    (f := w) (b := (#B : ℝ) / 2) (fun _ _ => mem_univ _) univ_nonempty
    (by rw [card_univ, Fintype.card_bool, two_nsmul]; linarith)
  set B₀ := B.filter (w · = σ)
  have hB₀ : B₀.Nonempty := card_pos.1 (by
    have : (0 : ℝ) < #B := by exact_mod_cast hB.nonempty.card_pos
    have hposB₀ : (0 : ℝ) < #B₀ := by linarith
    exact_mod_cast hposB₀)
  refine ⟨σ, ?_⟩
  set F := A.filter fun a => ¬ ((#(G.disagree B a σ) : ℝ) < δ * #B)
  -- double count the pairs `(a, b) ∈ A × B₀` where the adjacency differs from `σ`
  let r : V → V → Prop := fun a b => decide (G.Adj a b) ≠ σ
  -- the rows and columns of the double count are disagreement sets
  have habove (a : V) : B₀.bipartiteAbove r a = G.disagree B₀ a σ := by
    ext b; simp [r, mem_bipartiteAbove, G.adj_comm a b]
  have hbelow (b : V) : A.bipartiteBelow r b = G.disagree A b σ := by
    ext a; simp [r, mem_bipartiteBelow]
  have hcount : ∑ a ∈ A, (#(G.disagree B₀ a σ) : ℝ) = ∑ b ∈ B₀, (#(G.disagree A b σ) : ℝ) := by
    simp_rw [← habove, ← hbelow]
    exact_mod_cast sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := B₀) (r := r)
  -- a failing row disagrees with `σ` on more than `(1 - 2 δ) #B₀` of `B₀`
  have hrow : (#F : ℝ) * ((1 - 2 * δ) * #B₀) ≤ ∑ a ∈ A, (#(G.disagree B₀ a σ) : ℝ) :=
    calc (#F : ℝ) * ((1 - 2 * δ) * #B₀) = ∑ _a ∈ F, (1 - 2 * δ) * #B₀ := by simp
      _ ≤ ∑ a ∈ F, (#(G.disagree B₀ a σ) : ℝ) := sum_le_sum fun a ha =>
          (by nlinarith : (1 - 2 * δ) * (#B₀ : ℝ) ≤ #B₀ - δ * #B).trans
            (sub_le_card_disagree_of_not_vote hB (filter_subset _ _) (mem_filter.1 ha).2)
      _ ≤ ∑ a ∈ A, (#(G.disagree B₀ a σ) : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  -- each column `b ∈ B₀` votes `σ` on `A`, so has fewer than `η #A` disagreements
  have hcol : ∑ b ∈ B₀, (#(G.disagree A b σ) : ℝ) < #B₀ * (η * #A) :=
    calc ∑ b ∈ B₀, (#(G.disagree A b σ) : ℝ) < ∑ _b ∈ B₀, η * #A :=
          sum_lt_sum_of_nonempty hB₀ fun b hb => (mem_filter.1 hb).2 ▸ hw b
      _ = #B₀ * (η * #A) := by simp
  have key : (#F : ℝ) * ((1 - 2 * δ) * #B₀) < δ * #A * ((1 - 2 * δ) * #B₀) := by
    nlinarith [mul_le_mul_of_nonneg_right hη (by positivity : (0 : ℝ) ≤ #A * #B₀)]
  exact lt_of_mul_lt_mul_right key (by positivity)

end SimpleGraph
